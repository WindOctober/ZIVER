//! Reconstructs exact traces and encodes their lookup and bus constraints.

use super::{
    bus::encode_bus_balance,
    engine::{Engine, Row},
    state::*,
};
use crate::{dsl::ast::Role, ir::*};
use anyhow::Result;
use std::collections::{HashMap, HashSet};

#[derive(Clone)]
pub struct Query {
    pub formula: Formula,
    pub observed: Vec<Term>,
    pub events: Vec<BusEvent>,
    /// Existential cells (e.g. `inv` witnesses or edge offsets) projected via CEGAR in `over` queries.
    pub projection: Option<Projection>,
}
#[derive(Clone)]
pub struct Projection {
    pub relation: Formula,
    pub fixed: Vec<Term>,
    pub hidden: Vec<Term>,
}
pub struct Conditions {
    pub under: Query,
    pub over: Query,
}

struct TableRows<'a> {
    table: &'a Table,
    honest: Vec<Store>,
    candidate: Vec<Store>,
}
pub fn reconstruct(program: &Program, mod_opt: bool) -> Result<Conditions> {
    let (under, over) = reconstruct_selected(program, mod_opt, true, true, false)?;
    Ok(Conditions {
        under: under.unwrap(),
        over: over.unwrap(),
    })
}

pub(crate) fn reconstruct_selected(
    program: &Program,
    mod_opt: bool,
    under: bool,
    over: bool,
    choose_sinks: bool,
) -> Result<(Option<Query>, Option<Query>)> {
    let rows: Vec<_> = program
        .tables()
        .map(|table| TableRows {
            table,
            honest: (0..table.rows)
                .map(|i| row_store(table, i, "gen", true))
                .collect(),
            candidate: (0..if under { table.rows } else { 0 })
                .map(|i| row_store(table, i, "con", true))
                .collect(),
        })
        .collect();
    let mut generator = Engine::new(program, "gen", true, mod_opt);
    let mut observed = vec![];
    for t in &rows {
        for (i, store) in t.honest.iter().enumerate() {
            generator.row(row(t.table, &t.honest, i))?;
            observed.extend(row_tuple(t.table, store));
        }
    }
    let (assumptions, common, live, rejected) = generator_conditions(&generator.state);
    let base = and([assumptions, common]);
    let build = |candidate: bool| -> Result<Query> {
        fn stores<'a>(t: &'a TableRows<'_>, candidate: bool) -> &'a [Store] {
            if candidate { &t.candidate } else { &t.honest }
        }
        let mut air = Engine::new(
            program,
            if candidate { "con" } else { "honest" },
            false,
            mod_opt,
        );
        let mut observer = Engine::new(program, "observe", false, mod_opt);
        let mut cells = observed.clone();
        let mut differences = vec![];
        let mut sinks = HashSet::new();
        for t in &rows {
            let stores = stores(t, candidate);
            for (i, store) in stores.iter().enumerate() {
                air.row(row(t.table, stores, i))?;
                if candidate {
                    differences.push(observer.witness_difference(t.table, &t.honest[i], store)?);
                    for c in &t.table.columns {
                        if choose_sinks && c.role == Role::Aux {
                            for cell in &store[&c.name].cells {
                                if let SymExpr::Var(n, _) = &**cell {
                                    sinks.insert(n.clone());
                                }
                            }
                        }
                        if c.role != Role::Pub {
                            cells.extend(store[&c.name].cells.iter().cloned());
                        }
                    }
                }
            }
        }
        let lookup = encode_lookup(program, &air.state.lookups, |name| {
            let t = rows.iter().find(|t| t.table.name == name).unwrap();
            stores(t, candidate)
                .iter()
                .map(|s| row_tuple(t.table, s))
                .collect()
        });
        if !sinks.is_empty() {
            let protected = and(air
                .state
                .path_conditions
                .iter()
                .chain(&air.state.aux_constraints)
                .chain(&observer.state.aux_constraints)
                .chain(&differences)
                .chain([&lookup])
                .cloned());
            let used = rewrite::free_vars(&protected);
            sinks.retain(|n| !used.contains(n));
        }
        let bus = encode_bus_balance(&mut air, sinks);
        let gate = and(air.state.path_conditions.into_iter().chain([lookup, bus]));
        let defs = and(air.state.aux_constraints);
        Ok(if candidate {
            Query {
                formula: and([
                    base.clone(),
                    defs,
                    and(observer.state.aux_constraints),
                    gate,
                    or([rejected.clone(), and([live.clone(), or(differences)])]),
                ]),
                observed: cells,
                events: air.state.bus_events,
                projection: None,
            }
        } else {
            over_query(
                &program.field,
                and([base.clone(), live.clone()]),
                defs,
                gate,
                cells,
                air.state.bus_events,
                air.state.unpinned,
            )
        })
    };
    Ok((
        under.then(|| build(true)).transpose()?,
        over.then(|| build(false)).transpose()?,
    ))
}

pub(crate) fn generator_conditions(state: &State) -> (Formula, Formula, Formula, Formula) {
    (
        and(state.assumptions.iter().cloned()),
        and(state
            .aux_constraints
            .iter()
            .chain(&state.path_conditions)
            .cloned()),
        state.live.clone(),
        state.rejected(),
    )
}
pub(crate) fn over_query(
    field: &crate::field::FieldSpec,
    base: Formula,
    definitions: Formula,
    gate: Formula,
    observed: Vec<Term>,
    events: Vec<BusEvent>,
    mut hidden: Vec<Term>,
) -> Query {
    if hidden.is_empty() {
        return Query {
            formula: and([base, definitions, not(gate)]),
            observed,
            events,
            projection: None,
        };
    }
    let modulus = &field.modulus();
    let mut relation = and([definitions.clone(), gate.clone()]);
    // Eliminate existential cells fixed by direct equalities (e.g. `inv(0) = x`)
    // so CEGAR does not enumerate over a large field.
    loop {
        let names = rewrite::free_vars(&relation);
        hidden.retain(|cell| matches!(&**cell,SymExpr::Var(name,_) if names.contains(name)));
        let binding = if hidden.len() > 128 {
            // Avoid trial-splitting every guard for every cell, but still support
            // standalone exact export for large sets of direct definitions.
            let cells: HashSet<_> = hidden
                .iter()
                .filter_map(|cell| match &**cell {
                    SymExpr::Var(n, _) => Some(n.as_str()),
                    _ => None,
                })
                .collect();
            reduce::conjuncts(&relation).into_iter().find_map(|h| {
                let BoolExpr::Eq(a, b) = &*h else {
                    return None;
                };
                [(a, b), (b, a)].into_iter().find_map(|(v, t)| match &**v {
                    SymExpr::Var(n, ty)
                        if cells.contains(n.as_str()) && !rewrite::term_vars(t).contains(n) =>
                    {
                        Some((n.clone(), *ty, t.clone()))
                    }
                    _ => None,
                })
            })
        } else {
            hidden.iter().find_map(|cell| {
                let SymExpr::Var(name, ty) = &**cell else {
                    unreachable!()
                };
                super::project::binding(&relation, name, field, 2)
                    .map(|term| (name.clone(), *ty, term))
            })
        };
        let Some((name, ty, term)) = binding else {
            break;
        };
        let mut substitute = rewrite::Rewrite::default();
        substitute.replacements.insert(name, term.clone());
        relation = substitute.pred(&relation);
        if let Some((lo, hi)) = super::range::type_interval(ty, modulus)
            && !super::range::Ranges::default()
                .interval(&term, modulus)
                .is_some_and(|(lhs, rhs)| lo <= lhs && rhs <= hi)
        {
            relation = and([relation, in_range(term, lo, hi, None)]);
        }
    }
    if hidden.is_empty() {
        Query {
            formula: and([base, definitions, not(relation)]),
            observed,
            events,
            projection: None,
        }
    } else {
        Query {
            formula: and([base, definitions, not(gate)]),
            projection: Some(Projection {
                relation,
                fixed: observed.clone(),
                hidden,
            }),
            observed,
            events,
        }
    }
}
fn row<'a>(table: &'a Table, rows: &'a [Store], index: usize) -> Row<'a> {
    Row {
        table,
        current: &rows[index],
        prev: index.checked_sub(1).map(|previous| &rows[previous]),
        next: rows.get(index + 1),
        index: Some(index),
    }
}

pub(crate) fn encode_lookup(
    program: &Program,
    events: &[LookupEvent],
    mut private_rows: impl FnMut(&str) -> Vec<Vec<Term>>,
) -> Formula {
    let mut checks = vec![];
    let mut functional: HashMap<&str, Vec<&LookupEvent>> = HashMap::new();
    let mut target_rows = HashMap::new();
    for event in events {
        if program.public_tables.contains_key(&event.target) {
            functional.entry(&event.target).or_default().push(event);
        } else {
            let rows = target_rows
                .entry(&event.target)
                .or_insert_with(|| private_rows(&event.target));
            checks.push(implies(
                event.guard.clone(),
                or(rows.iter().map(|row| tuple_eq(&event.tuple, row))),
            ));
        }
    }
    for (name, group) in functional {
        let table = &program.public_tables[name];
        let PublicRelation::Functional(keys) = &table.relation else {
            unreachable!()
        };
        let mut start = 0;
        let mut key_slots = Vec::new();
        let mut value_slots = Vec::new();
        for (index, (_, ty)) in table.params.iter().enumerate() {
            let end = start + ty.slots();
            if keys.contains(&index) {
                key_slots.extend(start..end);
            } else {
                value_slots.extend(start..end);
            }
            start = end;
        }
        let agree = |left: &LookupEvent, right: &LookupEvent, slots: &[usize]| {
            and(slots
                .iter()
                .map(|&index| eq(left.tuple[index].clone(), right.tuple[index].clone())))
        };
        for (index, left) in group.iter().enumerate() {
            for right in &group[..index] {
                checks.push(implies(
                    and([
                        left.guard.clone(),
                        right.guard.clone(),
                        agree(left, right, &key_slots),
                    ]),
                    agree(left, right, &value_slots),
                ));
            }
        }
    }
    and(checks)
}

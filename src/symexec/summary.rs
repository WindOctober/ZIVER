//! Builds conservative row summaries for phase-one verification.

use super::{
    engine::{Engine, Row},
    refine::{Query, encode_lookup, generator_conditions, over_query},
    state::*,
};
use crate::{
    dsl::ast::{Balance, Side},
    ir::*,
};
use anyhow::Result;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::collections::HashMap;

struct RowSummary {
    engine_state: State,
    tuple: Vec<Term>,
}

type ChannelSites = [Vec<(usize, usize)>; 2];

struct WeightBounds {
    all_nonnegative: bool,
    all_nonpositive: bool,
    total_upper: BigInt,
}

/// Tracks bus emitters and builds over-approximate Phase 1 table/bus summaries.
/// Active call-stack membership breaks lookup/bus cycles soundly with `true`.
pub struct Summaries<'a> {
    program: &'a Program,
    tables: Vec<&'a Table>,
    emitters: HashMap<String, ChannelSites>,
    support_only: HashMap<(String, Side), bool>,
    next_id: usize,
    mod_opt: bool,
}
impl<'a> Summaries<'a> {
    pub fn new(program: &'a Program, mod_opt: bool) -> Result<Self> {
        let mut summaries = Self {
            program,
            tables: program.tables().collect(),
            emitters: HashMap::new(),
            support_only: HashMap::new(),
            next_id: 0,
            mod_opt,
        };
        let mut intervals = super::range::Ranges::default();
        let modulus = program.field.modulus();
        let mut totals: HashMap<(String, Side), Option<WeightBounds>> = HashMap::new();
        for (table_index, table) in summaries.tables.iter().enumerate() {
            if table.rows == 0 {
                continue;
            }
            let row = row_store(table, 0, "catalog", false);
            let schema = summaries.summarize_row(table_index, &row, "catalog")?;
            for (site, event) in schema.engine_state.bus_events.iter().enumerate() {
                if known(&event.mult).is_some_and(Zero::is_zero) {
                    continue;
                }
                summaries.emitters.entry(event.channel.clone()).or_default()
                    [side_index(event.side)]
                .push((table_index, site));
                let range = intervals.interval(&event.mult, &modulus);
                let total = totals
                    .entry((event.channel.clone(), event.side))
                    .or_insert_with(|| {
                        Some(WeightBounds {
                            all_nonnegative: true,
                            all_nonpositive: true,
                            total_upper: 0.into(),
                        })
                    });
                *total = total
                    .take()
                    .zip(range)
                    .map(|(bounds, (lo, hi))| WeightBounds {
                        all_nonnegative: bounds.all_nonnegative && !lo.is_negative(),
                        all_nonpositive: bounds.all_nonpositive && !hi.is_positive(),
                        total_upper: bounds.total_upper + hi * table.rows,
                    });
            }
        }
        for ((bus, side), range) in totals {
            let balance = program.buses[&bus].balance;
            summaries.support_only.insert(
                (bus, side),
                range.is_some_and(|bounds| match balance {
                    Balance::Field => bounds.all_nonnegative && bounds.total_upper < modulus,
                    Balance::Int => bounds.all_nonnegative || bounds.all_nonpositive,
                }),
            );
        }
        Ok(summaries)
    }
    fn summarize_row(&self, table_index: usize, row: &Store, label: &str) -> Result<RowSummary> {
        let table = self.tables[table_index];
        let mut engine = Engine::new(self.program, label, false, self.mod_opt);
        engine.row(Row {
            table,
            current: row,
            prev: None,
            next: None,
            index: (table.rows == 1).then_some(0),
        })?;
        Ok(RowSummary {
            engine_state: engine.state,
            tuple: row_tuple(table, row),
        })
    }
    fn fresh_summary(&mut self, table_index: usize) -> Result<RowSummary> {
        self.next_id += 1;
        let label = format!("summary{}", self.next_id);
        self.summarize_row(
            table_index,
            &row_store(self.tables[table_index], 0, &label, false),
            &label,
        )
    }
    fn summarize_relations(
        &mut self,
        table_index: usize,
        state: &State,
        stack: &mut Vec<usize>,
    ) -> Result<Formula> {
        if stack.contains(&table_index) {
            return Ok(boolean(true));
        }
        stack.push(table_index);
        let mut parts: Vec<_> = state
            .path_conditions
            .iter()
            .chain(&state.aux_constraints)
            .cloned()
            .collect();
        parts.push(functional_lookup_checks(self.program, state));
        for event in &state.lookups {
            if self.program.public_tables.contains_key(&event.target) {
                continue;
            }
            let target = self
                .tables
                .iter()
                .position(|table| table.name == event.target)
                .unwrap();
            let summary = if self.tables[target].rows == 0 {
                boolean(false)
            } else if stack.contains(&target) {
                boolean(true)
            } else {
                let schema = self.fresh_summary(target)?;
                and([
                    tuple_eq(&event.tuple, &schema.tuple),
                    self.summarize_relations(target, &schema.engine_state, stack)?,
                ])
            };
            parts.push(implies(event.guard.clone(), summary));
        }
        for (index, event) in state.bus_events.iter().enumerate() {
            if known(&event.mult).is_some_and(Zero::is_zero) {
                continue;
            }
            let summary = self.matching_emitters(table_index, index, event, stack)?;
            parts.push(or([
                eq(event.mult.clone(), int(0)),
                and([nonzero(event.mult.clone()), summary]),
            ]));
        }
        stack.pop();
        Ok(and(parts))
    }
    fn matching_emitters(
        &mut self,
        source: usize,
        site: usize,
        event: &BusEvent,
        stack: &mut Vec<usize>,
    ) -> Result<Formula> {
        // Allow same-side cancellation when weights can be negative or wrap mod p.
        let can_cancel = !self
            .support_only
            .get(&(event.channel.clone(), event.side))
            .copied()
            .unwrap_or(false);
        let mut alternates = vec![];
        let Some(sites) = self.emitters.get(&event.channel) else {
            return Ok(boolean(false));
        };
        let same = side_index(event.side);
        let sites: Vec<_> = sites[1 - same]
            .iter()
            .chain(sites[same].iter().filter(|&&(table_index, site_index)| {
                can_cancel
                    && (table_index != source
                        || site_index != site
                        || self.tables[table_index].rows > 1)
            }))
            .copied()
            .collect();
        for (table_index, site_index) in sites {
            let schema = self.fresh_summary(table_index)?;
            let other = &schema.engine_state.bus_events[site_index];
            let row_formula = self.summarize_relations(table_index, &schema.engine_state, stack)?;
            alternates.push(and([
                row_formula,
                nonzero(other.mult.clone()),
                tuple_eq(&event.tuple, &other.tuple),
            ]));
        }
        Ok(or(alternates))
    }

    pub fn checks(&mut self) -> Result<Vec<(Query, Query)>> {
        let mut queries = vec![];
        for table_index in 0..self.tables.len() {
            let table = self.tables[table_index];
            if table.rows == 0 {
                continue;
            }
            let honest = row_store(table, 0, "gen", true);
            let candidate = row_store(table, 0, "con", true);
            let candidate_schema =
                self.summarize_row(table_index, &candidate, &format!("con:{table_index}"))?;
            let mut honest_schema =
                self.summarize_row(table_index, &honest, &format!("honest:{table_index}"))?;
            let mut generator = Engine::new(
                self.program,
                &format!("gen:{table_index}"),
                true,
                self.mod_opt,
            );
            generator.row(Row {
                table,
                current: &honest,
                prev: None,
                next: None,
                index: (table.rows == 1).then_some(0),
            })?;
            let (assumptions, common, live, rejected) = generator_conditions(&generator.state);
            let mut observer = Engine::new(self.program, "observe", false, self.mod_opt);
            let different_witness = observer.witness_difference(table, &honest, &candidate)?;
            let candidate_relation =
                self.summarize_relations(table_index, &candidate_schema.engine_state, &mut vec![])?;
            let under = Query {
                formula: and([
                    assumptions.clone(),
                    common.clone(),
                    candidate_relation,
                    and(observer.state.aux_constraints),
                    or([rejected, and([live.clone(), different_witness])]),
                ]),
                observed: row_tuple(table, &honest)
                    .into_iter()
                    .chain(row_tuple(table, &candidate))
                    .collect(),
                events: candidate_schema.engine_state.bus_events,
                projection: None,
            };
            let definitions = and(std::mem::take(
                &mut honest_schema.engine_state.aux_constraints,
            ));
            let gate =
                self.summarize_relations(table_index, &honest_schema.engine_state, &mut vec![])?;
            let observed = row_tuple(table, &honest);
            let mut hidden = rewrite::variables(&and([definitions.clone(), gate.clone()]));
            for term in observed.iter().chain(&honest_schema.engine_state.pinned) {
                let SymExpr::Var(name, _) = &**term else {
                    unreachable!()
                };
                hidden.remove(name);
            }
            // Existentially project fresh summary variables before negating for `over`.
            let over = over_query(
                &self.program.field,
                and([assumptions, common, live]),
                definitions,
                gate,
                observed,
                honest_schema.engine_state.bus_events,
                hidden.into_values().collect(),
            );
            queries.push((under, over));
        }
        Ok(queries)
    }
}
fn side_index(side: Side) -> usize {
    usize::from(side == Side::Receive)
}
fn functional_lookup_checks(program: &Program, state: &State) -> Formula {
    let events = state
        .lookups
        .iter()
        .filter(|event| program.public_tables.contains_key(&event.target))
        .cloned()
        .collect::<Vec<_>>();
    encode_lookup(program, &events, |_| unreachable!())
}

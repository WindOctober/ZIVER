//! Stores symbolic row values, path conditions, and interaction events.

use super::range::Ranges;
use crate::{
    dsl::ast::{Role, Side},
    ir::*,
};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct Value {
    pub ty: Type,
    pub cells: Vec<Term>,
}
impl Value {
    pub fn scalar(e: Term, ty: SymType) -> Self {
        Self {
            ty: Type::Scalar(ty),
            cells: vec![e],
        }
    }
    pub fn into_scalar(self) -> Term {
        debug_assert!(matches!(self.ty, Type::Scalar(_)));
        self.cells.into_iter().next().unwrap()
    }
}
pub type Store = HashMap<String, Value>;

#[derive(Clone, Debug)]
pub struct BusEvent {
    pub channel: String,
    pub side: Side,
    pub tuple: Vec<Term>,
    pub mult: Term,
    pub guard: Formula,
}
#[derive(Clone, Debug)]
pub struct LookupEvent {
    pub target: String,
    pub tuple: Vec<Term>,
    pub guard: Formula,
}
#[derive(Clone, Debug)]
pub struct MemoryCell {
    pub addr: Vec<Term>,
    pub ts: Value,
    pub val: Value,
    pub guard: Formula,
}
#[derive(Clone, Debug, Default)]
pub struct Memory {
    pub initial: Vec<MemoryCell>,
    pub writes: Vec<MemoryCell>,
}

pub struct State {
    pub store: Store,
    pub path_conditions: Vec<Formula>,
    pub assumptions: Vec<Formula>,
    pub bus_events: Vec<BusEvent>,
    pub lookups: Vec<LookupEvent>,
    pub map_state: HashMap<String, Memory>,
    pub live: Formula,
    pub range_hints: Ranges,
    pub fresh_counter: usize,
    pub aux_constraints: Vec<Formula>,
    /// Lifted field cells uniquely determined by the row, not by implicit witnesses.
    pub pinned: Vec<Term>,
    pub unpinned: Vec<Term>,
    pub initialized: HashMap<String, Vec<Formula>>,
}
impl Default for State {
    fn default() -> Self {
        Self {
            store: Store::new(),
            path_conditions: vec![],
            assumptions: vec![],
            bus_events: vec![],
            lookups: vec![],
            map_state: HashMap::new(),
            live: boolean(true),
            range_hints: Ranges::default(),
            fresh_counter: 0,
            aux_constraints: vec![],
            pinned: vec![],
            unpinned: vec![],
            initialized: HashMap::new(),
        }
    }
}
impl State {
    pub fn rejected(&self) -> Formula {
        not(self.live.clone())
    }
    pub fn fresh(&mut self, prefix: &str, ty: SymType) -> Term {
        self.fresh_counter += 1;
        var(format!("{prefix}__{}", self.fresh_counter), ty)
    }
}

pub fn row_store(table: &Table, index: usize, label: &str, shared_public: bool) -> Store {
    table
        .columns
        .iter()
        .map(|c| {
            let name = format!(
                "{}_r{index}_{}",
                table.name.replace('_', "__"),
                c.name.replace('_', "__")
            );
            let suffix = if c.role == Role::Pub && shared_public {
                "pub"
            } else {
                label
            };
            let cells = (0..c.ty.slots())
                .map(|i| {
                    let name = if matches!(c.ty, Type::Array(..)) {
                        format!("{name}[{i}]")
                    } else {
                        name.clone()
                    };
                    var(format!("{name}_{suffix}"), c.ty.scalar())
                })
                .collect();
            (c.name.clone(), Value { ty: c.ty, cells })
        })
        .collect()
}
pub fn row_tuple(table: &Table, row: &Store) -> Vec<Term> {
    table
        .columns
        .iter()
        .flat_map(|c| row[&c.name].cells.iter().cloned())
        .collect()
}

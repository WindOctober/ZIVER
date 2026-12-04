//! Defines resolved tables, buses, maps, and their types.

use super::SymType;
use crate::{
    dsl::ast::{Balance, Block, Expr, Init, Mode, Role, Scope, Solver},
    field::FieldSpec,
};
use num_bigint::BigInt;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    Scalar(SymType),
    Array(SymType, usize),
}
impl Type {
    pub fn scalar(self) -> SymType {
        match self {
            Self::Scalar(t) | Self::Array(t, _) => t,
        }
    }
    pub fn slots(self) -> usize {
        match self {
            Self::Scalar(_) => 1,
            Self::Array(_, n) => n,
        }
    }
}
#[derive(Clone, Debug)]
pub struct Column {
    pub name: String,
    pub role: Role,
    pub ty: Type,
}
#[derive(Clone, Debug)]
pub struct Table {
    pub name: String,
    pub rows: usize,
    pub columns: Vec<Column>,
    /// Under-only row observation predicate. Omitted means always observable.
    pub observe_when: Option<Expr>,
    pub generator: Block,
    pub constraints: Block,
}
#[derive(Clone, Debug)]
pub enum PublicRelation {
    Predicate(Expr),
    Rows(Vec<Vec<BigInt>>),
    Functional(Vec<usize>),
}
#[derive(Clone, Debug)]
pub struct PublicTable {
    pub params: Vec<(String, Type)>,
    pub relation: PublicRelation,
}
#[derive(Clone, Debug)]
pub struct Bus {
    pub params: Vec<(String, Type)>,
    pub balance: Balance,
}
#[derive(Clone, Debug)]
pub struct Map {
    pub timestamp: Type,
    pub address: Type,
    pub value: Type,
    pub init: Init,
}
#[derive(Clone, Debug)]
pub struct Verify {
    pub mode: Mode,
    pub solver: Solver,
    pub refine: bool,
    pub refine_rows: usize,
    pub scope: Scope,
}
impl Default for Verify {
    fn default() -> Self {
        Self {
            mode: Mode::Both,
            solver: Solver::Auto,
            refine: true,
            refine_rows: 1,
            scope: Scope::Auto,
        }
    }
}
#[derive(Clone, Debug)]
pub struct Program {
    pub field: FieldSpec,
    pub constants: HashMap<String, BigInt>,
    pub constant_types: HashMap<String, SymType>,
    pub public_tables: HashMap<String, PublicTable>,
    pub buses: HashMap<String, Bus>,
    pub maps: HashMap<String, Map>,
    pub tables: Vec<Table>,
    pub boundary: Option<Table>,
    pub verify: Verify,
    pub row_references: bool,
    pub interactions: bool,
    pub generator_relations: bool,
}
impl Program {
    pub fn tables(&self) -> impl Iterator<Item = &Table> {
        self.tables.iter().chain(&self.boundary)
    }
}

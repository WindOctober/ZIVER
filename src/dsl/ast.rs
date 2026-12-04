//! Defines the source-level syntax tree and verification settings.

use crate::{field::FieldSpec, ir::SymType};
use num_bigint::BigInt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeRef {
    Scalar(SymType),
    Array(SymType, Expr),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Int(BigInt),
    Bool(bool),
    Name(String),
    Call(String, Vec<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Unary(Unary, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unary {
    Not,
    Neg,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Pub,
    Wit,
    Aux,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Balance {
    Field,
    Int,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Init {
    Zero,
    Public,
    Arbitrary,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    Send,
    Receive,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum Mode {
    Under,
    Over,
    #[default]
    Both,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
#[clap(rename_all = "snake_case")]
pub enum Solver {
    Z3Nia,
    Cvc5Ff,
    #[default]
    Auto,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Scope {
    Row,
    Trace,
    #[default]
    Auto,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyProp {
    Mode(Mode),
    Solver(Solver),
    Refine(bool),
    RefineRows(BigInt),
    Scope(Scope),
}
pub type Params = Vec<(String, TypeRef)>;
pub type Block = Vec<Stmt>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RangeSpec {
    Type(SymType),
    Bounds(Expr, Expr),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Let(String, Option<TypeRef>, Expr),
    MapRead(String, String, String, Expr),
    MapWrite(String, Expr, Expr, Expr),
    Assign(String, Option<Expr>, Expr),
    If(Expr, Block, Block),
    When(Expr, Block),
    For(String, Expr, Expr, Block),
    Assert(Expr),
    AssertBool(Expr),
    AssertRange(Expr, RangeSpec),
    Assume(Expr),
    Reject,
    Lookup(String, Vec<Expr>),
    Emit(Side, String, Vec<Expr>, Expr),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Member {
    Rows(BigInt),
    ObserveWhen(Expr),
    Column(Role, String, TypeRef),
    Gen(Block),
    Constraints(Block),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PublicBody {
    Predicate(Expr),
    Rows(Vec<Vec<Expr>>),
    Functional(Vec<String>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Field(FieldSpec),
    Const(String, TypeRef, Expr),
    Public(String, Params, PublicBody),
    Bus(String, Params, Vec<Balance>),
    Map(String, Params, TypeRef, Vec<Init>),
    Table(String, Vec<Member>),
    Boundary(Vec<Member>),
    Verify(Vec<VerifyProp>),
}

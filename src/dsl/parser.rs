//! Lowers the Pest parse tree into ZIVER syntax nodes.

use super::ast::*;
use crate::{field::FieldSpec, ir::SymType};
use anyhow::{Result, anyhow};
use num_bigint::BigInt;
use pest::{Parser, iterators::Pair};

#[derive(pest_derive::Parser)]
#[grammar = "dsl/grammar.pest"]
struct DslParser;

type Token<'a> = Pair<'a, Rule>;

pub fn parse(source: &str) -> Result<Vec<Item>> {
    let file = DslParser::parse(Rule::file, source)
        .map_err(|e| anyhow!("{e}"))?
        .next()
        .unwrap();
    Ok(file
        .into_inner()
        .filter(|pair| pair.as_rule() != Rule::EOI)
        .map(parse_item)
        .collect())
}

fn only_child(pair: Token<'_>) -> Token<'_> {
    pair.into_inner().next().unwrap()
}

fn text(pair: Token<'_>) -> String {
    pair.as_str().into()
}

fn parse_int(pair: Token<'_>) -> BigInt {
    let raw = pair.as_str();
    let (digits, base) = raw.strip_prefix("0x").map_or((raw, 10), |hex| (hex, 16));
    BigInt::parse_bytes(digits.as_bytes(), base).unwrap()
}

fn parse_scalar(pair: Token<'_>) -> SymType {
    match pair.as_str() {
        "field" => SymType::Field,
        "int" => SymType::Int,
        "bool" => SymType::Bool,
        width => SymType::Uint(width[1..].parse().unwrap()),
    }
}

fn parse_type(pair: Token<'_>) -> TypeRef {
    if pair.as_rule() == Rule::array_ty {
        let mut parts = pair.into_inner();
        TypeRef::Array(
            parse_scalar(parts.next().unwrap()),
            parse_expr(parts.next().unwrap()),
        )
    } else {
        TypeRef::Scalar(parse_scalar(pair))
    }
}

fn parse_params(pair: Token<'_>) -> Params {
    pair.into_inner()
        .map(|param| {
            let mut parts = param.into_inner();
            (
                text(parts.next().unwrap()),
                parse_type(parts.next().unwrap()),
            )
        })
        .collect()
}

fn parse_exprs(pair: Token<'_>) -> Vec<Expr> {
    pair.into_inner().map(parse_expr).collect()
}

fn parse_item(pair: Token<'_>) -> Item {
    let rule = pair.as_rule();
    let mut parts = pair.into_inner();
    let first = parts.next();
    let mut next = || parts.next().unwrap();
    match rule {
        Rule::field_decl => {
            let spec = first.unwrap();
            Item::Field(match spec.as_str() {
                "BabyBear" => FieldSpec::BabyBear,
                "KoalaBear" => FieldSpec::KoalaBear,
                "M31" => FieldSpec::M31,
                "Goldilocks" => FieldSpec::Goldilocks,
                "BN254" => FieldSpec::BN254,
                _ => FieldSpec::Custom(parse_int(only_child(spec))),
            })
        }
        Rule::const_decl => {
            Item::Const(text(first.unwrap()), parse_type(next()), parse_expr(next()))
        }
        Rule::public_table => {
            let mut body = next();
            let args = if body.as_rule() == Rule::param_list {
                let args = parse_params(body);
                body = next();
                args
            } else {
                vec![]
            };
            Item::Public(
                text(first.unwrap()),
                args,
                match body.as_rule() {
                    Rule::predicate_clause => PublicBody::Predicate(parse_expr(only_child(body))),
                    Rule::rows_clause => {
                        PublicBody::Rows(body.into_inner().map(parse_exprs).collect())
                    }
                    _ => PublicBody::Functional(body.into_inner().map(text).collect()),
                },
            )
        }
        Rule::bus_decl => {
            let mut rest = parts.peekable();
            let args = if rest.peek().is_some_and(|p| p.as_rule() == Rule::param_list) {
                parse_params(rest.next().unwrap())
            } else {
                vec![]
            };
            Item::Bus(
                text(first.unwrap()),
                args,
                rest.map(|prop| match only_child(prop).as_str() {
                    "int" => Balance::Int,
                    _ => Balance::Field,
                })
                .collect(),
            )
        }
        Rule::map_decl => Item::Map(
            text(first.unwrap()),
            parse_params(next()),
            parse_type(next()),
            parts
                .map(|prop| match only_child(prop).as_str() {
                    "public" => Init::Public,
                    "arbitrary" => Init::Arbitrary,
                    _ => Init::Zero,
                })
                .collect(),
        ),
        Rule::table_decl => Item::Table(text(first.unwrap()), parts.map(parse_member).collect()),
        Rule::boundary_decl => {
            Item::Boundary(first.into_iter().chain(parts).map(parse_member).collect())
        }
        Rule::verify_decl => Item::Verify(
            first
                .into_iter()
                .chain(parts)
                .map(|prop| {
                    let prop_rule = prop.as_rule();
                    let val = only_child(prop);
                    match prop_rule {
                        Rule::mode_prop => VerifyProp::Mode(match val.as_str() {
                            "under" => Mode::Under,
                            "over" => Mode::Over,
                            _ => Mode::Both,
                        }),
                        Rule::solver_prop => VerifyProp::Solver(match val.as_str() {
                            "z3_nia" => Solver::Z3Nia,
                            "cvc5_ff" => Solver::Cvc5Ff,
                            _ => Solver::Auto,
                        }),
                        Rule::refine_prop => VerifyProp::Refine(val.as_str() == "true"),
                        Rule::refine_rows_prop => VerifyProp::RefineRows(parse_int(val)),
                        _ => VerifyProp::Scope(match val.as_str() {
                            "row" => Scope::Row,
                            "trace" => Scope::Trace,
                            _ => Scope::Auto,
                        }),
                    }
                })
                .collect(),
        ),
        _ => unreachable!(),
    }
}

fn parse_member(pair: Token<'_>) -> Member {
    match pair.as_rule() {
        Rule::rows_prop => Member::Rows(parse_int(only_child(pair))),
        Rule::observe_prop => Member::ObserveWhen(parse_expr(only_child(pair))),
        Rule::gen_block => Member::Gen(parse_block(only_child(pair))),
        Rule::constraints_block => Member::Constraints(parse_block(only_child(pair))),
        _ => {
            let mut parts = pair.into_inner();
            let role = match parts.next().unwrap().as_str() {
                "pub" => Role::Pub,
                "wit" => Role::Wit,
                _ => Role::Aux,
            };
            Member::Column(
                role,
                text(parts.next().unwrap()),
                parse_type(parts.next().unwrap()),
            )
        }
    }
}

fn parse_block(pair: Token<'_>) -> Block {
    pair.into_inner().map(parse_stmt).collect()
}

fn parse_stmt(pair: Token<'_>) -> Stmt {
    let rule = pair.as_rule();
    let mut parts = pair.into_inner();
    let mut next = || parts.next().unwrap();
    let bin = |op, lhs, rhs| Expr::Binary(op, Box::new(lhs), Box::new(rhs));
    match rule {
        Rule::let_map_read => {
            Stmt::MapRead(text(next()), text(next()), text(next()), parse_expr(next()))
        }
        Rule::let_decl => {
            let name = text(next());
            let second = next();
            if second.as_rule() == Rule::expr {
                Stmt::Let(name, None, parse_expr(second))
            } else {
                Stmt::Let(name, Some(parse_type(second)), parse_expr(next()))
            }
        }
        Rule::map_write => Stmt::MapWrite(
            text(next()),
            parse_expr(next()),
            parse_expr(next()),
            parse_expr(next()),
        ),
        Rule::assign_stmt => {
            let mut lvalue = next().into_inner();
            Stmt::Assign(
                text(lvalue.next().unwrap()),
                lvalue.next().map(parse_expr),
                parse_expr(next()),
            )
        }
        Rule::if_stmt => Stmt::If(
            parse_expr(next()),
            parse_block(next()),
            parts.next().map_or_else(Vec::new, |branch| {
                if branch.as_rule() == Rule::if_stmt {
                    vec![parse_stmt(branch)]
                } else {
                    parse_block(branch)
                }
            }),
        ),
        Rule::when_stmt => Stmt::When(parse_expr(next()), parse_block(next())),
        Rule::for_stmt => Stmt::For(
            text(next()),
            parse_expr(next()),
            parse_expr(next()),
            parse_block(next()),
        ),
        Rule::assert_eq_stmt => Stmt::Assert(bin(Op::Eq, parse_expr(next()), parse_expr(next()))),
        Rule::assert_ne_stmt => Stmt::Assert(bin(Op::Ne, parse_expr(next()), parse_expr(next()))),
        Rule::assert_zero_stmt => {
            Stmt::Assert(bin(Op::Eq, parse_expr(next()), Expr::Int(0.into())))
        }
        Rule::assert_bool_stmt => Stmt::AssertBool(parse_expr(next())),
        Rule::assert_range_stmt => {
            let value = parse_expr(next());
            let spec = next();
            Stmt::AssertRange(
                value,
                if spec.as_rule() == Rule::range_bounds {
                    let mut bounds = spec.into_inner();
                    RangeSpec::Bounds(
                        parse_expr(bounds.next().unwrap()),
                        parse_expr(bounds.next().unwrap()),
                    )
                } else {
                    RangeSpec::Type(parse_scalar(spec))
                },
            )
        }
        Rule::assert_stmt => Stmt::Assert(parse_expr(next())),
        Rule::assume_stmt => Stmt::Assume(parse_expr(next())),
        Rule::reject_stmt => Stmt::Reject,
        Rule::lookup_stmt => Stmt::Lookup(
            text(next()),
            parts.next().map_or_else(Vec::new, parse_exprs),
        ),
        Rule::send_stmt | Rule::receive_stmt => Stmt::Emit(
            if rule == Rule::send_stmt {
                Side::Send
            } else {
                Side::Receive
            },
            text(next()),
            parse_exprs(next()),
            parse_expr(next()),
        ),
        _ => unreachable!(),
    }
}

fn parse_expr(pair: Token<'_>) -> Expr {
    match pair.as_rule() {
        Rule::expr => parse_expr(only_child(pair)),
        Rule::int_lit => Expr::Int(parse_int(pair)),
        Rule::bool_lit => Expr::Bool(pair.as_str() == "true"),
        Rule::ident => Expr::Name(text(pair)),
        Rule::call => {
            let mut parts = pair.into_inner();
            Expr::Call(
                text(parts.next().unwrap()),
                parts.next().map_or_else(Vec::new, parse_exprs),
            )
        }
        Rule::postfix => {
            let mut parts = pair.into_inner();
            let base = parse_expr(parts.next().unwrap());
            parts.fold(base, |acc, idx| {
                Expr::Index(Box::new(acc), Box::new(parse_expr(only_child(idx))))
            })
        }
        Rule::unary => {
            let mut parts = pair.into_inner();
            let operand = parse_expr(parts.next_back().unwrap());
            parts.rev().fold(operand, |acc, op| {
                Expr::Unary(
                    if op.as_str() == "!" {
                        Unary::Not
                    } else {
                        Unary::Neg
                    },
                    Box::new(acc),
                )
            })
        }
        _ => {
            let mut parts = pair.into_inner();
            let mut lhs = parse_expr(parts.next().unwrap());
            while let Some(op_tok) = parts.next() {
                let op = match op_tok.as_str() {
                    "||" => Op::Or,
                    "&&" => Op::And,
                    "==" => Op::Eq,
                    "!=" => Op::Ne,
                    "<" => Op::Lt,
                    "<=" => Op::Le,
                    ">" => Op::Gt,
                    ">=" => Op::Ge,
                    "+" => Op::Add,
                    "-" => Op::Sub,
                    "*" => Op::Mul,
                    "/" => Op::Div,
                    "%" => Op::Mod,
                    _ => unreachable!(),
                };
                lhs = Expr::Binary(
                    op,
                    Box::new(lhs),
                    Box::new(parse_expr(parts.next().unwrap())),
                );
            }
            lhs
        }
    }
}

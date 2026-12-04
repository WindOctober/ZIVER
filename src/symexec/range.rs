//! Tracks integer intervals for symbolic terms and active path facts.

use crate::ir::{BitOp, BoolExpr, Formula, SymExpr, SymType, Term, euclidean, resolve::bounds};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::{collections::HashMap, rc::Rc};

pub type ClosedInterval = (BigInt, BigInt);
pub fn type_interval(ty: SymType, modulus: &BigInt) -> Option<ClosedInterval> {
    bounds(ty, modulus)
}

#[derive(Clone, Default)]
pub(super) struct Interval {
    lower: Option<BigInt>,
    upper: Option<BigInt>,
}

/// A totalized divisor: `ite(x != 0, x, k)` with k nonzero.
pub(crate) fn nonzero_selector(t: &Term) -> bool {
    matches!(&**t,SymExpr::Ite(c,x,k) if matches!(&**k,SymExpr::Const(n) if !n.is_zero()) && selects_nonzero(c,x))
}
fn selects_nonzero(c: &Formula, x: &Term) -> bool {
    matches!(&**c,BoolExpr::Ne(a,b) if Rc::ptr_eq(a,x) && matches!(&**b,SymExpr::Const(n) if n.is_zero()))
}

type VariableBounds = HashMap<String, Interval>;

#[derive(Default)]
pub struct Ranges {
    modulus: Option<BigInt>,
    overrides: VariableBounds,
    values: HashMap<*const SymExpr, (Term, Option<ClosedInterval>)>,
    scope_depth: usize,
    undo: Vec<(String, Option<Interval>)>,
}
impl Ranges {
    pub(crate) fn has_empty_interval(&self) -> bool {
        self.overrides.values().any(|i| {
            i.lower
                .as_ref()
                .zip(i.upper.as_ref())
                .is_some_and(|(lo, hi)| lo > hi)
        })
    }
    fn set_modulus(&mut self, modulus: &BigInt) {
        if self.modulus.as_ref() != Some(modulus) {
            debug_assert!(self.undo.is_empty());
            self.values.clear();
            self.overrides.clear();
            self.modulus = Some(modulus.clone());
        }
    }

    pub(super) fn checkpoint(&mut self) -> usize {
        self.scope_depth += 1;
        self.undo.len()
    }

    pub(super) fn restore(&mut self, checkpoint: usize) {
        self.scope_depth -= 1;
        if self.undo.len() != checkpoint {
            for (name, previous) in self.undo.drain(checkpoint..).rev() {
                if let Some(previous) = previous {
                    self.overrides.insert(name, previous);
                } else {
                    self.overrides.remove(&name);
                }
            }
            self.values.clear();
        }
    }

    pub(crate) fn refine(&mut self, condition: &Formula, modulus: &BigInt) {
        self.set_modulus(modulus);
        self.refine_predicate(condition, false, modulus);
    }

    /// Record bounds proved by an unconditional definition in the current context.
    pub(crate) fn bind_variable(
        &mut self,
        name: &str,
        ty: SymType,
        (lo, hi): ClosedInterval,
        modulus: &BigInt,
    ) {
        self.set_modulus(modulus);
        self.tighten(name, ty, Some(lo), Some(hi), modulus);
    }

    fn refine_predicate(&mut self, condition: &Formula, negated: bool, modulus: &BigInt) {
        use BoolExpr::*;
        let (left, right, comparison) = match &**condition {
            And(parts) if !negated => {
                for part in parts {
                    self.refine_predicate(part, false, modulus);
                }
                return;
            }
            Or(parts) if negated => {
                for part in parts {
                    self.refine_predicate(part, true, modulus);
                }
                return;
            }
            Not(inner) => return self.refine_predicate(inner, !negated, modulus),
            Range {
                value, min, max, ..
            } if !negated => {
                if let SymExpr::Var(name, ty) = &**value {
                    self.tighten(name, *ty, Some(min.clone()), Some(max.clone()), modulus);
                }
                return;
            }
            Eq(left, right) => (
                left,
                right,
                if negated {
                    Comparison::Ne
                } else {
                    Comparison::Eq
                },
            ),
            Ne(left, right) => (
                left,
                right,
                if negated {
                    Comparison::Eq
                } else {
                    Comparison::Ne
                },
            ),
            Lt(left, right) if negated => (right, left, Comparison::Le),
            Le(left, right) if negated => (right, left, Comparison::Lt),
            Gt(left, right) if negated => (left, right, Comparison::Le),
            Ge(left, right) if negated => (left, right, Comparison::Lt),
            Lt(left, right) | Gt(right, left) => (left, right, Comparison::Lt),
            Le(left, right) | Ge(right, left) => (left, right, Comparison::Le),
            _ => return,
        };
        let (name, ty, constant, reversed) = match (&**left, &**right) {
            (SymExpr::Var(name, ty), SymExpr::Const(constant)) => (name, *ty, constant, false),
            (SymExpr::Const(constant), SymExpr::Var(name, ty)) => (name, *ty, constant, true),
            _ => return,
        };
        let (lower, upper) = match comparison {
            Comparison::Eq => (Some(constant.clone()), Some(constant.clone())),
            Comparison::Lt if reversed => (Some(constant + 1), None),
            Comparison::Le if reversed => (Some(constant.clone()), None),
            Comparison::Lt => (None, Some(constant - 1)),
            Comparison::Le => (None, Some(constant.clone())),
            Comparison::Ne => {
                let bounds = self.variable_interval(name, ty, modulus);
                (
                    (bounds.lower.as_ref() == Some(constant)).then(|| constant + 1),
                    (bounds.upper.as_ref() == Some(constant)).then(|| constant - 1),
                )
            }
        };
        self.tighten(name, ty, lower, upper, modulus);
    }

    fn variable_interval(&self, name: &str, ty: SymType, modulus: &BigInt) -> Interval {
        self.overrides.get(name).cloned().unwrap_or_else(|| {
            type_interval(ty, modulus).map_or_else(Interval::default, |(lower, upper)| Interval {
                lower: Some(lower),
                upper: Some(upper),
            })
        })
    }

    fn tighten(
        &mut self,
        name: &str,
        ty: SymType,
        lower: Option<BigInt>,
        upper: Option<BigInt>,
        modulus: &BigInt,
    ) {
        let bounds = self.variable_interval(name, ty, modulus);
        let lower = lower.filter(|lower| bounds.lower.as_ref().is_none_or(|old| lower > old));
        let upper = upper.filter(|upper| bounds.upper.as_ref().is_none_or(|old| upper < old));
        if lower.is_some() || upper.is_some() {
            let previous = self.overrides.insert(
                name.to_owned(),
                Interval {
                    lower: lower.or(bounds.lower),
                    upper: upper.or(bounds.upper),
                },
            );
            if self.scope_depth != 0 {
                self.undo.push((name.to_owned(), previous));
            }
            self.values.clear();
        }
    }

    pub fn interval(&mut self, term: &Term, modulus: &BigInt) -> Option<ClosedInterval> {
        self.set_modulus(modulus);
        let key = Rc::as_ptr(term);
        if let Some((_, bounds)) = self.values.get(&key) {
            return bounds.clone();
        }
        let bounds = self.compute(term, modulus);
        self.values.insert(key, (term.clone(), bounds.clone()));
        bounds
    }

    fn compute(&mut self, term: &Term, modulus: &BigInt) -> Option<ClosedInterval> {
        use SymExpr::*;
        Some(match &**term {
            Const(value) => (value.clone(), value.clone()),
            Var(name, ty) => {
                let Interval { lower, upper } = self.variable_interval(name, *ty, modulus);
                (lower?, upper?)
            }
            Neg(operand) => {
                let (lo, hi) = self.interval(operand, modulus)?;
                (-hi, -lo)
            }
            Add(operands) => {
                operands
                    .iter()
                    .try_fold((0.into(), 0.into()), |(lo, hi), operand| {
                        let (min, max) = self.interval(operand, modulus)?;
                        Some((lo + min, hi + max))
                    })?
            }
            Sub(left, right) => {
                let (lo, hi) = self.interval(left, modulus)?;
                let (min, max) = self.interval(right, modulus)?;
                (lo - max, hi - min)
            }
            Mul(factors) => factors
                .iter()
                .try_fold((1.into(), 1.into()), |(lo, hi), factor| {
                    let (min, max) = self.interval(factor, modulus)?;
                    let endpoints: [BigInt; 4] = [&lo * &min, &lo * &max, &hi * &min, &hi * &max];
                    Some((
                        endpoints.iter().min()?.clone(),
                        endpoints.iter().max()?.clone(),
                    ))
                })?,
            Div(dividend, divisor) => {
                let (a, b) = self.interval(dividend, modulus)?;
                let (c, d) = self.interval(divisor, modulus)?;
                if c <= BigInt::zero() && d >= BigInt::zero() {
                    if !nonzero_selector(divisor) {
                        return None;
                    }
                    let m = a.abs().max(b.abs());
                    return Some((-&m, m));
                }
                let mut q = [
                    euclidean(&a, &c)?.0,
                    euclidean(&a, &d)?.0,
                    euclidean(&b, &c)?.0,
                    euclidean(&b, &d)?.0,
                ];
                q.sort();
                (q[0].clone(), q[3].clone())
            }
            Mod(dividend, divisor) => {
                let (lo, hi) = self.interval(divisor, modulus)?;
                if lo <= BigInt::zero() && hi >= BigInt::zero() && !nonzero_selector(divisor) {
                    return None;
                }
                let mut max = lo.abs().max(hi.abs()) - BigInt::one();
                if let Some((min, upper)) = self.interval(dividend, modulus) {
                    if min == upper && lo == hi {
                        let (_, r) = euclidean(&min, &lo)?;
                        return Some((r.clone(), r));
                    }
                    if lo == hi && !min.is_negative() && upper < lo.abs() {
                        return Some((min, upper));
                    }
                    if !min.is_negative() {
                        max = max.min(upper);
                    }
                }
                (0.into(), max)
            }
            Ite(condition, then_term, else_term) => {
                let (mut lo, mut hi) = self.interval(then_term, modulus)?;
                // For ite(x != 0, x, fallback), zero cannot be an endpoint
                // of the selected x arm. This does not refine x's domain.
                if selects_nonzero(condition, then_term) {
                    if lo.is_positive() || hi.is_negative() {
                        return Some((lo, hi));
                    }
                    if lo.is_zero() && hi.is_zero() {
                        return self.interval(else_term, modulus);
                    }
                    if lo.is_zero() {
                        lo = 1.into();
                    } else if hi.is_zero() {
                        hi = (-1).into();
                    }
                }
                let (min, max) = self.interval(else_term, modulus)?;
                (lo.min(min), hi.max(max))
            }
            Bitwise(op, lhs, rhs) => {
                let (lo, hi) = self.interval(lhs, modulus)?;
                let (min, max) = self.interval(rhs, modulus)?;
                if lo.is_negative() || min.is_negative() {
                    return None;
                }
                let hi = match op {
                    BitOp::And => hi.min(max),
                    BitOp::Or | BitOp::Xor => (BigInt::one() << hi.bits().max(max.bits())) - 1,
                };
                (0.into(), hi)
            }
            Pow2(exponent) => {
                let (lo, hi) = self.interval(exponent, modulus)?;
                let hi = hi.to_usize().filter(|hi| *hi <= 4096)?;
                (BigInt::one() << lo.to_usize()?, BigInt::one() << hi)
            }
        })
    }
}

enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
}

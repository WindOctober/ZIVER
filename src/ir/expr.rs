//! Defines shared symbolic terms and formulas with local simplification.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::{collections::HashMap, rc::Rc};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymType {
    Field,
    Bool,
    Uint(usize),
    Int,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BitOp {
    And,
    Or,
    Xor,
}
pub type Term = Rc<SymExpr>;
pub type Formula = Rc<BoolExpr>;
#[derive(Clone, Debug)]
pub enum SymExpr {
    Const(BigInt),
    Var(String, SymType),
    Neg(Term),
    Add(Vec<Term>),
    Sub(Term, Term),
    Mul(Vec<Term>),
    Div(Term, Term),
    Mod(Term, Term),
    Ite(Formula, Term, Term),
    // The unbounded-integer cases use well-founded integer recurrences in Z3.
    Bitwise(BitOp, Term, Term),
    Pow2(Term),
}
#[derive(Clone, Debug)]
pub enum BoolExpr {
    Bool(bool),
    Not(Formula),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Formula, Formula),
    Eq(Term, Term),
    Ne(Term, Term),
    Lt(Term, Term),
    Le(Term, Term),
    Gt(Term, Term),
    Ge(Term, Term),
    ModZero(Term, BigInt),
    Range {
        value: Term,
        min: BigInt,
        max: BigInt,
        bits: Option<usize>,
    },
}

pub fn int(n: impl Into<BigInt>) -> Term {
    Rc::new(SymExpr::Const(n.into()))
}
pub fn var(name: impl Into<String>, ty: SymType) -> Term {
    Rc::new(SymExpr::Var(name.into(), ty))
}
pub fn boolean(v: bool) -> Formula {
    Rc::new(BoolExpr::Bool(v))
}
pub fn known(e: &Term) -> Option<&BigInt> {
    if let SymExpr::Const(n) = &**e {
        Some(n)
    } else {
        None
    }
}
pub fn truth(b: &Formula) -> Option<bool> {
    if let BoolExpr::Bool(t) = **b {
        Some(t)
    } else {
        None
    }
}
pub fn neg(e: Term) -> Term {
    if let Some(n) = known(&e) {
        int(-n)
    } else {
        Rc::new(SymExpr::Neg(e))
    }
}
fn assoc(xs: impl IntoIterator<Item = Term>, multiply: bool) -> Term {
    let mut result = Vec::new();
    let mut c = BigInt::from(u8::from(multiply));
    for x in xs {
        if let Some(n) = known(&x) {
            if multiply {
                c *= n;
            } else {
                c += n;
            }
        } else {
            // Flatten owned nodes, but retain shared subexpressions as DAG edges.
            match Rc::try_unwrap(x) {
                Ok(SymExpr::Add(xs)) if !multiply => result.extend(xs),
                Ok(SymExpr::Mul(xs)) if multiply => result.extend(xs),
                Ok(other) => result.push(Rc::new(other)),
                Err(shared) => result.push(shared),
            }
        }
    }
    if multiply && c.is_zero() {
        return int(0);
    }
    if result.is_empty() || if multiply { !c.is_one() } else { !c.is_zero() } {
        result.push(int(c));
    }
    if result.len() == 1 {
        result.pop().unwrap()
    } else if multiply {
        Rc::new(SymExpr::Mul(result))
    } else {
        Rc::new(SymExpr::Add(result))
    }
}
pub fn add(xs: impl IntoIterator<Item = Term>) -> Term {
    assoc(xs, false)
}
pub fn mul(xs: impl IntoIterator<Item = Term>) -> Term {
    assoc(xs, true)
}
pub fn sub(a: Term, b: Term) -> Term {
    match (known(&a), known(&b)) {
        _ if Rc::ptr_eq(&a, &b) => int(0),
        (Some(a), Some(b)) => int(a - b),
        (_, Some(b)) if b.is_zero() => a,
        _ => Rc::new(SymExpr::Sub(a, b)),
    }
}
pub fn euclidean(a: &BigInt, b: &BigInt) -> Option<(BigInt, BigInt)> {
    if b.is_zero() {
        return None;
    }
    let m = b.abs();
    let r = ((a % &m) + &m) % &m;
    Some(((a - &r) / b, r))
}
pub fn div(a: Term, b: Term) -> Term {
    if let Some((q, _)) = known(&a).zip(known(&b)).and_then(|(a, b)| euclidean(a, b)) {
        int(q)
    } else {
        Rc::new(SymExpr::Div(a, b))
    }
}
pub fn modulo(a: Term, b: Term) -> Term {
    if let Some((_, r)) = known(&a).zip(known(&b)).and_then(|(a, b)| euclidean(a, b)) {
        int(r)
    } else {
        Rc::new(SymExpr::Mod(a, b))
    }
}

pub(crate) fn residue_operand<'a>(term: &'a Term, modulus: &BigInt) -> Option<&'a Term> {
    match &**term {
        SymExpr::Mod(operand, divisor) if known(divisor) == Some(modulus) => Some(operand),
        _ => None,
    }
}

/// Strips reductions beneath a reduction by the same modulus, through polynomial nodes only.
#[derive(Default)]
pub(crate) struct ResidueNormalizer {
    stripped: HashMap<*const SymExpr, (Term, Term)>,
}

impl ResidueNormalizer {
    // Each normalizer is used with a single modulus.
    pub(crate) fn strip(&mut self, term: &Term, modulus: &BigInt) -> Term {
        let key = Rc::as_ptr(term);
        if let Some((_, stripped)) = self.stripped.get(&key) {
            return stripped.clone();
        }
        use SymExpr::*;
        let stripped = match &**term {
            Mod(operand, divisor) if known(divisor) == Some(modulus) => {
                self.strip(operand, modulus)
            }
            Add(operands) | Mul(operands) => {
                let stripped: Vec<_> = operands
                    .iter()
                    .map(|term| self.strip(term, modulus))
                    .collect();
                if operands
                    .iter()
                    .zip(&stripped)
                    .all(|(before, after)| Rc::ptr_eq(before, after))
                {
                    term.clone()
                } else if matches!(&**term, Add(_)) {
                    add(stripped)
                } else {
                    mul(stripped)
                }
            }
            Sub(left, right) => {
                let lhs = self.strip(left, modulus);
                let rhs = self.strip(right, modulus);
                if Rc::ptr_eq(left, &lhs) && Rc::ptr_eq(right, &rhs) {
                    term.clone()
                } else {
                    sub(lhs, rhs)
                }
            }
            Neg(operand) => {
                let stripped = self.strip(operand, modulus);
                if Rc::ptr_eq(operand, &stripped) {
                    term.clone()
                } else {
                    neg(stripped)
                }
            }
            _ => return term.clone(),
        };
        self.stripped.insert(key, (term.clone(), stripped.clone()));
        stripped
    }
}
pub fn bitwise_int(op: BitOp, a: Term, b: Term) -> Term {
    if let Some((a, b)) = known(&a).zip(known(&b)) {
        return int(match op {
            BitOp::And => a & b,
            BitOp::Or => a | b,
            BitOp::Xor => a ^ b,
        });
    }
    if Rc::ptr_eq(&a, &b) {
        return if op == BitOp::Xor { int(0) } else { a };
    }
    if known(&a).is_some_and(Zero::is_zero) {
        return if op == BitOp::And { a } else { b };
    }
    if known(&b).is_some_and(Zero::is_zero) {
        return if op == BitOp::And { b } else { a };
    }
    Rc::new(SymExpr::Bitwise(op, a, b))
}
pub fn pow2(e: Term) -> Term {
    use num_traits::ToPrimitive;
    if let Some(w) = known(&e)
        .and_then(ToPrimitive::to_usize)
        .filter(|w| *w <= 4096)
    {
        int(BigInt::one() << w)
    } else {
        Rc::new(SymExpr::Pow2(e))
    }
}
pub fn ite(c: Formula, a: Term, b: Term) -> Term {
    match truth(&c) {
        Some(true) => a,
        Some(false) => b,
        None if Rc::ptr_eq(&a, &b) || known(&a).zip(known(&b)).is_some_and(|(a, b)| a == b) => a,
        None => Rc::new(SymExpr::Ite(c, a, b)),
    }
}
pub fn indicator(b: Formula) -> Term {
    ite(b, int(1), int(0))
}
pub fn not(b: Formula) -> Formula {
    match &*b {
        BoolExpr::Bool(t) => boolean(!t),
        BoolExpr::Not(b) => b.clone(),
        _ => Rc::new(BoolExpr::Not(b)),
    }
}
fn connective(xs: impl IntoIterator<Item = Formula>, conjunct: bool) -> Formula {
    let mut result = Vec::new();
    for x in xs {
        if let Some(v) = truth(&x) {
            if v != conjunct {
                return boolean(v);
            }
        } else {
            match Rc::try_unwrap(x) {
                Ok(BoolExpr::And(xs)) if conjunct => result.extend(xs),
                Ok(BoolExpr::Or(xs)) if !conjunct => result.extend(xs),
                Ok(other) => result.push(Rc::new(other)),
                Err(shared) => result.push(shared),
            }
        }
    }
    match result.len() {
        0 => boolean(conjunct),
        1 => result.pop().unwrap(),
        _ => Rc::new(if conjunct {
            BoolExpr::And(result)
        } else {
            BoolExpr::Or(result)
        }),
    }
}
pub fn and(xs: impl IntoIterator<Item = Formula>) -> Formula {
    connective(xs, true)
}
pub fn or(xs: impl IntoIterator<Item = Formula>) -> Formula {
    connective(xs, false)
}
pub fn implies(a: Formula, b: Formula) -> Formula {
    match (truth(&a), truth(&b)) {
        (Some(false), _) | (_, Some(true)) => boolean(true),
        (Some(true), _) => b,
        (_, Some(false)) => not(a),
        _ if Rc::ptr_eq(&a, &b) => boolean(true),
        _ => Rc::new(BoolExpr::Implies(a, b)),
    }
}
macro_rules! cmp {
    ($name:ident, $variant:ident, $op:tt) => { pub fn $name(a: Term, b: Term) -> Formula {
        if let Some((a,b)) = known(&a).zip(known(&b)) { boolean(a $op b) }
        else if Rc::ptr_eq(&a,&b) { boolean(0 $op 0) }
        else { Rc::new(BoolExpr::$variant(a,b)) }
    } };
}
cmp!(eq, Eq, ==);
cmp!(ne, Ne, !=);
cmp!(lt, Lt, <);
cmp!(le, Le, <=);
cmp!(gt, Gt, >);
cmp!(ge, Ge, >=);
pub(crate) fn mod_zero(term: Term, modulus: BigInt) -> Formula {
    if let Some(value) = known(&term) {
        boolean((value % &modulus).is_zero())
    } else {
        Rc::new(BoolExpr::ModZero(term, modulus))
    }
}
pub fn nonzero(e: Term) -> Formula {
    if let SymExpr::Ite(b, x, y) = &*e
        && known(x).is_some_and(One::is_one)
        && known(y).is_some_and(Zero::is_zero)
    {
        return b.clone();
    }
    ne(e, int(0))
}
pub fn in_range(value: Term, min: BigInt, max: BigInt, bits: Option<usize>) -> Formula {
    if let Some(n) = known(&value) {
        boolean(&min <= n && n <= &max)
    } else {
        Rc::new(BoolExpr::Range {
            value,
            min,
            max,
            bits,
        })
    }
}
pub fn tuple_eq(a: &[Term], b: &[Term]) -> Formula {
    debug_assert_eq!(a.len(), b.len());
    and(a.iter().zip(b).map(|(a, b)| eq(a.clone(), b.clone())))
}

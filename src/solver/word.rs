//! Exact QF_BV solver path for bounded integer cones using sufficient two's-complement widths.
use super::SmtVerdict;
use crate::{ir::*, symexec::range::Ranges};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    rc::Rc,
    time::Instant,
};
use z3::{
    Params, SatResult, Solver,
    ast::{Ast, BV, Bool},
};

type Ints = HashMap<*const SymExpr, BV>;
struct Encoder<'a> {
    p: &'a BigInt,
    ranges: Ranges,
    terms: Ints,
    bools: HashMap<*const BoolExpr, Bool>,
    vars: BTreeMap<String, BV>,
    solver: Solver,
}
fn power_of_two(t: &Term) -> Option<&BigInt> {
    known(t).filter(|k| k.is_positive() && (*k & (*k - 1u8)).is_zero())
}
fn has_word_ops(f: &Formula) -> bool {
    #[derive(Default)]
    struct Scan {
        terms: HashSet<*const SymExpr>,
        preds: HashSet<*const BoolExpr>,
    }
    impl Scan {
        fn term(&mut self, t: &Term) -> bool {
            if !self.terms.insert(Rc::as_ptr(t)) {
                return false;
            }
            use SymExpr::*;
            match &**t {
                Const(_) | Var(..) => false,
                Bitwise(..) | Pow2(_) => true,
                Mul(xs) if xs.iter().filter(|x| known(x).is_none()).nth(1).is_some() => true,
                Div(_, d) | Mod(_, d) if power_of_two(d).is_some() => true,
                Add(xs) | Mul(xs) => xs.iter().any(|x| self.term(x)),
                Neg(x) => self.term(x),
                Sub(a, b) | Div(a, b) | Mod(a, b) => self.term(a) || self.term(b),
                Ite(c, a, b) => self.pred(c) || self.term(a) || self.term(b),
            }
        }
        fn pred(&mut self, f: &Formula) -> bool {
            if !self.preds.insert(Rc::as_ptr(f)) {
                return false;
            }
            use BoolExpr::*;
            match &**f {
                Bool(_) => false,
                Not(x) => self.pred(x),
                And(xs) | Or(xs) => xs.iter().any(|x| self.pred(x)),
                Implies(a, b) => self.pred(a) || self.pred(b),
                Range { value, .. } | ModZero(value, _) => self.term(value),
                Eq(a, b) | Ne(a, b) | Lt(a, b) | Le(a, b) | Gt(a, b) | Ge(a, b) => {
                    self.term(a) || self.term(b)
                }
            }
        }
    }
    Scan::default().pred(f)
}
fn width(n: &BigInt) -> Option<u32> {
    (n.bits() < 160).then(|| (n.bits() + 1) as u32)
}
fn lit(n: &BigInt, w: u32) -> BV {
    BV::from_str(w, &n.to_string()).unwrap()
}
fn resize(v: BV, w: u32) -> BV {
    match v.get_size().cmp(&w) {
        std::cmp::Ordering::Less => v.sign_ext(w - v.get_size()),
        std::cmp::Ordering::Greater => v.extract(w - 1, 0),
        _ => v,
    }
}
fn pair(a: BV, b: BV) -> (BV, BV) {
    let w = a.get_size().max(b.get_size());
    (resize(a, w), resize(b, w))
}
impl Encoder<'_> {
    fn term(&mut self, t: &Term) -> Option<BV> {
        let key = Rc::as_ptr(t);
        if let Some(v) = self.terms.get(&key) {
            return Some(v.clone());
        }
        if self.terms.len() > 8192 {
            return None;
        }
        let (lo, hi) = self.ranges.interval(t, self.p)?;
        if lo > hi {
            return None;
        }
        let w = width(&lo)?.max(width(&hi)?);
        use SymExpr::*;
        let v = match &**t {
            Const(x) => lit(x, w),
            Var(n, _) => {
                if let Some(v) = self.vars.get(n) {
                    v.clone()
                } else {
                    let v = BV::fresh_const("cell", w);
                    self.solver.assert(v.bvsge(lit(&lo, w)));
                    self.solver.assert(v.bvsle(lit(&hi, w)));
                    self.vars.insert(n.clone(), v.clone());
                    v
                }
            }
            Neg(x) => resize(self.term(x)?, w).bvneg(),
            Sub(a, b) => resize(self.term(a)?, w).bvsub(resize(self.term(b)?, w)),
            Add(xs) | Mul(xs) => {
                let mul = matches!(&**t, Mul(_));
                let mut v = BV::from_u64(mul.into(), w);
                for x in xs {
                    let x = resize(self.term(x)?, w);
                    v = if mul { v.bvmul(x) } else { v.bvadd(x) }
                }
                v
            }
            Bitwise(op, a, b) => {
                let a = resize(self.term(a)?, w);
                let b = resize(self.term(b)?, w);
                match op {
                    BitOp::And => a.bvand(b),
                    BitOp::Xor => a.bvxor(b),
                    BitOp::Or => a.bvor(b),
                }
            }
            Ite(c, a, b) => self
                .pred(c)?
                .ite(&resize(self.term(a)?, w), &resize(self.term(b)?, w)),
            Div(a, b) | Mod(a, b) => {
                if !self.ranges.interval(b, self.p)?.0.is_positive() {
                    return None;
                }
                let (x, y) = pair(self.term(a)?, self.term(b)?);
                let sz = x.get_size();
                let div = matches!(&**t, Div(..));
                if let Some(k) = power_of_two(b) {
                    if div {
                        x.bvashr(BV::from_u64(k.bits() - 1, sz))
                    } else {
                        x.bvand(lit(&(k - 1u8), sz))
                    }
                } else if div {
                    let q = x.bvsdiv(&y);
                    let r = x.bvsrem(&y);
                    r.bvslt(BV::from_u64(0, sz))
                        .ite(&q.bvsub(BV::from_u64(1, sz)), &q)
                } else {
                    x.bvsmod(y)
                }
            }
            Pow2(e) => {
                if self.ranges.interval(e, self.p)?.0.is_negative() {
                    return None;
                }
                BV::from_u64(1, w).bvshl(resize(self.term(e)?, w))
            }
        };
        let v = resize(v, w);
        self.terms.insert(key, v.clone());
        Some(v)
    }
    fn pred(&mut self, f: &Formula) -> Option<Bool> {
        let key = Rc::as_ptr(f);
        if let Some(b) = self.bools.get(&key) {
            return Some(b.clone());
        }
        use BoolExpr as B;
        let b = match &**f {
            B::Bool(b) => Bool::from_bool(*b),
            B::Not(x) => self.pred(x)?.not(),
            B::Implies(a, b) => self.pred(a)?.implies(self.pred(b)?),
            B::And(xs) | B::Or(xs) => {
                let terms = xs
                    .iter()
                    .map(|x| self.pred(x))
                    .collect::<Option<Vec<_>>>()?;
                if matches!(&**f, B::And(_)) {
                    Bool::and(&terms)
                } else {
                    Bool::or(&terms)
                }
            }
            B::Eq(a, b) | B::Ne(a, b) | B::Lt(a, b) | B::Le(a, b) | B::Gt(a, b) | B::Ge(a, b) => {
                let (x, y) = pair(self.term(a)?, self.term(b)?);
                match &**f {
                    B::Eq(..) => x.eq(y),
                    B::Ne(..) => x.eq(y).not(),
                    B::Lt(..) => x.bvslt(y),
                    B::Le(..) => x.bvsle(y),
                    B::Gt(..) => x.bvsgt(y),
                    _ => x.bvsge(y),
                }
            }
            B::ModZero(t, p) => {
                if !p.is_positive() {
                    return None;
                }
                let (x, y) = pair(self.term(t)?, lit(p, width(p)?));
                let w = x.get_size();
                x.bvsrem(y).eq(BV::from_u64(0, w))
            }
            B::Range {
                value, min, max, ..
            } => {
                let x = self.term(value)?;
                let (a, l) = pair(x.clone(), lit(min, width(min)?));
                let (b, h) = pair(x, lit(max, width(max)?));
                Bool::and(&[a.bvsge(l), b.bvsle(h)])
            }
        };
        self.bools.insert(key, b.clone());
        Some(b)
    }
}
pub(super) fn solve(f: &Formula, p: &BigInt, ms: u64) -> Option<SmtVerdict> {
    let start = Instant::now();
    if ms == 0 || !has_word_ops(f) {
        return None;
    }
    let mut e = Encoder {
        p,
        ranges: Ranges::default(),
        terms: HashMap::new(),
        bools: HashMap::new(),
        vars: BTreeMap::new(),
        solver: Solver::new_for_logic("QF_BV")?,
    };
    for c in crate::ir::reduce::conjuncts(f) {
        e.ranges.refine(&c, p)
    }
    let b = e.pred(f)?;
    e.solver.assert(b);
    let rem = ms.saturating_sub(start.elapsed().as_millis() as u64);
    if rem == 0 {
        return None;
    }
    let mut params = Params::new();
    params.set_u32("timeout", rem.min(u32::MAX as u64) as u32);
    e.solver.set_params(&params);
    match e.solver.check() {
        SatResult::Unknown => None,
        SatResult::Unsat => Some(SmtVerdict::Unsat),
        SatResult::Sat => {
            let m = e.solver.get_model()?;
            let mut values = BTreeMap::new();
            for (n, x) in e.vars {
                let v = m.eval(&x, true)?.to_int(true).simplify().to_string();
                values.insert(n, super::z3_nia::integer_text(v));
            }
            Some(SmtVerdict::Sat(values))
        }
    }
}

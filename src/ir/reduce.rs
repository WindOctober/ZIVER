//! Equivalence-preserving simplification of positive conjunctions.
use super::{
    rewrite::{self, Rewrite},
    *,
};
use crate::symexec::range::{Ranges, type_interval};
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use std::{
    collections::{BTreeMap, HashMap, HashSet, VecDeque},
    rc::Rc,
};

pub(crate) fn conjuncts(f: &Formula) -> Vec<Formula> {
    let mut out = Vec::new();
    let mut work = vec![f.clone()];
    let mut seen = HashSet::new();
    while let Some(f) = work.pop() {
        if !seen.insert(Rc::as_ptr(&f)) {
            continue;
        }
        if let BoolExpr::And(xs) = &*f {
            work.extend(xs.iter().rev().cloned())
        } else {
            out.push(f)
        }
    }
    out
}

/// Extracts a variable binding from an equality or canonical residue equation.
pub(crate) fn equation(f: &Formula, p: &BigInt) -> Option<(Term, Term)> {
    let BoolExpr::Eq(a, b) = &**f else {
        return None;
    };
    for (z, r) in [(a, b), (b, a)] {
        if known(z).is_some_and(Zero::is_zero) {
            let (d, field) = residue_operand(r, p).map_or((r, false), |d| (d, true));
            if let SymExpr::Sub(x, y) = &**d {
                for (x, y) in [(x, y), (y, x)] {
                    if field
                        && let SymExpr::Mul(factors) = &**x
                        && let [a, b] = factors.as_slice()
                    {
                        for (coef, v) in [(a, b), (b, a)] {
                            if matches!(&**v, SymExpr::Var(_, SymType::Field))
                                && let Some(inv) = known(coef).and_then(|k| k.modinv(p))
                            {
                                return Some((
                                    v.clone(),
                                    modulo(mul([int(inv), y.clone()]), int(p.clone())),
                                ));
                            }
                        }
                    }
                    if let SymExpr::Var(_, ty) = &**x
                        && (!field || *ty == SymType::Field)
                    {
                        return Some((
                            x.clone(),
                            if field {
                                modulo(y.clone(), int(p.clone()))
                            } else {
                                y.clone()
                            },
                        ));
                    }
                }
            }
        }
    }
    Some((a.clone(), b.clone()))
}

// A packed integer sum `B*q + r` with `0 <= r < B` uniquely determines `q` and `r`.
fn radix(lhs: &Term, rhs: &Term, ranges: &mut Ranges, p: &BigInt) -> Option<[Formula; 2]> {
    let SymExpr::Add(xs) = &**rhs else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    for (product, r) in [(&xs[0], &xs[1]), (&xs[1], &xs[0])] {
        let SymExpr::Mul(fs) = &**product else {
            continue;
        };
        if fs.len() != 2 || !matches!(&**r, SymExpr::Var(..)) {
            continue;
        }
        for (b, q) in [(&fs[0], &fs[1]), (&fs[1], &fs[0])] {
            if let Some(base) = known(b)
                && base > &BigInt::one()
                && matches!(&**q, SymExpr::Var(..))
                && ranges
                    .interval(r, p)
                    .is_some_and(|(l, h)| l >= BigInt::zero() && &h < base)
            {
                return Some([
                    eq(q.clone(), div(lhs.clone(), b.clone())),
                    eq(r.clone(), modulo(lhs.clone(), b.clone())),
                ]);
            }
        }
    }
    None
}

pub(crate) struct Residual {
    pub formula: Formula,
    pub bindings: HashMap<String, Term>,
}
pub(crate) fn reduce(f: &Formula, p: &BigInt) -> Residual {
    let mut ranges = Ranges::default();
    let outer = conjuncts(f);
    for h in &outer {
        ranges.refine(h, p)
    }
    let mut parts = Vec::new();
    for mut h in outer {
        let zero = match &*h {
            BoolExpr::ModZero(t, m) if m == p => Some(t),
            BoolExpr::Eq(a, b) if known(b).is_some_and(Zero::is_zero) => residue_operand(a, p),
            BoolExpr::Eq(a, b) if known(a).is_some_and(Zero::is_zero) => residue_operand(b, p),
            _ => None,
        };
        if let Some(t) = zero
            && let Some((lo, hi)) = ranges.interval(t, p)
        {
            let first = -euclidean(&-lo, p).unwrap().0;
            let last = euclidean(&hi, p).unwrap().0;
            if let Some(count @ 0..=4) = (&last - &first + BigInt::one()).to_usize() {
                h = or((0..count).map(|i| {
                    let k = (&first + i) * p;
                    if k.is_zero()
                        && let SymExpr::Sub(x, y) = &**t
                    {
                        eq(x.clone(), y.clone())
                    } else {
                        eq(t.clone(), int(k))
                    }
                }));
            }
        }
        if let BoolExpr::Eq(a, b) = &*h
            && let Some(pair) = radix(a, b, &mut ranges, p).or_else(|| radix(b, a, &mut ranges, p))
        {
            parts.extend(pair)
        } else {
            parts.push(h)
        }
    }
    let mut defs = BTreeMap::new();
    for (i, part) in parts.iter().enumerate() {
        if let Some((x, y)) = equation(part, p) {
            for (x, y) in [(&x, &y), (&y, &x)] {
                if let SymExpr::Var(n, ty) = &**x
                    && !defs.contains_key(n)
                {
                    defs.insert(n.clone(), (i, *ty, y.clone()));
                    break;
                }
            }
        }
    }
    let mut pending = HashMap::new();
    let mut next: HashMap<String, Vec<String>> = HashMap::new();
    let mut ready = VecDeque::new();
    for (n, (_, _, rhs)) in &defs {
        let deps = rewrite::term_vars(rhs);
        let mut count = 0;
        for d in deps {
            if defs.contains_key(&d) {
                next.entry(d).or_default().push(n.clone());
                count += 1;
            }
        }
        if count == 0 {
            ready.push_back(n.clone());
        } else {
            pending.insert(n.clone(), count);
        }
    }
    let mut sub = Rewrite::default();
    let mut removed = HashSet::new();
    let mut domains = Vec::new();
    let mut types = Ranges::default();
    while let Some(n) = ready.pop_front() {
        let (i, ty, rhs) = &defs[&n];
        let v = sub.expr(rhs);
        if let Some((l, h)) = type_interval(*ty, p)
            && !types.interval(&v, p).is_some_and(|(a, b)| l <= a && b <= h)
        {
            domains.push(in_range(v.clone(), l, h, None));
        }
        sub.replacements.insert(n.clone(), v);
        removed.insert(*i);
        for user in next.remove(&n).unwrap_or_default() {
            let k = pending.get_mut(&user).unwrap();
            *k -= 1;
            if *k == 0 {
                ready.push_back(user)
            }
        }
    }
    let formula = and(parts
        .iter()
        .enumerate()
        .filter(|(i, _)| !removed.contains(i))
        .map(|(_, h)| sub.pred(h))
        .chain(domains));
    Residual {
        formula,
        bindings: sub.replacements,
    }
}

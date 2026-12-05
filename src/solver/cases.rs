//! Exhaustive control-variable partitions derived from positive query constraints.
use crate::ir::{reduce::conjuncts, *};
use num_bigint::BigInt;
use num_traits::One;
use std::collections::HashSet;

fn one_hot(f: &Formula, p: &BigInt) -> Option<Vec<Formula>> {
    for part in conjuncts(f) {
        let (sum, exact) = match &*part {
            BoolExpr::Range { value, max, .. } if max <= &BigInt::one() => (value, None),
            BoolExpr::Eq(a, b) => {
                let bit = |t: &Term| {
                    known(t).is_some_and(|n| n <= &BigInt::one() && n >= &0.into())
                        || matches!(&**t, SymExpr::Var(_, SymType::Bool))
                };
                if bit(a) {
                    (b, known(a))
                } else if bit(b) {
                    (a, known(b))
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        let sum = residue_operand(sum, p).unwrap_or(sum);
        let mut vars = vec![];
        let mut names = HashSet::new();
        let mut work = vec![sum];
        while let Some(t) = work.pop() {
            match &**t {
                SymExpr::Add(xs) if xs.len() <= 8 => work.extend(xs),
                SymExpr::Var(n, SymType::Bool)
                    if n.ends_with("_pub") && names.insert(n) && vars.len() < 8 =>
                {
                    vars.push(t)
                }
                _ => {
                    vars.clear();
                    break;
                }
            }
        }
        if vars.len() >= 2 && BigInt::from(vars.len()) < *p {
            let n = vars.len();
            let choices = match exact {
                Some(k) if k.is_one() => 0..n,
                Some(_) => n..n + 1,
                None => 0..n + 1,
            };
            return Some(
                choices
                    .map(|i| {
                        and(vars
                            .iter()
                            .enumerate()
                            .map(|(j, t)| eq((*t).clone(), int(u8::from(i == j)))))
                    })
                    .collect(),
            );
        }
    }
    None
}
pub(super) fn controls(f: &Formula, p: &BigInt) -> Vec<Formula> {
    if let Some(c) = one_hot(f, p) {
        return c;
    }
    let (vars, divisor) = rewrite::controls(f);
    if let Some((_, v)) = vars
        .iter()
        .filter(|(n, t)| n.ends_with("_pub") && matches!(&***t, SymExpr::Var(_, SymType::Bool)))
        .min_by_key(|(n, _)| {
            (
                !n.ends_with("_is__real_pub") && !n.ends_with("_enabler_pub"),
                *n,
            )
        })
    {
        return [0, 1].map(|i| eq(v.clone(), int(i))).to_vec();
    }
    if let Some(d) = divisor {
        let zero = eq(d, int(0));
        return vec![zero.clone(), not(zero)];
    }
    vec![boolean(true)]
}

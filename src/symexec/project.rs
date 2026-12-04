//! Symbolic witness construction for existential hidden cells in over-constraint queries.
use crate::{field::FieldSpec, ir::*};
use num_traits::{One, Zero};

pub(super) fn binding(r: &Formula, name: &str, field: &FieldSpec, depth: u8) -> Option<Term> {
    let p = field.modulus();
    let parts = reduce::conjuncts(r);
    let is_cell = |v: &Term| matches!(&**v,SymExpr::Var(n,_) if n==name);
    for h in &parts {
        if let Some((x, y)) = reduce::equation(h, &p) {
            for (v, t) in [(&x, &y), (&y, &x)] {
                if is_cell(v) && !rewrite::term_vars(t).contains(name) {
                    return Some(t.clone());
                }
            }
        }
        // On the nonzero branch a*h = 1 has at most one field solution.
        if let BoolExpr::Eq(l, r) = &**h {
            for (a, b) in [(l, r), (r, l)] {
                if known(b).is_some_and(One::is_one)
                    && let Some(t) = residue_operand(a, &p)
                    && let SymExpr::Mul(fs) = &**t
                    && let [a, b] = fs.as_slice()
                {
                    for (x, y) in [(a, b), (b, a)] {
                        if is_cell(x)
                            && matches!(&**x, SymExpr::Var(_, SymType::Field))
                            && !rewrite::term_vars(y).contains(name)
                            && p.bits() <= 32
                            && field.is_proven_prime()
                        {
                            let mut n = &p - 2u8;
                            let mut base = y.clone();
                            let mut result = int(1);
                            while !n.is_zero() {
                                if n.bit(0) {
                                    result = modulo(mul([result, base.clone()]), int(p.clone()))
                                }
                                n >>= 1;
                                if !n.is_zero() {
                                    base = modulo(mul([base.clone(), base]), int(p.clone()))
                                }
                            }
                            return Some(result);
                        }
                    }
                }
            }
        }
    }
    if !rewrite::free_vars(r).contains(name) {
        return Some(int(0));
    }
    if depth == 0 {
        return None;
    }
    let guard = parts.iter().find_map(|h| match &**h {
        BoolExpr::Implies(g, body)
            if rewrite::free_vars(body).contains(name) && !rewrite::free_vars(g).contains(name) =>
        {
            Some(g)
        }
        BoolExpr::Or(xs)
            if xs.len() == 2
                && !rewrite::free_vars(&xs[0]).contains(name)
                && rewrite::free_vars(&xs[1]).contains(name) =>
        {
            Some(&xs[0])
        }
        _ => None,
    })?;
    let side = |v| {
        let mut s = rewrite::Rewrite::default();
        s.assume(guard, v);
        binding(&s.pred(r), name, field, depth - 1)
    };
    Some(ite(guard.clone(), side(true)?, side(false)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn large_direct_projection_is_still_exportable() {
        let cells: Vec<_> = (0..132)
            .map(|i| var(format!("h{i}"), SymType::Field))
            .collect();
        let gate = and(cells
            .iter()
            .enumerate()
            .map(|(i, v)| eq(v.clone(), int(i % 7))));
        let query = super::super::refine::over_query(
            &FieldSpec::Custom(7.into()),
            boolean(true),
            boolean(true),
            gate,
            vec![],
            vec![],
            cells,
        );
        assert!(query.projection.is_none());
        assert_eq!(truth(&query.formula), Some(false));
    }

    #[test]
    fn guarded_binding_is_an_exact_completion() {
        let p = FieldSpec::Custom(7.into());
        let x = var("x", SymType::Field);
        let h = var("h", SymType::Field);
        let zero = eq(x.clone(), int(0));
        let relation = and([
            or([
                zero.clone(),
                eq(modulo(mul([x.clone(), h.clone()]), int(7)), int(1)),
            ]),
            implies(zero, eq(h.clone(), int(3))),
            ne(h.clone(), int(2)),
        ]);
        let bound = binding(&relation, "h", &p, 2).unwrap();
        let mut s = rewrite::Rewrite::default();
        s.replacements.insert("h".into(), bound);
        let projected = s.pred(&relation);
        for a in 0..7 {
            let mut s = rewrite::Rewrite::default();
            s.replacements.insert("x".into(), int(a));
            let q = truth(&s.pred(&projected));
            let exists = (0..7).any(|b| {
                let mut s = rewrite::Rewrite::default();
                s.replacements
                    .extend([("x".into(), int(a)), ("h".into(), int(b))]);
                truth(&s.pred(&relation)) == Some(true)
            });
            assert_eq!(q, Some(exists));
        }
    }
}

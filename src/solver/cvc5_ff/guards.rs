//! Simplifications local to the live arm of a retained SSA definition.
use super::*;
use std::collections::HashSet;

// The generator accumulates `live && (live => divisor != 0)`. Only a
// syntactically established antecedent licenses the corresponding rewrite.
fn nonzero_when(g: &Formula) -> Vec<Term> {
    let parts = reduce::conjuncts(g);
    let seen = parts.iter().map(Rc::as_ptr).collect();
    fn established(
        f: &Formula,
        facts: &HashSet<*const BoolExpr>,
        cache: &mut HashMap<*const BoolExpr, bool>,
    ) -> bool {
        let key = Rc::as_ptr(f);
        if facts.contains(&key) {
            return true;
        }
        if let Some(value) = cache.get(&key) {
            return *value;
        }
        let holds =
            matches!(&**f,BoolExpr::And(xs) if xs.iter().all(|x| established(x,facts,cache)));
        cache.insert(key, holds);
        holds
    }
    let mut cache = HashMap::new();
    let mut result = Vec::new();
    for mut f in &parts {
        if let BoolExpr::Implies(a, b) = &**f
            && established(a, &seen, &mut cache)
        {
            f = b;
        }
        let (a, b) = match &**f {
            BoolExpr::Ne(a, b) => (a, b),
            BoolExpr::Not(z) => match &**z {
                BoolExpr::Eq(a, b) => (a, b),
                _ => continue,
            },
            _ => continue,
        };
        for (t, z) in [(a, b), (b, a)] {
            if known(z).is_some_and(Zero::is_zero) {
                result.push(t.clone());
            }
        }
    }
    result
}

pub(super) fn definition(f: Formula) -> Formula {
    let BoolExpr::Eq(a, b) = &*f else {
        return f;
    };
    let Some((v, g, yes, no)) =
        [(a, b), (b, a)]
            .into_iter()
            .find_map(|(v, rhs)| match (&**v, &**rhs) {
                (SymExpr::Var(..), SymExpr::Ite(g, yes, no)) => Some((v, g, yes, no)),
                _ => None,
            })
    else {
        return f;
    };
    fn protect(
        t: &Term,
        g: &Formula,
        nz: &mut Option<Vec<Term>>,
        cache: &mut HashMap<*const SymExpr, Term>,
    ) -> Term {
        let key = Rc::as_ptr(t);
        if let Some(value) = cache.get(&key) {
            return value.clone();
        }
        let mut changed = false;
        let mut child = |x: &Term| {
            let y = protect(x, g, nz, cache);
            changed |= !Rc::ptr_eq(x, &y);
            y
        };
        use SymExpr::*;
        let updated = match &**t {
            Div(a, d) | Mod(a, d) => {
                let a = child(a);
                let mut divisor = child(d);
                if known(d).is_none()
                    && nz.get_or_insert_with(|| nonzero_when(g)).iter().any(|x| {
                        Rc::ptr_eq(x, d)
                            || matches!((&**x,&**d),(Var(n,t),Var(m,u)) if n==m && t==u)
                    })
                {
                    divisor = ite(ne(divisor.clone(), int(0)), divisor, int(1));
                    changed = true;
                }
                if matches!(&**t, Div(..)) {
                    Div(a, divisor)
                } else {
                    Mod(a, divisor)
                }
            }
            Neg(a) => Neg(child(a)),
            Pow2(a) => Pow2(child(a)),
            Add(xs) => Add(xs.iter().map(child).collect()),
            Mul(xs) => Mul(xs.iter().map(child).collect()),
            Sub(a, b) => Sub(child(a), child(b)),
            Bitwise(op, a, b) => Bitwise(*op, child(a), child(b)),
            // Do not propagate facts across nested gates.
            Ite(..) | Const(_) | Var(..) => return t.clone(),
        };
        let value = if changed { Rc::new(updated) } else { t.clone() };
        cache.insert(key, value.clone());
        value
    }
    let protected = protect(yes, g, &mut None, &mut HashMap::new());
    if Rc::ptr_eq(yes, &protected) {
        f
    } else {
        eq(v.clone(), ite(g.clone(), protected, no.clone()))
    }
}

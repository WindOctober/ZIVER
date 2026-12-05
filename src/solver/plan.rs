//! Bounded case-split and theory-routing portfolio with fallback to the unsplit query.
use super::*;
use crate::ir::reduce::{self, conjuncts};
use std::{rc::Rc, time::Instant};

pub(super) fn cases(f: &Formula) -> Vec<Formula> {
    let mut parts = conjuncts(f);
    for i in (0..parts.len()).rev() {
        let choices = match &*parts[i] {
            BoolExpr::Or(xs) if xs.len() == 2 => xs.clone(),
            BoolExpr::Not(g) if matches!(&**g, BoolExpr::And(_)) => {
                let gates = conjuncts(g);
                if gates.len() < 2 {
                    continue;
                }
                gates
                    .chunks(gates.len().div_ceil(2))
                    .map(|chunk| not(and(chunk.iter().cloned())))
                    .collect()
            }
            _ => continue,
        };
        parts.swap_remove(i);
        let base = and(parts);
        return choices
            .into_iter()
            .map(|g| and([base.clone(), g]))
            .collect();
    }
    vec![f.clone()]
}

pub(super) fn solve(
    f: &Formula,
    field: &FieldSpec,
    settings: Settings,
    obs: &[(String, Term)],
) -> SmtVerdict {
    let p = field.modulus();
    let start = Instant::now();
    let ms = || start.elapsed().as_millis() as u64;
    let reduced = reduce::reduce(f, &p);
    if truth(&reduced.formula) == Some(false)
        || rewrite::contradicts_definitions(&reduced.formula, Some(&p))
    {
        return SmtVerdict::Unsat;
    }
    let controls = super::cases::controls(&reduced.formula, &p);
    let alternatives = if controls.len() <= 2 {
        cases(&reduced.formula)
    } else {
        vec![reduced.formula.clone()]
    };
    let branches: Vec<_> = controls
        .iter()
        .flat_map(|guard| {
            alternatives
                .iter()
                .map(move |a| and([guard.clone(), a.clone()]))
        })
        .collect();
    let deadline = settings.timeout_ms / 2;
    let mut all = true;
    for (i, branch) in branches.iter().enumerate() {
        if ms() >= deadline {
            all = false;
            break;
        }
        let specialized = reduce::reduce(branch, &p);
        let second = (truth(&specialized.formula).is_none()
            && (!specialized.bindings.is_empty() || !Rc::ptr_eq(&specialized.formula, branch)))
        .then(|| reduce::reduce(&specialized.formula, &p));
        let leaf = &second.as_ref().unwrap_or(&specialized).formula;
        let answer = match truth(leaf) {
            Some(false) => continue,
            Some(true) => SmtVerdict::Sat(BTreeMap::new()),
            None if rewrite::contradicts_definitions(leaf, Some(&p)) => continue,
            None => {
                let limit = deadline.saturating_sub(ms()) / (branches.len() - i) as u64;
                if limit == 0 {
                    all = false;
                    break;
                }
                let now = ms();
                word::solve(leaf, &p, (limit.saturating_mul(2) / 3).min(5000)).unwrap_or_else(
                    || {
                        direct(
                            leaf,
                            field,
                            Settings {
                                timeout_ms: limit.saturating_sub(ms() - now),
                                ..settings
                            },
                            &[],
                            None,
                            true,
                        )
                    },
                )
            }
        };
        match answer {
            SmtVerdict::Unsat => (),
            SmtVerdict::Sat(mut m) => {
                if second
                    .as_ref()
                    .is_none_or(|r| model::complete(&mut m, &r.bindings, &[]))
                    && model::complete(&mut m, &specialized.bindings, &[])
                    && model::complete(&mut m, &reduced.bindings, obs)
                {
                    return SmtVerdict::Sat(m);
                }
                all = false;
            }
            _ => all = false,
        }
    }
    if all {
        return SmtVerdict::Unsat;
    }
    direct(
        f,
        field,
        Settings {
            timeout_ms: settings.timeout_ms.saturating_sub(ms()),
            ..settings
        },
        obs,
        None,
        false,
    )
}

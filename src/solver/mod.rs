//! Selects a solver backend and handles SMT query dumps.

mod cases;
pub mod cvc5_ff;
mod model;
mod plan;
mod word;
pub mod z3_nia;

use crate::{dsl::ast::Solver, field::FieldSpec, ir::*};
use std::{
    collections::BTreeMap,
    path::Path,
    time::{Duration, Instant},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtVerdict {
    Sat(BTreeMap<String, String>),
    Unsat,
    Unknown(String),
}
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    pub backend: Solver,
    pub timeout_ms: u64,
    pub mod_opt: bool,
}
pub type Observations = Vec<(String, Term)>;

pub fn solve(
    formula: &Formula,
    field: &FieldSpec,
    settings: Settings,
    observations: &[(String, Term)],
    dump: Option<&Path>,
) -> SmtVerdict {
    if dump.is_none()
        && settings.mod_opt
        && settings.timeout_ms > 0
        && settings.backend != Solver::Cvc5Ff
    {
        return plan::solve(formula, field, settings, observations);
    }
    direct(formula, field, settings, observations, dump, false)
}
fn direct(
    formula: &Formula,
    field: &FieldSpec,
    settings: Settings,
    observations: &[(String, Term)],
    dump: Option<&Path>,
    skip_contradiction: bool,
) -> SmtVerdict {
    let start = Instant::now();
    let modulus = field.modulus();
    let try_ff = match settings.backend {
        Solver::Z3Nia => false,
        Solver::Auto => dump.is_some() || !cvc5_ff::known_unsupported(),
        Solver::Cvc5Ff => true,
    };
    if try_ff {
        match cvc5_ff::encode(formula, &modulus, &[]) {
            Ok(script) => {
                let path = if settings.backend == Solver::Auto {
                    dump.map(|p| p.with_extension("cvc5.smt2"))
                } else {
                    dump.map(Path::to_path_buf)
                };
                let run = if settings.backend == Solver::Auto {
                    cvc5_ff::run_auto
                } else {
                    cvc5_ff::run
                };
                let ff_budget = if settings.backend == Solver::Auto && settings.timeout_ms > 0 {
                    (settings.timeout_ms / 4).max(1)
                } else {
                    settings.timeout_ms
                };
                match run(&script, ff_budget, path.as_deref()) {
                    SmtVerdict::Unknown(_) if settings.backend == Solver::Auto => {}
                    SmtVerdict::Sat(mut m) => {
                        if model::complete(&mut m, &Default::default(), observations) {
                            return SmtVerdict::Sat(m);
                        }
                        // Ask the exact backend to complete non-ground diagnostic terms.
                        let vars = rewrite::variables(formula);
                        let pins = m.iter().filter_map(|(k, v)| {
                            Some(eq(
                                vars.get(k)?.clone(),
                                int(v.parse::<num_bigint::BigInt>().ok()?),
                            ))
                        });
                        let diagnostic = z3_nia::solve(
                            &and(std::iter::once(formula.clone()).chain(pins)),
                            &modulus,
                            settings.mod_opt,
                            settings
                                .timeout_ms
                                .saturating_sub(start.elapsed().as_millis() as u64),
                            observations,
                            None,
                        );
                        return match diagnostic {
                            SmtVerdict::Sat(_) => diagnostic,
                            _ => SmtVerdict::Sat(m),
                        };
                    }
                    answer => return answer,
                }
            }
            Err(reason) if settings.backend == Solver::Cvc5Ff => {
                return SmtVerdict::Unknown(reason);
            }
            Err(_) => {}
        }
    }
    let budget = Duration::from_millis(settings.timeout_ms).saturating_sub(start.elapsed());
    let remaining = if budget.is_zero() {
        0
    } else {
        u64::try_from(budget.as_millis()).unwrap_or(u64::MAX).max(1)
    };
    if dump.is_none() && remaining == 0 {
        return SmtVerdict::Unknown("timeout".into());
    }
    z3_nia::solve_with_options(
        formula,
        &modulus,
        settings.mod_opt,
        remaining,
        observations,
        dump,
        skip_contradiction,
    )
}

pub(crate) fn dump_to(path: Option<&Path>, text: &str) -> std::io::Result<()> {
    if let Some(path) = path {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(path, text)?;
    }
    Ok(())
}

#[cfg(test)]
mod equivalence;

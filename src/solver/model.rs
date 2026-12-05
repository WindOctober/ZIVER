use super::*;
use num_bigint::BigInt;
use std::collections::{BTreeMap, HashMap};

/// Evaluates pure observations after SAT, defaulting unused variables to zero
/// and deferring SMT-totalized operations to the backend.
pub(super) fn complete(
    model: &mut BTreeMap<String, String>,
    bindings: &HashMap<String, Term>,
    observations: &[(String, Term)],
) -> bool {
    if bindings.is_empty() && observations.is_empty() {
        return true;
    }
    let mut values = rewrite::Rewrite::default();
    values.default_zero = true;
    for (name, text) in model.iter() {
        let Ok(n) = text.parse::<BigInt>() else {
            return false;
        };
        values.replacements.insert(name.clone(), int(n));
    }
    if !bindings.is_empty() {
        let mut restored = rewrite::Rewrite::default();
        restored.default_zero = true;
        for (name, term) in bindings {
            let value = values.expr(term);
            let Some(n) = known(&value) else { return false };
            model.insert(name.clone(), n.to_string());
            restored.replacements.insert(name.clone(), value);
        }
        restored.replacements.extend(values.replacements);
        values = restored;
    }
    let mut all = true;
    for (name, term) in observations {
        if let Some(n) = known(&values.expr(term)) {
            model.insert(name.clone(), n.to_string());
        } else {
            // Keep evaluating: later observations may be required projection cells.
            all = false;
        }
    }
    all
}

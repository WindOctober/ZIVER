//! Encodes symbolic integers and formulas for the Z3 backend.

use super::{SmtVerdict, dump_to};
use crate::{ir::*, symexec::range::Ranges};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive};
use std::{
    collections::HashMap,
    path::Path,
    rc::Rc,
    time::{Duration, Instant},
};
use z3::{
    Params, RecFuncDecl, SatResult, Solver, Sort,
    ast::{Bool, Int},
};

struct Encoder<'a> {
    field_modulus: &'a BigInt,
    ranges: Ranges,
    vars: HashMap<String, (Int, SymType)>,
    ints: HashMap<*const SymExpr, Int>,
    bools: HashMap<*const BoolExpr, Bool>,
    bitwise: HashMap<BitOp, RecFuncDecl>,
    pow2: Option<RecFuncDecl>,
}
impl Encoder<'_> {
    fn encode_mod_zero(&mut self, term: &Term, modulus: &BigInt) -> Bool {
        let encoded = self.encode_term(term);
        // Use ambient field bounds for SymType::Field, and enumerate multiples of `modulus`.
        if modulus.is_positive()
            && let Some((lo, hi)) = self.ranges.interval(term, self.field_modulus)
        {
            let first = -euclidean(&-lo, modulus).unwrap().0;
            let last = euclidean(&hi, modulus).unwrap().0;
            if let Some(count @ 0..=4) = (&last - &first + BigInt::one()).to_usize() {
                return combine_bool(
                    (0..count)
                        .map(|i| encoded.eq(Int::from_big_int(&((&first + i) * modulus))))
                        .collect::<Vec<_>>(),
                    false,
                );
            }
        }
        // Expose zero separately so even a guarded range check can rule out
        // wraparound, without assuming that check holds in the definition.
        let p = Int::from_big_int(modulus);
        Bool::or(&[
            encoded.eq(0),
            Bool::and(&[
                Bool::or(&[encoded.le(p.unary_minus()), encoded.ge(&p)]),
                encoded.modulo(p).eq(0),
            ]),
        ])
    }

    fn encode_term(&mut self, term: &Term) -> Int {
        let key = Rc::as_ptr(term);
        if let Some(encoded) = self.ints.get(&key) {
            return encoded.clone();
        }
        use SymExpr::*;
        let encoded = match &**term {
            Const(value) => Int::from_big_int(value),
            Var(name, ty) => self
                .vars
                .entry(name.clone())
                .or_insert_with(|| (Int::new_const(variable_symbol(name)), *ty))
                .0
                .clone(),
            Neg(term) => self.encode_term(term).unary_minus(),
            Add(operands) | Mul(operands) => {
                let multiply = matches!(&**term, Mul(_));
                let operands: Vec<_> = operands.iter().map(|term| self.encode_term(term)).collect();
                match operands.as_slice() {
                    [] => Int::from_i64(i64::from(multiply)),
                    [only] => only.clone(),
                    _ if multiply => Int::mul(&operands),
                    _ => Int::add(&operands),
                }
            }
            Sub(lhs, rhs) => Int::sub(&[self.encode_term(lhs), self.encode_term(rhs)]),
            Div(lhs, rhs) => self.encode_term(lhs).div(self.encode_term(rhs)),
            Mod(lhs, rhs) => self.encode_term(lhs).modulo(self.encode_term(rhs)),
            Ite(condition, lhs, rhs) => self
                .encode_formula(condition)
                .ite(&self.encode_term(lhs), &self.encode_term(rhs)),
            Bitwise(op, lhs, rhs) => {
                let lhs = self.encode_term(lhs);
                let rhs = self.encode_term(rhs);
                self.bitwise
                    .entry(*op)
                    .or_insert_with(|| bit_function(*op))
                    .apply(&[&lhs, &rhs])
                    .as_int()
                    .unwrap()
            }
            Pow2(term) => {
                let term = self.encode_term(term);
                self.pow2
                    .get_or_insert_with(pow2_function)
                    .apply(&[&term])
                    .as_int()
                    .unwrap()
            }
        };
        self.ints.insert(key, encoded.clone());
        encoded
    }
    fn encode_formula(&mut self, formula: &Formula) -> Bool {
        let key = Rc::as_ptr(formula);
        if let Some(encoded) = self.bools.get(&key) {
            return encoded.clone();
        }
        use BoolExpr::*;
        let encoded = match &**formula {
            Bool(value) => z3::ast::Bool::from_bool(*value),
            Not(part) => self.encode_formula(part).not(),
            And(parts) | Or(parts) => combine_bool(
                parts
                    .iter()
                    .map(|part| self.encode_formula(part))
                    .collect::<Vec<_>>(),
                matches!(&**formula, And(_)),
            ),
            Implies(lhs, rhs) => self.encode_formula(lhs).implies(self.encode_formula(rhs)),
            Eq(lhs, rhs) => self.encode_term(lhs).eq(self.encode_term(rhs)),
            Ne(lhs, rhs) => self.encode_term(lhs).eq(self.encode_term(rhs)).not(),
            Lt(lhs, rhs) => self.encode_term(lhs).lt(self.encode_term(rhs)),
            Le(lhs, rhs) => self.encode_term(lhs).le(self.encode_term(rhs)),
            Gt(lhs, rhs) => self.encode_term(lhs).gt(self.encode_term(rhs)),
            Ge(lhs, rhs) => self.encode_term(lhs).ge(self.encode_term(rhs)),
            ModZero(term, modulus) => self.encode_mod_zero(term, modulus),
            Range {
                value, min, max, ..
            } => {
                let term = self.encode_term(value);
                z3::ast::Bool::and(&[
                    term.ge(Int::from_big_int(min)),
                    term.le(Int::from_big_int(max)),
                ])
            }
        };
        self.bools.insert(key, encoded.clone());
        encoded
    }
}

fn combine_bool(parts: Vec<Bool>, conjunction: bool) -> Bool {
    // Do not let Z3 serialize a nullary application as a bare `or`/`and`,
    // or use unary applications of SMT-LIB's binary connectives.
    match parts.as_slice() {
        [] => Bool::from_bool(conjunction),
        [only] => only.clone(),
        _ if conjunction => Bool::and(&parts),
        _ => Bool::or(&parts),
    }
}

fn variable_symbol(name: &str) -> String {
    // Escape the prefix itself, so e.g. "@x" and "zvr_@x" stay distinct.
    if name.starts_with(['@', '.']) || name.starts_with("zvr_") {
        format!("zvr_{name}")
    } else {
        name.to_owned()
    }
}

fn unique_symbol(base: &str) -> String {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    // The zvr_rec_ namespace cannot be produced by variable_symbol.
    format!("zvr_rec_{base}_{}", COUNT.fetch_add(1, Ordering::Relaxed))
}
fn bit_function(op: BitOp) -> RecFuncDecl {
    let int_sort = Sort::int();
    let function = RecFuncDecl::new(unique_symbol("bitwise"), &[&int_sort, &int_sort], &int_sort);
    let lhs = Int::fresh_const("lhs");
    let rhs = Int::fresh_const("rhs");
    let at_base_case = Bool::and(&[lhs.ge(-1), lhs.le(0), rhs.ge(-1), rhs.le(0)]);
    let tail = function
        .apply(&[&lhs.div(2), &rhs.div(2)])
        .as_int()
        .unwrap();
    let choose = |left_bit: Bool, right_bit: Bool| match op {
        BitOp::And => Bool::and(&[left_bit, right_bit]),
        BitOp::Or => Bool::or(&[left_bit, right_bit]),
        BitOp::Xor => left_bit.xor(right_bit),
    };
    let low_bit =
        choose(lhs.modulo(2).eq(1), rhs.modulo(2).eq(1)).ite(&Int::from_i64(1), &Int::from_i64(0));
    let terminal = choose(lhs.eq(-1), rhs.eq(-1)).ite(&Int::from_i64(-1), &Int::from_i64(0));
    function.add_def(
        &[&lhs, &rhs],
        &at_base_case.ite(&terminal, &(tail * 2 + low_bit)),
    );
    function
}
fn pow2_function() -> RecFuncDecl {
    let int_sort = Sort::int();
    let function = RecFuncDecl::new(unique_symbol("pow2"), &[&int_sort], &int_sort);
    let exponent = Int::fresh_const("exponent");
    let half = function.apply(&[&exponent.div(2)]).as_int().unwrap();
    let square = &half * &half;
    let value = exponent.modulo(2).eq(0).ite(&square, &(&square * 2));
    function.add_def(&[&exponent], &exponent.le(0).ite(&Int::from_i64(1), &value));
    function
}

pub fn solve(
    formula: &Formula,
    modulus: &BigInt,
    mod_opt: bool,
    timeout_ms: u64,
    observations: &[(String, Term)],
    dump: Option<&Path>,
) -> SmtVerdict {
    solve_with_options(
        formula,
        modulus,
        mod_opt,
        timeout_ms,
        observations,
        dump,
        false,
    )
}

pub(super) fn solve_with_options(
    formula: &Formula,
    modulus: &BigInt,
    mod_opt: bool,
    timeout_ms: u64,
    observations: &[(String, Term)],
    dump: Option<&Path>,
    skip_contradiction: bool,
) -> SmtVerdict {
    if dump.is_none() && timeout_ms == 0 {
        return SmtVerdict::Unknown("timeout (0 ms budget)".into());
    }
    let start = Instant::now();
    let budget = Duration::from_millis(timeout_ms);
    let contradicted = || {
        !skip_contradiction && rewrite::contradicts_definitions(formula, mod_opt.then_some(modulus))
    };
    if dump.is_none() && contradicted() && start.elapsed() < budget {
        return SmtVerdict::Unsat;
    }
    let mut ranges = Ranges::default();
    for fact in reduce::conjuncts(formula) {
        ranges.refine(&fact, modulus);
    }
    if dump.is_none() && ranges.has_empty_interval() {
        return SmtVerdict::Unsat;
    }
    let solver = if dump.is_none() && mod_opt && observations.is_empty() {
        z3::Tactic::new("simplify")
            .and_then(&z3::Tactic::new("propagate-values"))
            .and_then(&z3::Tactic::new("solve-eqs"))
            .and_then(&z3::Tactic::new("smt"))
            .solver()
    } else {
        Solver::new()
    };
    let mut encoder = Encoder {
        field_modulus: modulus,
        ranges,
        vars: HashMap::new(),
        ints: HashMap::new(),
        bools: HashMap::new(),
        bitwise: HashMap::new(),
        pow2: None,
    };
    solver.assert(encoder.encode_formula(formula));
    let observed = observations
        .iter()
        .map(|(name, term)| (name, encoder.encode_term(term)))
        .collect::<Vec<_>>();
    let mut vars = encoder.vars.iter().collect::<Vec<_>>();
    vars.sort_by_key(|(name, _)| *name);
    for (_, (variable, ty)) in vars {
        use SymType::{Bool, Field, Uint};
        match ty {
            Field => {
                solver.assert(variable.ge(0));
                solver.assert(variable.lt(Int::from_big_int(modulus)));
            }
            Bool => {
                solver.assert(variable.ge(0));
                solver.assert(variable.le(1));
            }
            Uint(width) => {
                solver.assert(variable.ge(0));
                solver.assert(variable.lt(Int::from_big_int(&(BigInt::from(1) << width))));
            }
            SymType::Int => {}
        }
    }
    if dump.is_some() {
        let mut body = solver.to_smt2();
        // Z3 prints recursive applications using its private indexed spelling
        // even though the same script declares an ordinary recursive symbol.
        for helper in encoder.bitwise.values().chain(&encoder.pow2) {
            let name = helper.name();
            body = body.replace(&format!("(_ {name} 0)"), &name);
        }
        let logic = if !encoder.bitwise.is_empty()
            || encoder.pow2.is_some()
            || body.contains("(define-fun-rec")
            || body.contains("(define-funs-rec")
        {
            "ALL"
        } else {
            "QF_NIA"
        };
        let script = format!("(set-logic {logic})\n{}\n(exit)\n", body.trim_end());
        if let Err(error) = dump_to(dump, &script) {
            return SmtVerdict::Unknown(format!("SMT dump failed: {error}"));
        }
    }
    if timeout_ms == 0 {
        return SmtVerdict::Unknown("timeout (0 ms budget)".into());
    }
    // Keep dumps useful for diagnosis, including queries settled before Z3.
    if dump.is_some() && start.elapsed() < budget && contradicted() && start.elapsed() < budget {
        return SmtVerdict::Unsat;
    }
    let remaining = budget.saturating_sub(start.elapsed());
    if remaining.is_zero() {
        return SmtVerdict::Unknown("timeout".into());
    }
    let mut params = Params::new();
    params.set_u32(
        "timeout",
        u32::try_from(remaining.as_millis())
            .unwrap_or(u32::MAX)
            .max(1),
    );
    solver.set_params(&params);
    match solver.check() {
        SatResult::Unsat => SmtVerdict::Unsat,
        SatResult::Unknown => SmtVerdict::Unknown(
            solver
                .get_reason_unknown()
                .unwrap_or_else(|| "Z3 returned unknown".into()),
        ),
        SatResult::Sat => {
            let Some(model) = solver.get_model() else {
                return SmtVerdict::Unknown("Z3 did not return a model".into());
            };
            let values = encoder
                .vars
                .into_iter()
                .map(|(name, (term, _))| (name, term))
                .chain(
                    observed
                        .into_iter()
                        .map(|(name, term)| (name.clone(), term)),
                )
                .filter_map(|(name, term)| {
                    model
                        .eval(&term, true)
                        .map(|term| (name, integer_text(term.to_string())))
                })
                .collect();
            SmtVerdict::Sat(values)
        }
    }
}
pub(super) fn integer_text(term: String) -> String {
    if let Some(magnitude) = term
        .strip_prefix("(- ")
        .and_then(|text| text.strip_suffix(')'))
    {
        format!("-{magnitude}")
    } else {
        term
    }
}

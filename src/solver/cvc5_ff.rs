//! Encodes finite-field queries and runs them through cvc5.

use super::{SmtVerdict, dump_to};
use crate::{
    ir::*,
    symexec::range::{ClosedInterval, Ranges, type_interval},
};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::{
    collections::HashMap,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    rc::Rc,
    sync::atomic::{AtomicU8, Ordering},
    thread,
    time::{Duration, Instant},
};

pub struct Script {
    modulus: BigInt,
    pub(super) text: String,
    values: Vec<(String, Value)>,
}

// A scalar field element, or offset + sum(bits[i] * 2^i).
#[derive(Clone)]
enum Value {
    Scalar(String),
    Word(Word),
}

#[derive(Clone)]
struct Word {
    offset: BigInt,
    bits: Bits,
}

struct Variable {
    value: Value,
    symbol: String,
    ty: SymType,
    bits: Option<Bits>,
}

struct Encoder<'a> {
    modulus: &'a BigInt,
    zero: String,
    one: String,
    // Only type bounds and consequences of unconditional conjuncts are used.
    // In particular, a check in a negated gate must not narrow these bounds.
    ranges: Ranges,
    wide_divisions: HashMap<(*const SymExpr, *const SymExpr), (Word, Word)>,
    definitions: Vec<String>,
    declarations: Vec<String>,
    assertions: Vec<String>,
    vars: HashMap<String, Variable>,
    residues: HashMap<*const SymExpr, String>,
    bits: HashMap<(*const SymExpr, BigInt), Bits>,
    divisions: HashMap<(*const SymExpr, BigInt), (String, String)>,
    bools: HashMap<*const BoolExpr, String>,
}
type Encoded = Result<String, String>;
type Bits = Vec<String>; // least significant bit first
mod guards;
mod wide;

static SUPPORTS_FF: AtomicU8 = AtomicU8::new(0); // unknown, supported, unsupported

pub(super) fn known_unsupported() -> bool {
    SUPPORTS_FF.load(Ordering::Relaxed) == 2
}

fn field_literal(value: &BigInt, modulus: &BigInt) -> String {
    format!("#f{}m{modulus}", euclidean(value, modulus).unwrap().1)
}

fn nary(op: &str, args: &[String], identity: &str) -> String {
    match args {
        [] => identity.to_owned(),
        [arg] => arg.clone(),
        _ => format!("({op} {})", args.join(" ")),
    }
}

fn is_power_of_two(value: &BigInt) -> bool {
    value.is_positive() && (value & (value - 1u8)).is_zero()
}

impl Encoder<'_> {
    fn infer_definitions(&mut self, formula: &Formula, narrow_cells: bool) -> bool {
        use BoolExpr::*;
        let mut definitions = Vec::new();
        for fact in reduce::conjuncts(formula) {
            match &*fact {
                Eq(a, b) => {
                    for (var, rhs) in [(a, b), (b, a)] {
                        if matches!(&**var, SymExpr::Var(..)) {
                            definitions.push((var.clone(), rhs.clone()));
                        }
                    }
                }
                Range { min, max, .. } if min > max => return false,
                Range { .. } | Lt(..) | Le(..) | Gt(..) | Ge(..) => (),
                _ => continue,
            }
            self.ranges.refine(&fact, self.modulus);
        }
        if self.ranges.has_empty_interval() {
            return false;
        }
        // Cyclic equations can tighten by one per pass. Bounds are hints;
        // stopping after a full dependency-chain length is always sound.
        for _ in 0..=definitions.len() {
            let mut changed = false;
            for (var, rhs) in &definitions {
                let SymExpr::Var(name, ty) = &**var else {
                    unreachable!()
                };
                if let Ok(bounds) = self.interval(rhs) {
                    let old = self.interval(var).ok();
                    // Do not decompose a field cell just because a bounded
                    // RHS could narrow it. The equation itself is cheaper.
                    if !narrow_cells
                        && *ty != SymType::Int
                        && bounds.0 != bounds.1
                        && old
                            .as_ref()
                            .is_some_and(|(a, b)| a <= &bounds.1 && b >= &bounds.0)
                    {
                        continue;
                    }
                    if old
                        .as_ref()
                        .is_some_and(|(a, b)| a >= &bounds.0 && b <= &bounds.1)
                    {
                        continue;
                    }
                    self.ranges.bind_variable(name, *ty, bounds, self.modulus);
                    let new = self.interval(var).unwrap();
                    if new.0 > new.1 {
                        return false;
                    }
                    changed |= Some(new) != old;
                }
            }
            if !changed {
                break;
            }
        }
        true
    }

    fn interval(&mut self, term: &Term) -> Result<ClosedInterval, String> {
        self.ranges
            .interval(term, self.modulus)
            .ok_or_else(|| "no proven integer interval for finite-field encoding".into())
    }

    fn literal(&self, value: &BigInt) -> String {
        field_literal(value, self.modulus)
    }

    fn define(&mut self, ty: &str, body: String) -> String {
        let name = format!("e{}", self.definitions.len());
        self.definitions
            .push(format!("(define-fun {name} () {ty} {body})\n"));
        name
    }

    fn fresh_field(&mut self) -> String {
        let name = format!("v{}", self.declarations.len());
        self.declarations
            .push(format!("(declare-const {name} F)\n"));
        name
    }

    fn assert(&mut self, body: String) {
        if body != "true" {
            self.assertions.push(format!("(assert {body})\n"));
        }
    }

    fn constrain_bit(&mut self, bit: &str) {
        self.assert(format!(
            "(or (= {bit} {}) (= {bit} {}))",
            self.zero, self.one
        ));
    }

    fn fresh_bits(&mut self, width: u64) -> Bits {
        (0..width)
            .map(|_| {
                let bit = self.fresh_field();
                self.constrain_bit(&bit);
                bit
            })
            .collect()
    }

    fn bit_sum(&self, bits: &[String]) -> String {
        let terms = bits
            .iter()
            .enumerate()
            .filter(|(_, bit)| *bit != &self.zero)
            .map(|(i, bit)| {
                if i == 0 {
                    bit.clone()
                } else {
                    format!("(ff.mul {} {bit})", self.literal(&(BigInt::one() << i)))
                }
            })
            .collect::<Vec<_>>();
        nary("ff.add", &terms, &self.zero)
    }

    // The caller has proved that the value lies in [0, hi] ⊂ [0, p).
    // Without the cutoff, a second solution could encode value + p, making
    // hoisting unsound when a comparison is negated.
    fn decompose(&mut self, value: &str, hi: &BigInt) -> Bits {
        let bits = self.fresh_bits(hi.bits());
        self.assert(format!("(= {value} {})", self.bit_sum(&bits)));
        if (BigInt::one() << hi.bits()) > *self.modulus {
            self.assert(self.bits_lt_constant(&bits, self.modulus));
        }
        bits
    }

    fn variable(&mut self, term: &Term) -> Encoded {
        let SymExpr::Var(name, ty) = &**term else {
            unreachable!()
        };
        let ty = *ty;
        if let Some(var) = self.vars.get(name) {
            if var.ty != ty {
                return Err(format!(
                    "conflicting types for finite-field variable {name}"
                ));
            }
            return Ok(var.symbol.clone());
        }
        let (lo, hi) = self
            .interval(term)
            .map_err(|_| format!("unbounded integer variable {name} requires z3_nia"))?;
        let (value, symbol, bits) = if lo == hi || lo.is_negative() || hi >= *self.modulus {
            let value = self.bounded(lo, &hi);
            let symbol = self.word_residue(&value);
            (Value::Word(value), symbol, None)
        } else {
            let symbol = self.fresh_field();
            let full = type_interval(ty, self.modulus) == Some((lo.clone(), hi.clone()));
            let bits = match ty {
                SymType::Field if full => None,
                SymType::Bool => {
                    self.constrain_bit(&symbol);
                    Some(vec![symbol.clone()])
                }
                _ => {
                    let bits = self.decompose(&symbol, &hi);
                    self.assert(self.bits_lt_constant(&bits, &(hi + 1)));
                    if !lo.is_zero() {
                        self.assert(format!("(not {})", self.bits_lt_constant(&bits, &lo)));
                    }
                    Some(bits)
                }
            };
            (Value::Scalar(symbol.clone()), symbol, bits)
        };
        self.vars.insert(
            name.clone(),
            Variable {
                symbol: symbol.clone(),
                ty,
                bits,
                value,
            },
        );
        Ok(symbol)
    }

    // Polynomial nodes preserve congruence, not integer values. Only call this
    // with an explicit reduction or a proof (bounds/shift/difference) that the
    // consumer can recover the intended integer semantics from the residue.
    fn encode_residue(&mut self, term: &Term) -> Encoded {
        let key = Rc::as_ptr(term);
        if let Some(encoded) = self.residues.get(&key) {
            return Ok(encoded.clone());
        }
        use SymExpr::*;
        let encoded = match &**term {
            Const(value) => self.literal(value),
            Var(..) => self.variable(term)?,
            Add(operands) | Mul(operands) => {
                let operands = operands
                    .iter()
                    .map(|operand| self.encode_residue(operand))
                    .collect::<Result<Vec<_>, _>>()?;
                let (op, identity) = if matches!(&**term, Add(_)) {
                    ("ff.add", &self.zero)
                } else {
                    ("ff.mul", &self.one)
                };
                if operands.len() < 2 {
                    nary(op, &operands, identity)
                } else {
                    self.define("F", nary(op, &operands, identity))
                }
            }
            Sub(lhs, rhs) => {
                let lhs = self.encode_residue(lhs)?;
                let rhs = self.encode_residue(rhs)?;
                self.define("F", format!("(ff.add {lhs} (ff.neg {rhs}))"))
            }
            Neg(lhs) => {
                let lhs = self.encode_residue(lhs)?;
                self.define("F", format!("(ff.neg {lhs})"))
            }
            Mod(operand, divisor) if known(divisor) == Some(self.modulus) => {
                self.encode_residue(operand)?
            }
            Div(lhs, rhs) | Mod(lhs, rhs) => {
                let (lo, hi) = self.interval(lhs)?;
                let (dl, dh) = self.interval(rhs)?;
                if dl == dh && dl.is_positive() && !lo.is_negative() && hi < *self.modulus {
                    let (q, r) = self.divide(lhs, &dl)?;
                    if matches!(&**term, Div(..)) { q } else { r }
                } else {
                    let (q, r) = self.wide_divide(lhs, rhs)?;
                    self.word_residue(if matches!(&**term, Div(..)) { &q } else { &r })
                }
            }
            Bitwise(op, lhs, rhs) => {
                let bits = self.bitwise_bits(*op, lhs, rhs)?;
                self.define("F", self.bit_sum(&bits))
            }
            Pow2(exponent) => self.encode_pow2(exponent)?,
            Ite(condition, lhs, rhs) => {
                let condition = self.encode_formula(condition)?;
                let lhs = self.encode_residue(lhs)?;
                let rhs = self.encode_residue(rhs)?;
                self.define("F", format!("(ite {condition} {lhs} {rhs})"))
            }
        };
        self.residues.insert(key, encoded.clone());
        Ok(encoded)
    }

    fn bits(&mut self, term: &Term, shift: &BigInt) -> Result<Bits, String> {
        if let SymExpr::Var(name, _) = &**term
            && let Value::Word(word) = &self.vars[name].value
            && shift == &(-&word.offset)
        {
            return Ok(word.bits.clone());
        }
        let key = (Rc::as_ptr(term), shift.clone());
        if let Some(bits) = self.bits.get(&key) {
            return Ok(bits.clone());
        }
        let (lo, hi) = self.interval(term)?;
        let lo = lo + shift;
        let hi = hi + shift;
        debug_assert!(!lo.is_negative());
        let bits = if lo == hi {
            self.constant_bits(&lo, hi.bits() as usize)
        } else if hi >= *self.modulus {
            self.wide_bits(term, shift, hi.bits() as usize)?
        } else if shift.is_zero()
            && let SymExpr::Var(name, _) = &**term
            && let Some(bits) = &self.vars[name].bits
        {
            bits.clone()
        } else {
            let encoded = self.encode_residue(term)?;
            let value = if shift.is_zero() {
                encoded
            } else {
                format!("(ff.add {encoded} {})", self.literal(shift))
            };
            self.decompose(&value, &hi)
        };
        self.bits.insert(key, bits.clone());
        Ok(bits)
    }

    fn bits_lt_constant(&self, bits: &[String], limit: &BigInt) -> String {
        if !limit.is_positive() {
            return "false".into();
        }
        if limit.bits() > bits.len() as u64 {
            return "true".into();
        }
        if is_power_of_two(limit) {
            let high = &bits[limit.bits() as usize - 1..];
            let zeroes = high
                .iter()
                .map(|b| format!("(= {b} {})", self.zero))
                .collect::<Vec<_>>();
            return nary("and", &zeroes, "true");
        }
        bits.iter()
            .enumerate()
            .fold("false".into(), |tail, (i, bit)| {
                let zero = format!("(= {bit} {})", self.zero);
                match (limit.bit(i as u64), tail.as_str()) {
                    (true, "false") => zero,
                    (true, _) => format!("(or {zero} {tail})"),
                    (false, "false") => tail,
                    (false, _) => format!("(and {zero} {tail})"),
                }
            })
    }

    fn compare_bits(&self, lhs: &[String], rhs: &[String], inclusive: bool) -> String {
        (0..lhs.len().max(rhs.len())).fold(inclusive.to_string(), |tail, i| {
            let a = lhs.get(i).unwrap_or(&self.zero);
            let b = rhs.get(i).unwrap_or(&self.zero);
            if a == b {
                tail
            } else {
                format!("(ite (= {a} {b}) {tail} (= {a} {}))", self.zero)
            }
        })
    }

    fn encode_order(&mut self, lhs: &Term, rhs: &Term, inclusive: bool) -> Encoded {
        let (lo_l, hi_l) = self.interval(lhs)?;
        let (lo_r, hi_r) = self.interval(rhs)?;
        // Constants are thresholds, not residues. For example x < 2^31 is
        // trivially true for an M31 field cell even though 2^31 does not fit.
        if let Some(limit) = known(rhs).or_else(|| known(lhs)) {
            let reversed = known(rhs).is_none();
            let (term, lo, hi) = if reversed {
                (rhs, lo_r, hi_r)
            } else {
                (lhs, lo_l, hi_l)
            };
            let limit = limit + u8::from(inclusive != reversed);
            let shift = self.common_shift(&lo, &hi);
            if limit <= lo || limit > hi {
                return Ok(((limit > hi) != reversed).to_string());
            }
            let bits = self.bits(term, &shift)?;
            let lt = self.bits_lt_constant(&bits, &(limit + shift));
            return Ok(if reversed { format!("(not {lt})") } else { lt });
        }
        let shift = self.common_shift(&lo_l.min(lo_r), &hi_l.max(hi_r));
        let lhs = self.bits(lhs, &shift)?;
        let rhs = self.bits(rhs, &shift)?;
        Ok(self.compare_bits(&lhs, &rhs, inclusive))
    }

    fn common_shift(&self, lo: &BigInt, hi: &BigInt) -> BigInt {
        if !lo.is_negative() && hi < self.modulus && (hi.bits() <= 32 || (hi - lo).bits() > 32) {
            BigInt::zero()
        } else {
            -lo
        }
    }

    fn divide(&mut self, lhs: &Term, divisor: &BigInt) -> Result<(String, String), String> {
        let key = (Rc::as_ptr(lhs), divisor.clone());
        if let Some(pair) = self.divisions.get(&key) {
            return Ok(pair.clone());
        }
        let dividend = self.encode_residue(lhs)?;
        let (lo, hi) = self.interval(lhs)?;
        let pair = if lo == hi {
            let (q, r) = euclidean(&lo, divisor).unwrap();
            (self.literal(&q), self.literal(&r))
        } else if divisor > &hi {
            (self.zero.clone(), dividend)
        } else if divisor.is_one() {
            (dividend, self.zero.clone())
        } else if is_power_of_two(divisor) {
            let bits = self.bits(lhs, &BigInt::zero())?;
            let (low, high) = bits.split_at(divisor.bits() as usize - 1);
            (
                self.define("F", self.bit_sum(high)),
                self.define("F", self.bit_sum(low)),
            )
        } else {
            let max_q = &hi / divisor;
            let max_r = &hi.min(divisor - 1);
            let q_bits = self.fresh_bits(max_q.bits());
            let r_bits = self.fresh_bits(max_r.bits());
            let q = self.define("F", self.bit_sum(&q_bits));
            let r = self.define("F", self.bit_sum(&r_bits));
            self.assert(self.bits_lt_constant(&q_bits, &(&max_q + 1)));
            self.assert(self.bits_lt_constant(&r_bits, &(max_r + 1)));
            // A field equation alone would also admit d*q+r = lhs+p.
            // Enforce d*q+r < p at the last possible quotient, using bits
            // rather than another (potentially wrapping) field comparison.
            if divisor * &max_q + max_r >= *self.modulus {
                let (q_limit, r_limit) = euclidean(self.modulus, divisor).unwrap();
                let q_lt = self.bits_lt_constant(&q_bits, &q_limit);
                let r_lt = self.bits_lt_constant(&r_bits, &r_limit);
                let q_limit = self.literal(&q_limit);
                self.assert(format!("(or {q_lt} (and (= {q} {q_limit}) {r_lt}))"));
            }
            let d = self.literal(divisor);
            self.assert(format!("(= {dividend} (ff.add (ff.mul {d} {q}) {r}))"));
            (q, r)
        };
        self.divisions.insert(key, pair.clone());
        Ok(pair)
    }

    fn bitwise_bits(&mut self, op: BitOp, lhs: &Term, rhs: &Term) -> Result<Bits, String> {
        let (lo_l, hi_l) = self.interval(lhs)?;
        let (lo_r, hi_r) = self.interval(rhs)?;
        let width = hi_l.bits().max(hi_r.bits());
        if lo_l.is_negative() || lo_r.is_negative() {
            return Err("bitwise operands must be nonnegative".into());
        }
        let lhs = self.bits(lhs, &BigInt::zero())?;
        let rhs = self.bits(rhs, &BigInt::zero())?;
        let two = self.literal(&2.into());
        let bits = (0..width as usize)
            .map(|i| {
                let a = lhs.get(i).unwrap_or(&self.zero);
                let b = rhs.get(i).unwrap_or(&self.zero);
                let (a, b) = if b == &self.zero || b == &self.one {
                    (b, a)
                } else {
                    (a, b)
                };
                if a == &self.zero {
                    return if op == BitOp::And { a } else { b }.clone();
                }
                if a == &self.one {
                    return match op {
                        BitOp::And => b.clone(),
                        BitOp::Or => a.clone(),
                        BitOp::Xor if b == &self.zero => self.one.clone(),
                        BitOp::Xor if b == &self.one => self.zero.clone(),
                        BitOp::Xor => {
                            self.define("F", format!("(ff.add {} (ff.neg {b}))", self.one))
                        }
                    };
                }
                let ab = format!("(ff.mul {a} {b})");
                let body = match op {
                    BitOp::And => ab,
                    BitOp::Or => format!("(ff.add {a} {b} (ff.neg {ab}))"),
                    BitOp::Xor if two == self.zero => format!("(ff.add {a} {b})"),
                    BitOp::Xor => format!("(ff.add {a} {b} (ff.neg (ff.mul {two} {ab})))"),
                };
                self.define("F", body)
            })
            .collect();
        Ok(bits)
    }

    fn encode_pow2(&mut self, exponent: &Term) -> Encoded {
        let (lo, hi) = self.interval(exponent)?;
        let hi = hi
            .to_usize()
            .filter(|hi| *hi <= 4096)
            .ok_or("finite-field Pow2 needs a small nonnegative exponent interval")?;
        let lo = lo
            .to_usize()
            .ok_or("finite-field Pow2 needs a nonnegative exponent")?;
        let largest = BigInt::one() << hi;
        if BigInt::from(hi) >= *self.modulus {
            let bits = self.pow_bits(exponent, hi + 1)?;
            return Ok(self.define("F", self.bit_sum(&bits)));
        }
        let exponent = self.encode_residue(exponent)?;
        let chain = (lo..hi).rev().fold(self.literal(&largest), |tail, i| {
            format!(
                "(ite (= {exponent} {}) {} {tail})",
                self.literal(&i.into()),
                self.literal(&(BigInt::one() << i))
            )
        });
        Ok(self.define("F", chain))
    }

    fn encode_formula(&mut self, formula: &Formula) -> Encoded {
        let key = Rc::as_ptr(formula);
        if let Some(encoded) = self.bools.get(&key) {
            return Ok(encoded.clone());
        }
        use BoolExpr::*;
        let body = match &**formula {
            Bool(value) => return Ok(value.to_string()),
            Eq(lhs, rhs) | Ne(lhs, rhs) => {
                let (lo_l, hi_l) = self.interval(lhs)?;
                let (lo_r, hi_r) = self.interval(rhs)?;
                // Distinct integers at distance < p cannot alias. There is
                // no need to materialize a common shift for equality.
                let eq = matches!(&**formula, Eq(..));
                if hi_l < lo_r || hi_r < lo_l {
                    (!eq).to_string()
                } else if &hi_l - &lo_r < *self.modulus && &hi_r - &lo_l < *self.modulus {
                    let a = self.encode_residue(lhs)?;
                    let b = self.encode_residue(rhs)?;
                    format!("({} {a} {b})", if eq { "=" } else { "distinct" })
                } else {
                    let shift = self.common_shift(&lo_l.min(lo_r), &hi_l.max(hi_r));
                    let a = self.bits(lhs, &shift)?;
                    let b = self.bits(rhs, &shift)?;
                    let equal = self.equal_bits(&a, &b);
                    if eq { equal } else { format!("(not {equal})") }
                }
            }
            Lt(lhs, rhs) => self.encode_order(lhs, rhs, false)?,
            Le(lhs, rhs) => self.encode_order(lhs, rhs, true)?,
            Gt(lhs, rhs) => self.encode_order(rhs, lhs, false)?,
            Ge(lhs, rhs) => self.encode_order(rhs, lhs, true)?,
            Range {
                value, min, max, ..
            } => {
                let lower = self.encode_order(&int(min.clone()), value, true)?;
                let upper = self.encode_order(value, &int(max.clone()), true)?;
                format!("(and {lower} {upper})")
            }
            ModZero(term, modulus) if modulus == self.modulus => {
                let term = self.encode_residue(term)?;
                format!("(= {term} {})", self.zero)
            }
            ModZero(term, d) => {
                if !d.is_positive() {
                    return Err("expected positive modulus".into());
                }
                let remainder = modulo(term.clone(), int(d.clone()));
                if d < self.modulus {
                    // The interval cache owns this temporary while residue keys are live.
                    let (lo, hi) = self.interval(&remainder)?;
                    if lo == hi {
                        lo.is_zero().to_string()
                    } else {
                        let rem = self.encode_residue(&remainder)?;
                        format!("(= {rem} {})", self.zero)
                    }
                } else {
                    let bits = self.bits(&remainder, &BigInt::zero())?;
                    self.equal_bits(&bits, &[])
                }
            }
            Not(condition) => format!("(not {})", self.encode_formula(condition)?),
            Implies(lhs, rhs) => {
                let lhs = self.encode_formula(lhs)?;
                let rhs = self.encode_formula(rhs)?;
                format!("(=> {lhs} {rhs})")
            }
            And(parts) | Or(parts) => {
                let (op, identity) = if matches!(&**formula, And(_)) {
                    ("and", "true")
                } else {
                    ("or", "false")
                };
                let parts = parts
                    .iter()
                    .map(|part| self.encode_formula(part))
                    .collect::<Result<Vec<_>, _>>()?;
                nary(op, &parts, identity)
            }
        };
        let encoded = self.define("Bool", body);
        self.bools.insert(key, encoded.clone());
        Ok(encoded)
    }
}

fn validate_inputs(
    formula: &Formula,
    observations: &[(String, Term)],
) -> Result<std::collections::BTreeMap<String, Term>, String> {
    use std::collections::{BTreeMap, HashSet};

    struct Check {
        vars: BTreeMap<String, Term>,
        terms: HashSet<*const SymExpr>,
        preds: HashSet<*const BoolExpr>,
    }
    impl Check {
        fn expr(&mut self, term: &Term) -> Result<(), String> {
            if !self.terms.insert(Rc::as_ptr(term)) {
                return Ok(());
            }
            use SymExpr::*;
            match &**term {
                Const(_) => Ok(()),
                Var(name, ty) => {
                    if let Some(prev) = self.vars.get(name) {
                        if let Var(_, prev_ty) = &**prev
                            && prev_ty != ty
                        {
                            return Err(format!(
                                "conflicting types for finite-field variable {name}"
                            ));
                        }
                    } else {
                        self.vars.insert(name.clone(), term.clone());
                    }
                    Ok(())
                }
                Neg(x) | Pow2(x) => self.expr(x),
                Add(xs) | Mul(xs) => xs.iter().try_for_each(|x| self.expr(x)),
                Sub(a, b) | Div(a, b) | Mod(a, b) | Bitwise(_, a, b) => {
                    self.expr(a)?;
                    self.expr(b)
                }
                Ite(c, a, b) => {
                    self.pred(c)?;
                    self.expr(a)?;
                    self.expr(b)
                }
            }
        }
        fn pred(&mut self, formula: &Formula) -> Result<(), String> {
            if !self.preds.insert(Rc::as_ptr(formula)) {
                return Ok(());
            }
            use BoolExpr::*;
            match &**formula {
                Bool(_) => Ok(()),
                Not(x) => self.pred(x),
                And(xs) | Or(xs) => xs.iter().try_for_each(|x| self.pred(x)),
                Implies(a, b) => {
                    self.pred(a)?;
                    self.pred(b)
                }
                Eq(a, b) | Ne(a, b) | Lt(a, b) | Le(a, b) | Gt(a, b) | Ge(a, b) => {
                    self.expr(a)?;
                    self.expr(b)
                }
                Range { value, .. } => self.expr(value),
                ModZero(value, modulus) => {
                    if !modulus.is_positive() {
                        return Err("expected positive modulus".into());
                    }
                    self.expr(value)
                }
            }
        }
    }

    let mut check = Check {
        vars: BTreeMap::new(),
        terms: HashSet::new(),
        preds: HashSet::new(),
    };
    check.pred(formula)?;
    for (_, term) in observations {
        check.expr(term)?;
    }
    Ok(check.vars)
}

pub fn encode(
    formula: &Formula,
    modulus: &BigInt,
    observations: &[(String, Term)],
) -> Result<Script, String> {
    if *modulus < BigInt::from(2) {
        return Err("finite field modulus must be at least 2".into());
    }
    let vars = validate_inputs(formula, observations)?;
    if let Ok(script) = encode_with_ranges(formula, modulus, observations, &vars, false) {
        return Ok(script);
    }
    // SSA temporaries have a padding value on inactive rows. Forward a
    // guarded write into a read with the *same* guard, not into the global
    // domain of its variable. Keep each defining equation in the query.
    let mut rewrite = rewrite::Rewrite::default();
    let formula = and(reduce::conjuncts(formula).iter().map(|fact| {
        let normalized = guards::definition(rewrite.pred(fact));
        rewrite.record_guarded_definition(&normalized);
        normalized
    }));
    let observations = observations
        .iter()
        .map(|(n, t)| (n.clone(), rewrite.expr(t)))
        .collect::<Vec<_>>();
    encode_with_ranges(&formula, modulus, &observations, &vars, true)
}

fn encode_with_ranges(
    formula: &Formula,
    modulus: &BigInt,
    observations: &[(String, Term)],
    vars: &std::collections::BTreeMap<String, Term>,
    narrow_cells: bool,
) -> Result<Script, String> {
    let mut encoder = Encoder {
        modulus,
        zero: field_literal(&BigInt::zero(), modulus),
        one: field_literal(&BigInt::one(), modulus),
        ranges: Ranges::default(),
        wide_divisions: HashMap::new(),
        definitions: vec![],
        declarations: vec![],
        assertions: vec![],
        vars: HashMap::new(),
        residues: HashMap::new(),
        bits: HashMap::new(),
        divisions: HashMap::new(),
        bools: HashMap::new(),
    };
    let mut values = Vec::new();
    let assertion = if encoder.infer_definitions(formula, narrow_cells) {
        for var in vars.values() {
            encoder.variable(var)?;
        }
        let assertion = encoder.encode_formula(formula)?;
        values.extend(
            encoder
                .vars
                .iter()
                .map(|(name, var)| (name.clone(), var.value.clone())),
        );
        values.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, term) in observations {
            let (lo, hi) = encoder.interval(term)?;
            let value = if !lo.is_negative() && hi < *modulus {
                let residue = encoder.encode_residue(term)?;
                Value::Scalar(encoder.define("F", residue))
            } else {
                let bits = encoder.bits(term, &(-&lo))?;
                Value::Word(Word {
                    offset: lo,
                    bits: bits.into_iter().map(|b| encoder.define("F", b)).collect(),
                })
            };
            values.push((name.clone(), value));
        }
        assertion
    } else {
        "false".into()
    };
    let text = format!(
        "(set-logic QF_FF)\n(define-sort F () (_ FiniteField {modulus}))\n{}{}{}(assert {assertion})\n(check-sat)\n",
        encoder.declarations.concat(),
        encoder.definitions.concat(),
        encoder.assertions.concat(),
    );
    Ok(Script {
        modulus: modulus.clone(),
        text,
        values,
    })
}
pub fn run(script: &Script, timeout_ms: u64, dump: Option<&Path>) -> SmtVerdict {
    run_with_probe(script, timeout_ms, dump, false)
}

pub(super) fn run_auto(script: &Script, timeout_ms: u64, dump: Option<&Path>) -> SmtVerdict {
    run_with_probe(script, timeout_ms, dump, true)
}

fn run_with_probe(
    script: &Script,
    timeout_ms: u64,
    dump: Option<&Path>,
    probe: bool,
) -> SmtVerdict {
    let start = Instant::now();
    if dump.is_some()
        && let Err(error) = dump_to(dump, &format!("{}(exit)\n", script.text))
    {
        return SmtVerdict::Unknown(format!("SMT dump failed: {error}"));
    }
    if timeout_ms == 0 {
        return SmtVerdict::Unknown("timeout (0 ms budget)".into());
    }
    let remaining_ms = if probe {
        if SUPPORTS_FF.load(Ordering::Relaxed) == 0 {
            let probe = Script {
                modulus: BigInt::from(5),
                text: "(set-logic QF_FF)\n(declare-const x (_ FiniteField 5))\n\
                       (assert (= (ff.mul x x) #f1m5))\n(check-sat)\n"
                    .into(),
                values: Vec::new(),
            };
            let limit = timeout_ms.min(1_000);
            match execute(&probe, limit) {
                SmtVerdict::Sat(_) => SUPPORTS_FF.store(1, Ordering::Relaxed),
                SmtVerdict::Unknown(reason)
                    if start.elapsed() >= Duration::from_millis(limit)
                        || reason.to_ascii_lowercase().contains("timeout") =>
                {
                    return SmtVerdict::Unknown(reason);
                }
                _ => SUPPORTS_FF.store(2, Ordering::Relaxed),
            }
        }
        if known_unsupported() {
            return SmtVerdict::Unknown("cvc5 finite-field support unavailable".into());
        }
        timeout_ms.saturating_sub(start.elapsed().as_millis() as u64)
    } else {
        timeout_ms
    };
    if remaining_ms == 0 {
        return SmtVerdict::Unknown("timeout during cvc5 capability check".into());
    }
    execute(script, remaining_ms)
}

fn cvc5_bin() -> PathBuf {
    if let Some(path) = std::env::var_os("ZIVER_CVC5").filter(|v| !v.is_empty()) {
        return PathBuf::from(path);
    }
    let bundled = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tools/cvc5-1.4.2/cvc5-Linux-x86_64-static-gpl/bin/cvc5");
    if bundled.is_file() {
        return bundled;
    }
    PathBuf::from("cvc5")
}

fn execute(script: &Script, timeout_ms: u64) -> SmtVerdict {
    let unknown = SmtVerdict::Unknown;
    let start = Instant::now();
    let budget = Duration::from_millis(timeout_ms);
    let mut child = match Command::new(cvc5_bin())
        .args([
            "--lang",
            "smt2",
            &format!("--tlimit-per={timeout_ms}"),
            "--produce-models",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(error) => return unknown(format!("cannot start cvc5: {error}")),
    };
    let mut input = child.stdin.take().unwrap();
    let mut output = child.stdout.take().unwrap();
    let mut errors = child.stderr.take().unwrap();
    let aliases: Vec<_> = script
        .values
        .iter()
        .flat_map(|(_, v)| match v {
            Value::Scalar(s) => std::slice::from_ref(s),
            Value::Word(w) => &w.bits,
        })
        .map(String::as_str)
        .collect();
    let get_values = if aliases.is_empty() {
        String::new()
    } else {
        format!("(get-value ({}))\n", aliases.join(" "))
    };
    let result = thread::scope(|scope| {
        scope.spawn(move || {
            let _ = input
                .write_all(script.text.as_bytes())
                .and_then(|_| input.write_all(get_values.as_bytes()));
        });
        let stdout = scope.spawn(move || {
            let mut text = String::new();
            let _ = output.read_to_string(&mut text);
            text
        });
        let stderr = scope.spawn(move || {
            let mut text = String::new();
            let _ = errors.read_to_string(&mut text);
            text
        });
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break Ok((stdout.join().unwrap(), stderr.join().unwrap())),
                Ok(None) if start.elapsed() < budget => thread::sleep(Duration::from_millis(2)),
                state => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err(state
                        .err()
                        .map_or_else(|| "cvc5 timeout".into(), |error| error.to_string()));
                }
            }
        }
    });
    let (stdout, stderr) = match result {
        Ok(value) => value,
        Err(text) => return unknown(text),
    };
    let mut lines = stdout.lines();
    match lines.next().map(str::trim) {
        Some("sat") => {
            let rest = lines.collect::<Vec<_>>().join(" ");
            let mut parts = rest
                .split(|ch: char| ch.is_whitespace() || ch == '(' || ch == ')')
                .filter(|text| !text.is_empty());
            let modulus_text = script.modulus.to_string();
            let mut model = HashMap::new();
            while let Some(name) = parts.next() {
                let Some((raw, m)) = parts
                    .next()
                    .and_then(|token| token.strip_prefix("#f"))
                    .and_then(|token| token.split_once('m'))
                else {
                    break;
                };
                if m != modulus_text {
                    return unknown(format!(
                        "cvc5 model modulus mismatch for {name}: got {m}, expected {modulus_text}"
                    ));
                }
                let Ok(value) = raw.parse::<BigInt>() else {
                    return unknown(format!(
                        "cvc5 model invalid field literal for {name}: {raw}"
                    ));
                };
                let canonical = euclidean(&value, &script.modulus).unwrap().1;
                model.insert(name, canonical);
            }
            let mut values = std::collections::BTreeMap::new();
            for (name, value) in &script.values {
                let decoded = match value {
                    Value::Scalar(s) => model.get(s.as_str()).cloned(),
                    Value::Word(w) => {
                        w.bits
                            .iter()
                            .enumerate()
                            .try_fold(w.offset.clone(), |n, (i, b)| {
                                let bit = model.get(b.as_str())?;
                                (bit.is_zero() || bit.is_one()).then(|| n + (bit << i))
                            })
                    }
                };
                let Some(n) = decoded else {
                    return unknown(format!("cvc5 model missing or invalid value for {name}"));
                };
                let text = n.to_string();
                if let Some(prev) = values.insert(name.clone(), text.clone())
                    && prev != text
                {
                    return unknown(format!(
                        "conflicting observation value for {name}: {prev} vs {text}"
                    ));
                }
            }
            SmtVerdict::Sat(values)
        }
        Some("unsat") => SmtVerdict::Unsat,
        Some("unknown") => unknown("cvc5 returned unknown (possibly timeout)".into()),
        _ => unknown(format!(
            "cvc5 did not solve the field query: {} {}",
            stdout.trim(),
            stderr.trim()
        )),
    }
}

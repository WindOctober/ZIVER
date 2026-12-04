//! Symbolically evaluates generator and constraint blocks for a table row.

use super::{range::type_interval, state::*};
use crate::{
    dsl::ast::*,
    ir::{
        resolve::{arithmetic_type, constant, resolve_type},
        *,
    },
};
use anyhow::{Context, Result};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::{collections::HashSet, rc::Rc};

pub struct Row<'a> {
    pub table: &'a Table,
    pub current: &'a Store,
    pub prev: Option<&'a Store>,
    pub next: Option<&'a Store>,
    // None is an abstract row: either boundary flag is possible.
    pub index: Option<usize>,
}

pub struct Engine<'a> {
    pub program: &'a Program,
    pub state: State,
    pub modulus: BigInt,
    pub mod_opt: bool,
    label: String,
    generator: bool,
    edge_values: Store,
    fact_guard: Formula,
    pending_bounds: Vec<Formula>,
    residues: ResidueNormalizer,
    prime_field: bool,
}
impl<'a> Engine<'a> {
    pub fn new(program: &'a Program, label: &str, generator: bool, mod_opt: bool) -> Self {
        Self {
            program,
            state: State::default(),
            modulus: program.field.modulus(),
            mod_opt,
            label: label.into(),
            generator,
            edge_values: Store::new(),
            fact_guard: boolean(false),
            pending_bounds: Vec::new(),
            residues: ResidueNormalizer::default(),
            prime_field: mod_opt && program.field.is_proven_prime(),
        }
    }
    fn fresh(&mut self, tag: &str, ty: SymType) -> Term {
        self.state.fresh(&format!("@{}:{tag}", self.label), ty)
    }
    pub fn reduce(&mut self, term: Term) -> Term {
        if !self.mod_opt {
            return modulo(term, int(self.modulus.clone()));
        }
        let term = self.residues.strip(&term, &self.modulus);
        if self
            .state
            .range_hints
            .interval(&term, &self.modulus)
            .is_some_and(|(lo, hi)| !lo.is_negative() && hi < self.modulus)
        {
            term
        } else {
            modulo(term, int(self.modulus.clone()))
        }
    }

    fn field_mul(&mut self, lhs: Term, rhs: Term) -> Term {
        let (k, operand) = match (known(&lhs), known(&rhs)) {
            (Some(k), None) if self.prime_field => (k, &rhs),
            (None, Some(k)) if self.prime_field => (k, &lhs),
            _ => return self.reduce(mul([lhs, rhs])),
        };
        let reduced = self.reduce(mul([lhs.clone(), rhs.clone()]));
        if residue_operand(&reduced, &self.modulus).is_none() {
            return reduced;
        }
        const MAX_DENOMINATOR: u32 = 1_048_576;
        // The KoalaBear inverse of 65536 has signed magnitude 32512.
        // Use a lower cutoff for multipliers so both signs of it qualify.
        const MIN_MULTIPLIER: u32 = 16_384;
        let multiplier = Self::signed_residue(k, &self.modulus).abs();
        // A radix multiplier is cheaper as a coefficient, not an inverse witness.
        if multiplier < MIN_MULTIPLIER.into() || (&multiplier & (&multiplier - 1u8)).is_zero() {
            return reduced;
        }
        let Some(c) = k.modinv(&self.modulus) else {
            return reduced;
        };
        let c = Self::signed_residue(&c, &self.modulus);
        let magnitude = c.abs();
        if magnitude > MAX_DENOMINATOR.into() || magnitude <= BigInt::one() {
            return reduced;
        }
        let q = self.fresh("small_inv", SymType::Field);
        let e = self.residues.strip(operand, &self.modulus);
        // In `over`, a definition depending on an existential cell
        // must be projected along with that cell.
        let depends_on_hidden = !self.state.unpinned.is_empty() && {
            let vars = rewrite::term_vars(&e);
            self.state
                .unpinned
                .iter()
                .any(|term| matches!(&**term, SymExpr::Var(name, _) if vars.contains(name)))
        };
        if depends_on_hidden {
            self.state.unpinned.push(q.clone());
        } else {
            self.state.pinned.push(q.clone());
        }
        let residue = |term| mod_zero(term, self.modulus.clone());
        let zero = residue(e.clone());
        let one = residue(sub(e.clone(), int(c.clone())));
        let difference = sub(mul([int(c), q.clone()]), e);
        // Expose the Boolean cases in both directions, so a Boolean check
        // (or its negation) can avoid the wide congruence. All cases together
        // define the unique field solution of c*q ≡ E (mod p).
        self.state.aux_constraints.extend([
            eq(indicator(zero.clone()), indicator(eq(q.clone(), int(0)))),
            eq(indicator(one.clone()), indicator(eq(q.clone(), int(1)))),
            implies(not(or([zero, one])), residue(difference)),
        ]);
        q
    }

    fn signed_residue(n: &BigInt, p: &BigInt) -> BigInt {
        let (_, r) = euclidean(n, p).expect("positive field modulus");
        if &r * 2 > *p { r - p } else { r }
    }

    pub(super) fn equal(&mut self, left: Term, right: Term) -> Formula {
        if !self.mod_opt {
            return eq(left, right);
        }
        if Rc::ptr_eq(&left, &right) {
            return boolean(true);
        }
        let canonical_constant = |term: &Term| {
            known(term).is_some_and(|value| !value.is_negative() && value < &self.modulus)
        };
        let difference = match (
            residue_operand(&left, &self.modulus),
            residue_operand(&right, &self.modulus),
        ) {
            (Some(lhs), Some(rhs)) => sub(lhs.clone(), rhs.clone()),
            (Some(operand), None) if canonical_constant(&right) => sub(operand.clone(), right),
            (None, Some(operand)) if canonical_constant(&left) => sub(operand.clone(), left),
            _ if known(&right).is_some_and(Zero::is_zero) => return self.integer_zero(&left),
            _ if known(&left).is_some_and(Zero::is_zero) => return self.integer_zero(&right),
            _ => return eq(left, right),
        };
        self.residue_zero_of(difference)
    }

    pub(super) fn residue_zero_of(&mut self, term: Term) -> Formula {
        if !self.mod_opt {
            return eq(modulo(term, int(self.modulus.clone())), int(0));
        }
        let polynomial = self.residues.strip(&term, &self.modulus);
        self.residue_zero(&polynomial)
    }

    fn integer_zero(&mut self, term: &Term) -> Formula {
        match &**term {
            SymExpr::Mul(factors) => or(factors
                .iter()
                .map(|factor| self.equal(factor.clone(), int(0)))),
            _ => eq(term.clone(), int(0)),
        }
    }

    fn residue_zero(&mut self, polynomial: &Term) -> Formula {
        match &**polynomial {
            SymExpr::Mul(factors) if self.prime_field => {
                return or(factors.iter().map(|factor| self.residue_zero(factor)));
            }
            SymExpr::Neg(operand) => return self.residue_zero(operand),
            _ => {}
        }
        // Zero is the only multiple of p strictly between -p and p.
        if self
            .state
            .range_hints
            .interval(polynomial, &self.modulus)
            .is_some_and(|(lo, hi)| -lo < self.modulus && hi < self.modulus)
        {
            self.integer_zero(polynomial)
        } else {
            eq(
                modulo(polynomial.clone(), int(self.modulus.clone())),
                int(0),
            )
        }
    }

    fn active_guard(&self, guard: Formula) -> Formula {
        if self.generator {
            and([guard, self.state.live.clone()])
        } else {
            guard
        }
    }
    fn require(&mut self, guard: Formula, condition: Formula) {
        if truth(&guard) == Some(false) || truth(&condition) == Some(true) {
            return;
        }
        // A short-circuit or zero-weight guard does not establish facts for the whole statement.
        if Rc::ptr_eq(&guard, &self.fact_guard) {
            if self.generator {
                // Other checks in this statement still use its entry liveness guard.
                self.pending_bounds.push(condition.clone());
            } else {
                self.state.range_hints.refine(&condition, &self.modulus);
            }
        }
        if self.generator {
            self.state.live = and([self.state.live.clone(), implies(guard, condition)]);
        } else {
            self.state.path_conditions.push(implies(guard, condition));
        }
    }

    fn apply_pending_bounds(&mut self) {
        for condition in self.pending_bounds.drain(..) {
            self.state.range_hints.refine(&condition, &self.modulus);
        }
    }

    fn branch(
        &mut self,
        block: &Block,
        row: Option<&Row<'_>>,
        guard: Formula,
        condition: Formula,
    ) -> Result<()> {
        if block.is_empty() {
            return Ok(());
        }
        let checkpoint = self.state.range_hints.checkpoint();
        self.state.range_hints.refine(&condition, &self.modulus);
        let result = self.block(block, row, and([guard, condition]));
        self.state.range_hints.restore(checkpoint);
        result
    }
    fn coerce(&mut self, value: Value, ty: Type, guard: Formula) -> Value {
        let source_type = value.ty.scalar();
        let cells = value
            .cells
            .into_iter()
            .map(|term| match ty.scalar() {
                SymType::Field if source_type == SymType::Field => term,
                SymType::Field => self.reduce(term),
                scalar_ty => {
                    if let Some((lo, hi)) = type_interval(scalar_ty, &self.modulus) {
                        let within = self
                            .state
                            .range_hints
                            .interval(&term, &self.modulus)
                            .is_some_and(|(min, max)| lo <= min && max <= hi);
                        if !within {
                            self.require(guard.clone(), in_range(term.clone(), lo, hi, None));
                        }
                    }
                    term
                }
            })
            .collect();
        Value { ty, cells }
    }

    fn lift_generator_value(&mut self, mut value: Value, active: &Formula) -> Value {
        if self.generator && truth(active) != Some(false) {
            for term in &mut value.cells {
                if matches!(&**term, SymExpr::Const(_) | SymExpr::Var(..)) {
                    continue;
                }
                let def = self.fresh("def", value.ty.scalar());
                // Coercion and other RHS checks have already updated liveness. On
                // dead paths zero gives the typed definition a witness as well.
                let rhs = ite(active.clone(), term.clone(), int(0));
                if let Some((lo, hi)) = self.state.range_hints.interval(&rhs, &self.modulus) {
                    self.pending_bounds
                        .push(in_range(def.clone(), lo, hi, None));
                }
                self.state.aux_constraints.push(eq(def.clone(), rhs));
                *term = def;
            }
        }
        value
    }
    fn require_index(&mut self, index: Term, len: usize, guard: Formula) {
        let in_bounds = if len == 0 {
            boolean(false)
        } else {
            in_range(index, 0.into(), (len - 1).into(), None)
        };
        self.require(guard, in_bounds);
    }
    fn index_value(&mut self, value: Value, index: Term, guard: Formula) -> Value {
        self.require_index(index.clone(), value.cells.len(), guard);
        let selected = if let Some(constant) = known(&index) {
            constant
                .to_usize()
                .and_then(|slot| value.cells.get(slot).cloned())
                .unwrap_or_else(|| int(0))
        } else {
            value
                .cells
                .into_iter()
                .enumerate()
                .rev()
                .fold(int(0), |rest, (slot, cell)| {
                    ite(eq(index.clone(), int(slot)), cell, rest)
                })
        };
        Value::scalar(selected, value.ty.scalar())
    }
    fn eval_scalar(&mut self, expr: &Expr, row: Option<&Row<'_>>, guard: Formula) -> Result<Term> {
        Ok(self.eval(expr, row, guard)?.into_scalar())
    }
    fn eval_condition(
        &mut self,
        expr: &Expr,
        row: Option<&Row<'_>>,
        guard: Formula,
    ) -> Result<Formula> {
        Ok(nonzero(self.eval_scalar(expr, row, guard)?))
    }
    fn eval(&mut self, expr: &Expr, row: Option<&Row<'_>>, guard: Formula) -> Result<Value> {
        let scalar = Value::scalar;
        Ok(match expr {
            Expr::Int(value) => scalar(int(value.clone()), SymType::Int),
            Expr::Bool(value) => scalar(int(u8::from(*value)), SymType::Bool),
            Expr::Name(name) if matches!(name.as_str(), "is_first" | "is_last") => {
                let row = row.unwrap();
                let flag = if let Some(index) = row.index {
                    int(u8::from(if name == "is_first" {
                        index == 0
                    } else {
                        index + 1 == row.table.rows
                    }))
                } else {
                    self.edge_value(name, Type::Scalar(SymType::Bool))
                        .into_scalar()
                };
                scalar(flag, SymType::Bool)
            }
            Expr::Name(name) => {
                if let Some(value) = self.state.store.get(name).cloned() {
                    if let Some(init) = self.state.initialized.get(name) {
                        self.require(guard, and(init.clone()));
                    }
                    value
                } else {
                    scalar(
                        int(self.program.constants[name].clone()),
                        self.program.constant_types[name],
                    )
                }
            }
            Expr::Index(array, index) => {
                let index = self.eval_scalar(index, row, guard.clone())?;
                let value = if let Expr::Name(name) = &**array
                    && let Some(init) = self.state.initialized.get(name)
                {
                    let defined = if let Some(i) = known(&index) {
                        i.to_usize()
                            .and_then(|i| init.get(i))
                            .cloned()
                            .unwrap_or_else(|| boolean(false))
                    } else {
                        or(init.iter().enumerate().map(|(slot, initialized)| {
                            and([eq(index.clone(), int(slot)), initialized.clone()])
                        }))
                    };
                    self.require(guard.clone(), defined);
                    self.state.store[name].clone()
                } else {
                    self.eval(array, row, guard.clone())?
                };
                self.index_value(value, index, guard)
            }
            Expr::Unary(Unary::Not, operand) => scalar(
                indicator(not(self.eval_condition(operand, row, guard)?)),
                SymType::Bool,
            ),
            Expr::Unary(Unary::Neg, operand) => {
                let value = self.eval(operand, row, guard)?;
                let ty = value.ty.scalar();
                let negated = neg(value.into_scalar());
                if ty == SymType::Field {
                    scalar(self.reduce(negated), ty)
                } else {
                    scalar(negated, SymType::Int)
                }
            }
            Expr::Binary(op, lhs, rhs) if matches!(op, Op::And | Op::Or) => {
                let lhs = self.eval_condition(lhs, row, guard.clone())?;
                let evaluate_rhs = if *op == Op::And {
                    lhs.clone()
                } else {
                    not(lhs.clone())
                };
                let rhs_guard = and([guard, evaluate_rhs]);
                let rhs = if truth(&rhs_guard) == Some(false) {
                    boolean(*op == Op::Or)
                } else {
                    self.eval_condition(rhs, row, rhs_guard)?
                };
                scalar(
                    indicator(if *op == Op::And {
                        and([lhs, rhs])
                    } else {
                        or([lhs, rhs])
                    }),
                    SymType::Bool,
                )
            }
            Expr::Binary(op, lhs, rhs) => {
                let lhs = self.eval(lhs, row, guard.clone())?;
                let rhs = self.eval(rhs, row, guard.clone())?;
                if matches!(op, Op::Eq | Op::Ne) {
                    let equal = and(lhs
                        .cells
                        .into_iter()
                        .zip(rhs.cells)
                        .map(|(lhs, rhs)| self.equal(lhs, rhs)));
                    scalar(
                        indicator(if *op == Op::Eq { equal } else { not(equal) }),
                        SymType::Bool,
                    )
                } else {
                    let ty = arithmetic_type(lhs.ty.scalar(), rhs.ty.scalar(), *op);
                    let (lhs, rhs) = (lhs.into_scalar(), rhs.into_scalar());
                    match op {
                        Op::Mul if ty == SymType::Field => scalar(self.field_mul(lhs, rhs), ty),
                        Op::Lt | Op::Le | Op::Gt | Op::Ge => scalar(
                            indicator(match op {
                                Op::Lt => lt(lhs, rhs),
                                Op::Le => le(lhs, rhs),
                                Op::Gt => gt(lhs, rhs),
                                _ => ge(lhs, rhs),
                            }),
                            SymType::Bool,
                        ),
                        _ => {
                            let result = match op {
                                Op::Add => add([lhs, rhs]),
                                Op::Sub => sub(lhs, rhs),
                                Op::Mul => mul([lhs, rhs]),
                                Op::Div | Op::Mod => {
                                    self.require(guard, nonzero(rhs.clone()));
                                    if *op == Op::Div {
                                        div(lhs, rhs)
                                    } else {
                                        modulo(lhs, rhs)
                                    }
                                }
                                _ => unreachable!(),
                            };
                            scalar(
                                if ty == SymType::Field {
                                    self.reduce(result)
                                } else {
                                    result
                                },
                                ty,
                            )
                        }
                    }
                }
            }
            Expr::Call(name, args) if matches!(name.as_str(), "prev" | "next") => {
                let row = row.unwrap();
                let (column, index) = match &args[0] {
                    Expr::Name(column) => (column, None),
                    Expr::Index(array, index) => {
                        let Expr::Name(column) = &**array else {
                            unreachable!()
                        };
                        (column, Some(index))
                    }
                    _ => unreachable!(),
                };
                let other = if name == "prev" { row.prev } else { row.next };
                let value = if let Some(other) = other {
                    other[column].clone()
                } else {
                    self.edge_value(&format!("{name}:{column}"), row.current[column].ty)
                };
                if let Some(index) = index {
                    let index = self.eval_scalar(index, Some(row), guard.clone())?;
                    self.index_value(value, index, guard)
                } else {
                    value
                }
            }
            Expr::Call(name, args) => {
                let args = args
                    .iter()
                    .map(|arg| self.eval_scalar(arg, row, guard.clone()))
                    .collect::<Result<Vec<_>>>()?;
                match (name.as_str(), args.as_slice()) {
                    ("int", [input]) => scalar(input.clone(), SymType::Int),
                    ("mod_p", [input]) => scalar(self.reduce(input.clone()), SymType::Field),
                    ("inv", [input]) => {
                        let input = self.reduce(input.clone());
                        let const_inv = known(&input).and_then(|input| input.modinv(&self.modulus));
                        let inverse = if let Some(constant) = const_inv {
                            int(constant)
                        } else if self.generator && known(&input).is_some_and(Zero::is_zero) {
                            int(0)
                        } else {
                            let inverse = self.fresh("inv", SymType::Field);
                            let (zero, inverse_relation) = if self.generator {
                                let zero = self.equal(input.clone(), int(0));
                                let product = self.reduce(mul([input, inverse.clone()]));
                                (zero, self.equal(product, int(1)))
                            } else {
                                // In `over`, definitions must admit a witness even when a
                                // constraint supplying an interval bound fails.
                                let modulus = int(self.modulus.clone());
                                let operand = if self.mod_opt {
                                    self.residues.strip(&input, &self.modulus)
                                } else {
                                    input
                                };
                                let zero = eq(modulo(operand.clone(), modulus.clone()), int(0));
                                let product = modulo(mul([operand, inverse.clone()]), modulus);
                                (zero, eq(product, int(1)))
                            };
                            self.state
                                .aux_constraints
                                .push(implies(guard, or([zero.clone(), inverse_relation])));
                            if self.generator {
                                ite(zero, int(0), inverse)
                            } else {
                                self.state.unpinned.push(inverse.clone());
                                inverse
                            }
                        };
                        scalar(inverse, SymType::Field)
                    }
                    ("range_u8" | "range_u16" | "range_u24" | "range_u32", [input]) => {
                        let width = name[7..].parse().unwrap();
                        scalar(indicator(unsigned(input.clone(), width)), SymType::Bool)
                    }
                    ("byte_and" | "byte_or" | "byte_xor", [output, lhs, rhs]) => scalar(
                        indicator(and([
                            unsigned(output.clone(), 8),
                            unsigned(lhs.clone(), 8),
                            unsigned(rhs.clone(), 8),
                            eq(output.clone(), encode_bitwise(name, lhs, rhs, 8, false)),
                        ])),
                        SymType::Bool,
                    ),
                    ("bit_and" | "bit_or" | "bit_xor", [lhs, rhs]) => {
                        scalar(self.eval_bitwise(name, lhs, rhs), SymType::Int)
                    }
                    ("bit_extract", [input, index, width]) => {
                        scalar(self.extract_bit(input, index, width, guard)?, SymType::Bool)
                    }
                    ("u32_bytes", [input]) => {
                        self.require(guard, unsigned(input.clone(), 32));
                        Value {
                            ty: Type::Array(SymType::Uint(8), 4),
                            cells: (0..4)
                                .map(|byte| {
                                    modulo(
                                        div(input.clone(), int(BigInt::one() << (byte * 8))),
                                        int(256),
                                    )
                                })
                                .collect(),
                        }
                    }
                    _ => unreachable!("resolved builtin {name}"),
                }
            }
        })
    }
    fn edge_value(&mut self, key: &str, ty: Type) -> Value {
        if let Some(value) = self.edge_values.get(key) {
            return value.clone();
        }
        let cells = (0..ty.slots())
            .map(|_| {
                let value = self.fresh(key, ty.scalar());
                if !self.generator {
                    self.state.unpinned.push(value.clone());
                }
                value
            })
            .collect();
        let value = Value { ty, cells };
        self.edge_values.insert(key.into(), value.clone());
        value
    }
    fn eval_bitwise(&mut self, name: &str, lhs: &Term, rhs: &Term) -> Term {
        let op = match name {
            "bit_and" => BitOp::And,
            "bit_or" => BitOp::Or,
            _ => BitOp::Xor,
        };
        if known(lhs).is_some() && known(rhs).is_some() || Rc::ptr_eq(lhs, rhs) {
            return bitwise_int(op, lhs.clone(), rhs.clone());
        }
        let lhs_bounds = self.state.range_hints.interval(lhs, &self.modulus);
        let rhs_bounds = self.state.range_hints.interval(rhs, &self.modulus);
        if op == BitOp::And {
            // A bounded nonnegative mask bounds the result even when the other
            // operand is a signed or unbounded integer.
            if let Some((_, hi)) = lhs_bounds
                .iter()
                .chain(&rhs_bounds)
                .filter(|(lo, _)| !lo.is_negative())
                .min_by_key(|(_, hi)| hi.bits())
            {
                return encode_bitwise(name, lhs, rhs, hi.bits() as usize, false);
            }
        }
        if let Some(((lhs_lo, lhs_hi), (rhs_lo, rhs_hi))) = lhs_bounds.zip(rhs_bounds) {
            let signed = lhs_lo.is_negative() || rhs_lo.is_negative();
            let width = [lhs_lo, lhs_hi, rhs_lo, rhs_hi]
                .iter()
                .map(BigInt::bits)
                .max()
                .unwrap();
            if width <= 4096 {
                return encode_bitwise(
                    name,
                    lhs,
                    rhs,
                    width as usize + usize::from(signed),
                    signed,
                );
            }
        }
        bitwise_int(op, lhs.clone(), rhs.clone())
    }
    fn extract_bit(
        &mut self,
        input: &Term,
        index: &Term,
        width: &Term,
        guard: Formula,
    ) -> Result<Term> {
        self.require(
            guard.clone(),
            and([
                ge(index.clone(), int(0)),
                lt(index.clone(), width.clone()),
                ge(input.clone(), int(0)),
            ]),
        );
        let input_bits = self
            .state
            .range_hints
            .interval(input, &self.modulus)
            .map(|(_, hi)| hi.bits() as usize);
        if let Some(constant_width) = known(width) {
            if constant_width.is_negative() {
                return Ok(int(0));
            }
            if let Some(bits) = constant_width.to_usize().filter(|&bits| bits <= 4096) {
                self.require(guard, unsigned(input.clone(), bits));
            } else if !input_bits.is_some_and(|bits| BigInt::from(bits) <= *constant_width) {
                self.require(guard, lt(input.clone(), pow2(width.clone())));
            }
        } else if let Some(bits) = input_bits.filter(|&bits| bits <= 4096) {
            // An unsigned value fits in a width iff none of its bits
            // at or beyond width are set. This avoids unrolling to width's upper bound.
            for bit_index in 0..bits {
                self.require(
                    guard.clone(),
                    or([
                        gt(width.clone(), int(bit_index)),
                        lt(input.clone(), pow2(int(bit_index))),
                    ]),
                );
            }
        } else {
            self.require(guard, lt(input.clone(), pow2(width.clone())));
        }
        let cap = input_bits
            .into_iter()
            .chain(known(width).and_then(ToPrimitive::to_usize))
            .min();
        if let Some(constant_index) = known(index) {
            if constant_index.is_negative()
                || cap.is_some_and(|bits| BigInt::from(bits) <= *constant_index)
            {
                return Ok(int(0));
            }
            if let Some(bits) = constant_index.to_usize().filter(|&bits| bits <= 4096) {
                return Ok(bit_at(input, bits));
            }
        } else if let Some(bits) = cap.filter(|&bits| bits <= 4096) {
            return Ok((0..bits).rev().fold(int(0), |rest, bit_index| {
                ite(
                    eq(index.clone(), int(bit_index)),
                    bit_at(input, bit_index),
                    rest,
                )
            }));
        }
        Ok(modulo(div(input.clone(), pow2(index.clone())), int(2)))
    }
    pub fn row(&mut self, row: Row<'_>) -> Result<()> {
        self.edge_values.clear();
        self.state.store = row.current.clone();
        self.state.initialized.clear();
        if self.generator {
            for column in &row.table.columns {
                if column.role != Role::Pub {
                    self.state
                        .initialized
                        .insert(column.name.clone(), vec![boolean(false); column.ty.slots()]);
                }
            }
        }
        let block = if self.generator {
            &row.table.generator
        } else {
            &row.table.constraints
        };
        self.block(block, Some(&row), boolean(true))
            .with_context(|| {
                format!(
                    "{} row {} {}",
                    row.table.name,
                    row.index
                        .map_or("abstract".into(), |index| index.to_string()),
                    if self.generator { "gen" } else { "constraints" }
                )
            })?;
        if self.generator {
            let complete = and(self.state.initialized.values().flatten().cloned());
            self.require(boolean(true), complete);
            for column in &row.table.columns {
                if column.role != Role::Pub {
                    let output = tuple_eq(
                        &row.current[&column.name].cells,
                        &self.state.store[&column.name].cells,
                    );
                    self.state
                        .path_conditions
                        .push(implies(self.state.live.clone(), output));
                }
            }
        }
        Ok(())
    }

    // Run on the dedicated observer engine, not in the generator or AIR state.
    pub(super) fn witness_difference(
        &mut self,
        table: &Table,
        honest: &Store,
        candidate: &Store,
    ) -> Result<Formula> {
        let different = or(table
            .columns
            .iter()
            .filter(|column| column.role == Role::Wit)
            .map(|column| {
                not(tuple_eq(
                    &honest[&column.name].cells,
                    &candidate[&column.name].cells,
                ))
            }));
        let Some(expr) = table
            .observe_when
            .as_ref()
            .filter(|_| truth(&different) != Some(false))
        else {
            return Ok(different);
        };
        let mut observe = |store: &Store| -> Result<Formula> {
            self.state.store.clone_from(store);
            let condition = self.eval_condition(expr, None, boolean(true))?;
            // Undefined selectors must not mask witness differences. Use the
            // expression's guarded safety checks without adding them to the AIR.
            let defined = and(self.state.path_conditions.drain(..));
            Ok(implies(defined, condition))
        };
        Ok(and([
            or([observe(honest)?, observe(candidate)?]),
            different,
        ]))
    }
    fn block(&mut self, block: &Block, row: Option<&Row<'_>>, guard: Formula) -> Result<()> {
        if !self.generator && self.mod_opt && truth(&guard) != Some(false) {
            let mut bindings = self
                .state
                .store
                .iter()
                .map(|(name, value)| {
                    let simple = value
                        .cells
                        .iter()
                        .all(|cell| matches!(&**cell, SymExpr::Var(..) | SymExpr::Const(_)));
                    (name.clone(), simple.then(|| value.clone()))
                })
                .collect();
            self.preview_bounds(block, &mut bindings)?;
        }
        use Stmt::*;
        let mut introduced = vec![];
        for stmt in block {
            let active = self.active_guard(guard.clone());
            if truth(&active) == Some(false) {
                break;
            }
            self.fact_guard = active.clone();
            match stmt {
                Let(name, annotation, expr) => {
                    let mut value = self.eval(expr, row, active.clone())?;
                    if let Some(annotation) = annotation {
                        value = self.coerce(value, resolve_type(annotation, self.program)?, active);
                    }
                    let value = self.lift_generator_value(value, &self.active_guard(guard.clone()));
                    self.state.store.insert(name.clone(), value);
                    introduced.push(name);
                }
                MapRead(timestamp, value, map_name, address) => {
                    let map = &self.program.maps[map_name];
                    let address = self.eval(address, row, active.clone())?;
                    let address_cells = self.coerce(address, map.address, active).cells;
                    let (loaded_timestamp, loaded) = self.read_map(map_name, address_cells);
                    self.state.store.insert(timestamp.clone(), loaded_timestamp);
                    self.state.store.insert(value.clone(), loaded);
                    introduced.extend([timestamp, value]);
                }
                MapWrite(map_name, address, timestamp, value) => {
                    let map = &self.program.maps[map_name];
                    let mut values = Vec::with_capacity(3);
                    for (expr, ty) in [
                        (address, map.address),
                        (timestamp, map.timestamp),
                        (value, map.value),
                    ] {
                        let evaluated = self.eval(expr, row, active.clone())?;
                        values.push(self.coerce(evaluated, ty, active.clone()));
                    }
                    let mut value = values.into_iter();
                    let entry = MemoryCell {
                        addr: value.next().unwrap().cells,
                        ts: value.next().unwrap(),
                        val: value.next().unwrap(),
                        guard: self.active_guard(guard.clone()),
                    };
                    self.state
                        .map_state
                        .entry(map_name.clone())
                        .or_default()
                        .writes
                        .push(entry);
                }
                Assign(name, index, expr) => {
                    let ty = self.state.store[name].ty;
                    let len = self.state.store[name].cells.len();
                    let index_term = index
                        .as_ref()
                        .map(|index| self.eval_scalar(index, row, active.clone()))
                        .transpose()?;
                    let value = self.eval(expr, row, active.clone())?;
                    let value = self.coerce(
                        value,
                        if index.is_some() {
                            Type::Scalar(ty.scalar())
                        } else {
                            ty
                        },
                        active.clone(),
                    );
                    if let Some(index) = &index_term {
                        self.require_index(index.clone(), len, active);
                    }
                    let active = self.active_guard(guard.clone());
                    let value = self.lift_generator_value(value, &active);
                    if let Some(index) = index_term.as_ref().and_then(known) {
                        if let Some(slot) = index.to_usize().filter(|&i| i < len) {
                            let cell = &mut self.state.store.get_mut(name).unwrap().cells[slot];
                            *cell = ite(active.clone(), value.into_scalar(), cell.clone());
                            if let Some(init) = self.state.initialized.get_mut(name) {
                                init[slot] = or([init[slot].clone(), active]);
                            }
                        }
                        self.apply_pending_bounds();
                        continue;
                    }
                    let old = self.state.store.get_mut(name).unwrap();
                    let write_guards: Vec<_> = (0..len)
                        .map(|slot| {
                            if let Some(index) = &index_term {
                                and([active.clone(), eq(index.clone(), int(slot))])
                            } else {
                                active.clone()
                            }
                        })
                        .collect();
                    if let Some(init) = self.state.initialized.get_mut(name) {
                        for (defined, write_guard) in init.iter_mut().zip(&write_guards) {
                            *defined = or([defined.clone(), write_guard.clone()]);
                        }
                    }
                    old.cells = old
                        .cells
                        .drain(..)
                        .enumerate()
                        .map(|(slot, previous)| {
                            ite(
                                write_guards[slot].clone(),
                                value.cells[if index.is_some() { 0 } else { slot }].clone(),
                                previous,
                            )
                        })
                        .collect();
                }
                If(expr, then_block, else_block) => {
                    let condition = self.eval_condition(expr, row, active)?;
                    self.apply_pending_bounds();
                    self.branch(then_block, row, guard.clone(), condition.clone())?;
                    self.branch(else_block, row, guard.clone(), not(condition))?;
                }
                When(expr, then_block) => {
                    let condition = self.eval_condition(expr, row, active)?;
                    self.apply_pending_bounds();
                    self.branch(then_block, row, guard.clone(), condition)?;
                }
                For(binding, start, end, body) => {
                    let mut counter = constant(start, self.program)?;
                    let end = constant(end, self.program)?;
                    while counter < end {
                        if truth(&self.active_guard(guard.clone())) == Some(false) {
                            break;
                        }
                        self.state.store.insert(
                            binding.clone(),
                            Value::scalar(int(counter.clone()), SymType::Int),
                        );
                        self.block(body, row, guard.clone())?;
                        counter += 1;
                    }
                    self.state.store.remove(binding);
                }
                Assert(expr) => {
                    let condition = self.eval_condition(expr, row, active.clone())?;
                    self.require(active, condition);
                }
                AssertBool(expr) => {
                    let value = self.eval_scalar(expr, row, active.clone())?;
                    self.require(active, unsigned(value, 1));
                }
                AssertRange(expr, spec) => {
                    let value = self.eval_scalar(expr, row, active.clone())?;
                    let condition = match spec {
                        RangeSpec::Type(ty) => type_interval(*ty, &self.modulus).map_or_else(
                            || boolean(true),
                            |(lo, hi)| {
                                in_range(
                                    value.clone(),
                                    lo,
                                    hi,
                                    match ty {
                                        SymType::Uint(width) => Some(*width),
                                        SymType::Bool => Some(1),
                                        _ => None,
                                    },
                                )
                            },
                        ),
                        RangeSpec::Bounds(lower, upper) => {
                            let lower = self.eval_scalar(lower, row, active.clone())?;
                            let upper = self.eval_scalar(upper, row, active.clone())?;
                            if let Some((lower, upper)) = known(&lower).zip(known(&upper)) {
                                in_range(value, lower.clone(), upper.clone(), None)
                            } else {
                                and([le(lower, value.clone()), le(value, upper)])
                            }
                        }
                    };
                    self.require(active, condition);
                }
                Assume(expr) => {
                    let condition = self.eval_condition(expr, row, active.clone())?;
                    if self.generator {
                        let active = self.active_guard(active);
                        if truth(&active) == Some(true) {
                            self.pending_bounds.push(condition.clone());
                        }
                        self.state.assumptions.push(implies(active, condition));
                    } else {
                        self.require(active, condition);
                    }
                }
                Reject => self.require(active, boolean(false)),
                Lookup(name, args) => {
                    if let Some(target) = self.program.public_tables.get(name) {
                        let mut tuple = self.eval_tuple(
                            args,
                            target.params.iter().map(|param| param.1),
                            row,
                            active.clone(),
                        )?;
                        let flat = tuple
                            .iter()
                            .flat_map(|value| value.cells.iter().cloned())
                            .collect::<Vec<_>>();
                        match &target.relation {
                            PublicRelation::Predicate(predicate) => {
                                let bindings = target
                                    .params
                                    .iter()
                                    .map(|(name, _)| name.clone())
                                    .zip(tuple.drain(..))
                                    .collect();
                                let outer_store =
                                    std::mem::replace(&mut self.state.store, bindings);
                                let condition =
                                    self.eval_condition(predicate, None, active.clone());
                                self.state.store = outer_store;
                                self.require(active, condition?);
                            }
                            PublicRelation::Rows(rows) => self.require(
                                active,
                                or(rows.iter().map(|row| {
                                    tuple_eq(
                                        &flat,
                                        &row.iter()
                                            .map(|value| int(value.clone()))
                                            .collect::<Vec<_>>(),
                                    )
                                })),
                            ),
                            PublicRelation::Functional(_) => self.state.lookups.push(LookupEvent {
                                target: name.clone(),
                                tuple: flat,
                                guard: active,
                            }),
                        }
                    } else {
                        let target = self
                            .program
                            .tables
                            .iter()
                            .find(|target| target.name == *name)
                            .unwrap();
                        let tuple = self.eval_tuple(
                            args,
                            target.columns.iter().map(|column| column.ty),
                            row,
                            active.clone(),
                        )?;
                        self.state.lookups.push(LookupEvent {
                            target: name.clone(),
                            tuple: flatten(tuple),
                            guard: active,
                        });
                    }
                }
                Emit(side, channel, args, weight) => {
                    let bus = &self.program.buses[channel];
                    let weight = self.eval_scalar(weight, row, active.clone())?;
                    let weight = if bus.balance == Balance::Field {
                        self.reduce(weight)
                    } else {
                        weight
                    };
                    let nonzero_guard = and([active.clone(), nonzero(weight.clone())]);
                    let tuple = if truth(&nonzero_guard) == Some(false) {
                        vec![int(0); bus.params.iter().map(|param| param.1.slots()).sum()]
                    } else {
                        flatten(self.eval_tuple(
                            args,
                            bus.params.iter().map(|param| param.1),
                            row,
                            nonzero_guard,
                        )?)
                    };
                    self.state.bus_events.push(BusEvent {
                        channel: channel.clone(),
                        side: *side,
                        tuple,
                        mult: ite(active.clone(), weight, int(0)),
                        guard: active,
                    });
                }
            }
            self.apply_pending_bounds();
        }
        for name in introduced {
            self.state.store.remove(name);
        }
        Ok(())
    }

    // Read only unconditional facts expressed in stable bindings. In particular,
    // don't evaluate arbitrary RHSs here: they may create witnesses or side
    // conditions, or be simplified by the very bounds we're trying to prove.
    fn preview_bounds(&mut self, block: &Block, bindings: &mut BoundBindings) -> Result<()> {
        use Stmt::*;
        let mut assigned = HashSet::new();
        assigned_names(block, &mut assigned);
        for name in &assigned {
            if let Some(binding) = bindings.get_mut(*name) {
                *binding = None;
            }
        }
        for stmt in block {
            let condition = match stmt {
                Let(name, ..) => {
                    bindings.insert(name.clone(), None);
                    continue;
                }
                For(name, start, end, body) => {
                    let mut counter = constant(start, self.program)?;
                    let end = constant(end, self.program)?;
                    let mut nested = bindings.clone();
                    while counter < end {
                        nested.insert(
                            name.clone(),
                            Some(Value::scalar(int(counter.clone()), SymType::Int)),
                        );
                        self.preview_bounds(body, &mut nested)?;
                        counter += 1;
                        // Discard block-local bindings from the previous iteration.
                        nested.clone_from(bindings);
                    }
                    continue;
                }
                Assert(expr) | Assume(expr) => self.bound_predicate(expr, bindings),
                AssertBool(expr) => self
                    .bound_scalar(expr, bindings)
                    .map(|(value, _)| unsigned(value, 1)),
                AssertRange(expr, spec) => {
                    self.bound_scalar(expr, bindings).and_then(|(value, _)| {
                        let (lo, hi) = match spec {
                            RangeSpec::Type(ty) => type_interval(*ty, &self.modulus)?,
                            RangeSpec::Bounds(lo, hi) => (
                                known(&self.bound_scalar(lo, bindings)?.0)?.clone(),
                                known(&self.bound_scalar(hi, bindings)?.0)?.clone(),
                            ),
                        };
                        Some(in_range(value, lo, hi, None))
                    })
                }
                Lookup(name, args) => self.preview_lookup(name, args, bindings),
                _ => None,
            };
            if let Some(condition) = condition {
                self.state.range_hints.refine(&condition, &self.modulus);
            }
        }
        Ok(())
    }

    fn preview_lookup(
        &self,
        name: &str,
        args: &[Expr],
        bindings: &BoundBindings,
    ) -> Option<Formula> {
        let table = self.program.public_tables.get(name)?;
        let PublicRelation::Predicate(predicate) = &table.relation else {
            return None;
        };
        let params = args
            .iter()
            .zip(&table.params)
            .map(|(arg, (name, ty))| {
                let binding = self.bound_value(arg, bindings).map(|mut value| {
                    if ty.scalar() == SymType::Field && value.ty.scalar() != SymType::Field {
                        for cell in &mut value.cells {
                            // Don't mistake a bound on a reduced lookup argument
                            // for a bound on the original integer.
                            *cell = modulo(cell.clone(), int(self.modulus.clone()));
                        }
                    }
                    value.ty = *ty;
                    value
                });
                (name.clone(), binding)
            })
            .collect();
        self.bound_predicate(predicate, &params)
    }

    fn bound_scalar(&self, expr: &Expr, bindings: &BoundBindings) -> Option<(Term, SymType)> {
        let value = self.bound_value(expr, bindings)?;
        matches!(value.ty, Type::Scalar(_)).then(|| (value.cells[0].clone(), value.ty.scalar()))
    }

    fn bound_value(&self, expr: &Expr, bindings: &BoundBindings) -> Option<Value> {
        let (term, ty) = match expr {
            Expr::Int(n) => (int(n.clone()), SymType::Int),
            Expr::Bool(b) => (int(u8::from(*b)), SymType::Bool),
            Expr::Name(name) => {
                if let Some(binding) = bindings.get(name) {
                    return binding.clone();
                }
                (
                    int(self.program.constants.get(name)?.clone()),
                    self.program.constant_types[name],
                )
            }
            Expr::Index(array, index) => {
                let array = self.bound_value(array, bindings)?;
                let slot = known(&self.bound_scalar(index, bindings)?.0)?.to_usize()?;
                (array.cells.get(slot)?.clone(), array.ty.scalar())
            }
            Expr::Call(name, args) if name == "int" => {
                (self.bound_scalar(&args[0], bindings)?.0, SymType::Int)
            }
            Expr::Unary(Unary::Neg, operand) => {
                let (term, ty) = self.bound_scalar(operand, bindings)?;
                if ty == SymType::Field {
                    (modulo(neg(term), int(self.modulus.clone())), ty)
                } else {
                    (neg(term), SymType::Int)
                }
            }
            _ => return None,
        };
        Some(Value::scalar(term, ty))
    }

    fn bound_predicate(&self, expr: &Expr, bindings: &BoundBindings) -> Option<Formula> {
        let scalar = |expr| self.bound_scalar(expr, bindings).map(|(term, _)| term);
        match expr {
            Expr::Binary(Op::And, a, b) => Some(and([a, b]
                .into_iter()
                .filter_map(|part| self.bound_predicate(part, bindings)))),
            Expr::Binary(op, a, b) => {
                let a = scalar(a)?;
                let b = scalar(b)?;
                Some(match op {
                    Op::Eq => eq(a, b),
                    Op::Ne => ne(a, b),
                    Op::Lt => lt(a, b),
                    Op::Le => le(a, b),
                    Op::Gt => gt(a, b),
                    Op::Ge => ge(a, b),
                    _ => return None,
                })
            }
            Expr::Call(name, args)
                if matches!(
                    name.as_str(),
                    "range_u8" | "range_u16" | "range_u24" | "range_u32"
                ) =>
            {
                Some(unsigned(scalar(&args[0])?, name[7..].parse().unwrap()))
            }
            Expr::Call(name, args)
                if matches!(name.as_str(), "byte_and" | "byte_or" | "byte_xor") =>
            {
                Some(and(args.iter().filter_map(|expr| {
                    scalar(expr).map(|value| unsigned(value, 8))
                })))
            }
            _ => scalar(expr).map(nonzero),
        }
    }
    fn eval_tuple(
        &mut self,
        args: &[Expr],
        types: impl Iterator<Item = Type>,
        row: Option<&Row<'_>>,
        guard: Formula,
    ) -> Result<Vec<Value>> {
        args.iter()
            .zip(types)
            .map(|(arg, ty)| {
                let value = self.eval(arg, row, guard.clone())?;
                Ok(self.coerce(value, ty, guard.clone()))
            })
            .collect()
    }
    fn read_map(&mut self, map_name: &str, addr: Vec<Term>) -> (Value, Value) {
        let map = &self.program.maps[map_name];
        let mut initial = |ty: Type, label: &str| Value {
            ty,
            cells: (0..ty.slots())
                .map(|_| {
                    if map.init == Init::Zero {
                        int(0)
                    } else {
                        let tag = if map.init == Init::Public {
                            "public"
                        } else {
                            "arbitrary"
                        };
                        self.fresh(&format!("{map_name}:{tag}:{label}"), ty.scalar())
                    }
                })
                .collect(),
        };
        let mut value = (initial(map.timestamp, "ts"), initial(map.value, "value"));
        let memory = self.state.map_state.entry(map_name.into()).or_default();
        if map.init != Init::Zero {
            for cell in memory.initial.iter().rev() {
                value = select(cell, &addr, value);
            }
            memory.initial.push(MemoryCell {
                addr: addr.clone(),
                ts: value.0.clone(),
                val: value.1.clone(),
                guard: boolean(true),
            });
        }
        for cell in &memory.writes {
            value = select(cell, &addr, value);
        }
        value
    }
}
// None masks a name that is in scope but not safe to read in advance.
type BoundBindings = std::collections::HashMap<String, Option<Value>>;

fn assigned_names<'a>(block: &'a Block, names: &mut HashSet<&'a str>) {
    for stmt in block {
        match stmt {
            Stmt::Assign(name, ..) => {
                names.insert(name);
            }
            Stmt::For(_, _, _, body) | Stmt::When(_, body) => assigned_names(body, names),
            Stmt::If(_, yes, no) => {
                assigned_names(yes, names);
                assigned_names(no, names);
            }
            _ => {}
        }
    }
}

fn flatten(values: Vec<Value>) -> Vec<Term> {
    values.into_iter().flat_map(|value| value.cells).collect()
}
fn select(cell: &MemoryCell, addr: &[Term], (timestamp, value): (Value, Value)) -> (Value, Value) {
    let matches_cell = and([cell.guard.clone(), tuple_eq(addr, &cell.addr)]);
    let merge = |prev: Value, new: &Value| Value {
        ty: prev.ty,
        cells: prev
            .cells
            .into_iter()
            .zip(&new.cells)
            .map(|(previous, next)| ite(matches_cell.clone(), next.clone(), previous))
            .collect(),
    };
    (merge(timestamp, &cell.ts), merge(value, &cell.val))
}
fn unsigned(term: Term, width: usize) -> Formula {
    in_range(term, 0.into(), (BigInt::one() << width) - 1, Some(width))
}
fn bit_at(term: &Term, index: usize) -> Term {
    if let Some(value) = known(term) {
        return int(u8::from(value.bit(index as u64)));
    }
    let term = if index == 0 {
        term.clone()
    } else {
        div(term.clone(), int(BigInt::one() << index))
    };
    modulo(term, int(2))
}
fn encode_bitwise(op: &str, lhs: &Term, rhs: &Term, width: usize, signed: bool) -> Term {
    add((0..width).map(|index| {
        let lhs = nonzero(bit_at(lhs, index));
        let rhs = nonzero(bit_at(rhs, index));
        let bit = match op {
            "bit_and" | "byte_and" => and([lhs, rhs]),
            "bit_or" | "byte_or" => or([lhs, rhs]),
            _ => or([and([lhs.clone(), not(rhs.clone())]), and([not(lhs), rhs])]),
        };
        let weight = BigInt::one() << index;
        ite(
            bit,
            int(if signed && index + 1 == width {
                -weight
            } else {
                weight
            }),
            int(0),
        )
    }))
}

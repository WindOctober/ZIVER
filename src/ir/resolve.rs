//! Resolves names, evaluates constants, and checks source types.

use super::*;
use crate::dsl::ast::*;
use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use std::collections::{HashMap, HashSet};

pub(crate) fn arithmetic_type(lhs: SymType, rhs: SymType, op: Op) -> SymType {
    if matches!(op, Op::Div | Op::Mod) {
        SymType::Int
    } else if lhs == SymType::Field || rhs == SymType::Field {
        SymType::Field
    } else {
        SymType::Int
    }
}
pub(crate) fn bounds(ty: SymType, modulus: &BigInt) -> Option<(BigInt, BigInt)> {
    Some((
        0.into(),
        match ty {
            SymType::Int => return None,
            SymType::Field => modulus - 1,
            SymType::Bool => 1.into(),
            SymType::Uint(width) => (BigInt::one() << width) - 1,
        },
    ))
}
fn coerce_constant(value: BigInt, ty: SymType, modulus: &BigInt) -> Result<BigInt> {
    if ty == SymType::Field {
        return Ok(euclidean(&value, modulus).unwrap().1);
    }
    if let Some((lo, hi)) = bounds(ty, modulus) {
        ensure!(
            lo <= value && value <= hi,
            "constant {value} does not fit {ty:?}"
        );
    }
    Ok(value)
}
fn check_const_names(expr: &Expr, is_constant: &impl Fn(&str) -> bool) -> Result<()> {
    match expr {
        Expr::Name(name) => ensure!(
            is_constant(name),
            "unknown constant `{name}` (not a compile-time constant)"
        ),
        Expr::Unary(_, operand) => check_const_names(operand, is_constant)?,
        Expr::Binary(_, lhs, rhs) | Expr::Index(lhs, rhs) => {
            check_const_names(lhs, is_constant)?;
            check_const_names(rhs, is_constant)?;
        }
        Expr::Call(name, args) => {
            let arity = match name.as_str() {
                "int" | "mod_p" | "inv" | "range_u8" | "range_u16" | "range_u24" | "range_u32"
                | "u32_bytes" => 1,
                "bit_and" | "bit_or" | "bit_xor" => 2,
                "bit_extract" | "byte_and" | "byte_or" | "byte_xor" => 3,
                _ => bail!("unknown constant builtin `{name}`"),
            };
            ensure!(
                args.len() == arity,
                "builtin `{name}` expects {arity} arguments"
            );
            for arg in args {
                check_const_names(arg, is_constant)?;
            }
        }
        _ => {}
    }
    Ok(())
}
fn const_expr(
    expr: &Expr,
    modulus: &BigInt,
    lookup: &mut impl FnMut(&str) -> Result<(BigInt, SymType)>,
) -> Result<(BigInt, SymType)> {
    use Expr::*;
    let boolean = |value: bool| (BigInt::from(u8::from(value)), SymType::Bool);
    Ok(match expr {
        Int(value) => (value.clone(), SymType::Int),
        Bool(value) => boolean(*value),
        Name(name) => lookup(name)?,
        Unary(op, operand) => {
            let (operand, ty) = const_expr(operand, modulus, lookup)?;
            match op {
                crate::dsl::ast::Unary::Not => boolean(operand.is_zero()),
                crate::dsl::ast::Unary::Neg => {
                    let ty = arithmetic_type(ty, ty, Op::Sub);
                    (coerce_constant(-operand, ty, modulus)?, ty)
                }
            }
        }
        Binary(op, lhs, rhs) => {
            let (lhs, lhs_ty) = const_expr(lhs, modulus, lookup)?;
            if (*op == Op::And && lhs.is_zero()) || (*op == Op::Or && !lhs.is_zero()) {
                return Ok(boolean(!lhs.is_zero()));
            }
            let (rhs, rhs_ty) = const_expr(rhs, modulus, lookup)?;
            let ty = arithmetic_type(lhs_ty, rhs_ty, *op);
            match op {
                Op::Or | Op::And => boolean(!rhs.is_zero()),
                Op::Eq => boolean(lhs == rhs),
                Op::Ne => boolean(lhs != rhs),
                Op::Lt => boolean(lhs < rhs),
                Op::Le => boolean(lhs <= rhs),
                Op::Gt => boolean(lhs > rhs),
                Op::Ge => boolean(lhs >= rhs),
                _ => {
                    let value = match op {
                        Op::Add => lhs + rhs,
                        Op::Sub => lhs - rhs,
                        Op::Mul => lhs * rhs,
                        Op::Div | Op::Mod => {
                            let (quotient, remainder) = euclidean(&lhs, &rhs)
                                .context("division by zero in constant expression")?;
                            if *op == Op::Div { quotient } else { remainder }
                        }
                        _ => unreachable!(),
                    };
                    (coerce_constant(value, ty, modulus)?, ty)
                }
            }
        }
        Call(name, args) => {
            let args = args
                .iter()
                .map(|lhs| const_expr(lhs, modulus, lookup).map(|inverse| inverse.0))
                .collect::<Result<Vec<_>>>()?;
            match (name.as_str(), args.as_slice()) {
                ("int", [value]) => (value.clone(), SymType::Int),
                ("mod_p", [value]) => (
                    coerce_constant(value.clone(), SymType::Field, modulus)?,
                    SymType::Field,
                ),
                ("inv", [value]) => {
                    let value = coerce_constant(value.clone(), SymType::Field, modulus)?;
                    let inverse = if value.is_zero() {
                        value
                    } else {
                        value.modinv(modulus).context("noninvertible constant")?
                    };
                    (inverse, SymType::Field)
                }
                ("bit_extract", [value, index, width])
                    if index >= &0.into()
                        && index < width
                        && value >= &0.into()
                        && BigInt::from(value.bits()) <= *width =>
                {
                    let bit = index.to_u64().is_some_and(|index| value.bit(index));
                    boolean(bit)
                }
                ("bit_and", [lhs, rhs]) => (lhs & rhs, SymType::Int),
                ("bit_or", [lhs, rhs]) => (lhs | rhs, SymType::Int),
                ("bit_xor", [lhs, rhs]) => (lhs ^ rhs, SymType::Int),
                ("byte_and" | "byte_or" | "byte_xor", [output, lhs, rhs]) => boolean(
                    [output, lhs, rhs]
                        .iter()
                        .all(|value| value.to_u8().is_some())
                        && *output
                            == match name.as_str() {
                                "byte_and" => lhs & rhs,
                                "byte_or" => lhs | rhs,
                                _ => lhs ^ rhs,
                            },
                ),
                ("range_u8" | "range_u16" | "range_u24" | "range_u32", [value]) => {
                    boolean(value >= &0.into() && value.bits() <= name[7..].parse::<u64>()?)
                }
                _ => bail!("invalid constant builtin `{name}`"),
            }
        }
        Index(lhs, index) => {
            let Expr::Call(value, args) = &**lhs else {
                bail!("unsupported constant array expression");
            };
            ensure!(
                value == "u32_bytes" && args.len() == 1,
                "unsupported constant array expression"
            );
            let word = const_expr(&args[0], modulus, lookup)?
                .0
                .to_u32()
                .context("u32_bytes input out of range")?;
            let index = const_expr(index, modulus, lookup)?
                .0
                .to_usize()
                .filter(|index| *index < 4)
                .context("u32_bytes index out of range")?;
            (word.to_le_bytes()[index].into(), SymType::Uint(8))
        }
    })
}
pub(crate) fn constant(expr: &Expr, program: &Program) -> Result<BigInt> {
    check_const_names(expr, &|name| program.constants.contains_key(name))?;
    const_expr(expr, &program.field.modulus(), &mut |name| {
        Ok((
            program
                .constants
                .get(name)
                .with_context(|| format!("`{name}` is not a compile-time constant"))?
                .clone(),
            program.constant_types[name],
        ))
    })
    .map(|constant| constant.0)
}
fn scalar(ty: Type) -> Result<SymType> {
    match ty {
        Type::Scalar(ty) => Ok(ty),
        _ => bail!("expected scalar, got {ty:?}"),
    }
}
pub(crate) fn resolve_type(ty: &TypeRef, program: &Program) -> Result<Type> {
    Ok(match ty {
        TypeRef::Scalar(ty) => Type::Scalar(*ty),
        TypeRef::Array(ty, length) => Type::Array(
            *ty,
            resolve_size(
                &constant(length, program).context("array size must be constant")?,
                "array size",
            )?,
        ),
    })
}
fn resolve_size(value: &BigInt, what: &str) -> Result<usize> {
    value
        .to_usize()
        .filter(|size| *size <= isize::MAX as usize)
        .with_context(|| format!("invalid {what}: {value}"))
}
fn unique(seen: &mut HashSet<String>, name: &str) -> Result<()> {
    ensure!(
        !matches!(name, "is_first" | "is_last" | "true" | "false"),
        "reserved name `{name}`"
    );
    ensure!(
        seen.insert(name.to_owned()),
        "duplicate declaration `{name}`"
    );
    Ok(())
}
fn resolve_params(params: Params, program: &Program) -> Result<Vec<(String, Type)>> {
    let mut seen = HashSet::new();
    params
        .into_iter()
        .map(|(name, ty)| {
            unique(&mut seen, &name)?;
            Ok((name, resolve_type(&ty, program)?))
        })
        .collect()
}

pub fn resolve(items: Vec<Item>) -> Result<Program> {
    let mut fields = items.iter().filter_map(|item| {
        if let Item::Field(field) = item {
            Some(field.clone())
        } else {
            None
        }
    });
    let field = fields.next().context("missing field declaration")?;
    ensure!(fields.next().is_none(), "duplicate field declaration");
    let modulus = field.modulus();
    ensure!(modulus > 1.into(), "field modulus must exceed 1");
    if matches!(field, crate::field::FieldSpec::Custom(_)) {
        ensure!(
            crate::field::passes_prime_checks(&modulus),
            "custom field modulus is composite"
        );
    }
    let mut program = Program {
        field,
        constants: HashMap::new(),
        constant_types: HashMap::new(),
        public_tables: HashMap::new(),
        buses: HashMap::new(),
        maps: HashMap::new(),
        tables: vec![],
        boundary: None,
        verify: Verify::default(),
        row_references: false,
        interactions: false,
        generator_relations: false,
    };
    let mut names = HashSet::new();
    let mut defs = HashMap::new();
    let mut verify = false;
    for item in &items {
        match item {
            Item::Const(name, ty, expr) => {
                unique(&mut names, name)?;
                let TypeRef::Scalar(ty) = ty else {
                    bail!("constant `{name}` must have scalar type");
                };
                defs.insert(name.as_str(), (*ty, expr));
            }
            Item::Verify(props) => {
                ensure!(!verify, "duplicate verify block");
                verify = true;
                let mut seen = HashSet::new();
                for prop in props {
                    ensure!(
                        seen.insert(std::mem::discriminant(prop)),
                        "duplicate verify property {prop:?}"
                    );
                    match prop {
                        VerifyProp::Mode(value) => program.verify.mode = *value,
                        VerifyProp::Solver(value) => program.verify.solver = *value,
                        VerifyProp::Scope(value) => program.verify.scope = *value,
                        VerifyProp::Refine(value) => program.verify.refine = *value,
                        VerifyProp::RefineRows(value) => {
                            program.verify.refine_rows = resolve_size(value, "refine_rows")?
                        }
                    }
                }
            }
            _ => {}
        }
    }
    fn resolve_constant<'a>(
        name: &'a str,
        defs: &HashMap<&'a str, (SymType, &Expr)>,
        stack: &mut HashSet<String>,
        program: &mut Program,
        modulus: &BigInt,
    ) -> Result<(BigInt, SymType)> {
        if let Some(value) = program.constants.get(name) {
            return Ok((value.clone(), program.constant_types[name]));
        }
        let (ty, expr) = defs
            .get(name)
            .with_context(|| format!("unknown constant `{name}`"))?;
        ensure!(
            stack.insert(name.into()),
            "cyclic constant definition at `{name}`"
        );
        let (value, _) = const_expr(expr, modulus, &mut |name| {
            let key = defs
                .get_key_value(name)
                .with_context(|| format!("unknown constant `{name}`"))?
                .0;
            resolve_constant(key, defs, stack, program, modulus)
        })?;
        let value = coerce_constant(value, *ty, modulus)?;
        stack.remove(name);
        program.constants.insert(name.into(), value.clone());
        program.constant_types.insert(name.into(), *ty);
        Ok((value, *ty))
    }
    for (name, (_, expr)) in &defs {
        check_const_names(expr, &|key| defs.contains_key(key))
            .with_context(|| format!("constant `{name}`"))?;
        resolve_constant(name, &defs, &mut HashSet::new(), &mut program, &modulus)
            .with_context(|| format!("constant `{name}`"))?;
    }
    for item in items {
        match item {
            Item::Table(name, members) => {
                unique(&mut names, &name)?;
                program.tables.push(table(name, members, &program, false)?);
            }
            Item::Boundary(members) => {
                unique(&mut names, "boundary")?;
                program.boundary = Some(table("boundary".into(), members, &program, true)?);
            }
            Item::Bus(name, args, props) => {
                unique(&mut names, &name)?;
                ensure!(props.len() <= 1, "duplicate balance for `{name}`");
                program.buses.insert(
                    name,
                    Bus {
                        params: resolve_params(args, &program)?,
                        balance: props.first().copied().unwrap_or(Balance::Field),
                    },
                );
            }
            Item::Map(name, args, ty, props) => {
                unique(&mut names, &name)?;
                ensure!(props.len() <= 1, "duplicate init for `{name}`");
                let args = resolve_params(args, &program)?;
                ensure!(
                    args.len() == 2,
                    "map `{name}` requires timestamp and address parameters"
                );
                program.maps.insert(
                    name,
                    Map {
                        timestamp: args[0].1,
                        address: args[1].1,
                        value: resolve_type(&ty, &program)?,
                        init: props.first().copied().unwrap_or(Init::Zero),
                    },
                );
            }
            Item::Public(name, args, body) => {
                unique(&mut names, &name)?;
                let args = resolve_params(args, &program)?;
                let relation = match body {
                    PublicBody::Predicate(expr) => PublicRelation::Predicate(expr),
                    PublicBody::Rows(rows) => PublicRelation::Rows(
                        rows.into_iter()
                            .map(|entries| {
                                ensure!(
                                    entries.len() == args.len(),
                                    "public table `{name}` row has wrong arity"
                                );
                                let mut row = Vec::new();
                                for (expr, (_, ty)) in entries.iter().zip(&args) {
                                    match ty {
                                        Type::Scalar(ty) => row.push(coerce_constant(
                                            constant(expr, &program)?,
                                            *ty,
                                            &modulus,
                                        )?),
                                        Type::Array(ty, 4) => {
                                            let Expr::Call(name, args) = expr else {
                                                bail!("expected a constant array in `{name}`");
                                            };
                                            ensure!(
                                                name == "u32_bytes" && args.len() == 1,
                                                "expected `u32_bytes` array literal"
                                            );
                                            let value = constant(&args[0], &program)?
                                                .to_u32()
                                                .context("u32_bytes input out of range")?;
                                            for byte in value.to_le_bytes() {
                                                row.push(coerce_constant(
                                                    byte.into(),
                                                    *ty,
                                                    &modulus,
                                                )?);
                                            }
                                        }
                                        _ => {
                                            bail!(
                                                "unsupported constant array expression in `{name}`"
                                            )
                                        }
                                    }
                                }
                                Ok(row)
                            })
                            .collect::<Result<_>>()?,
                    ),
                    PublicBody::Functional(keys) => {
                        let mut used = HashSet::new();
                        PublicRelation::Functional(
                            keys.iter()
                                .map(|key| {
                                    unique(&mut used, key)?;
                                    args.iter()
                                        .position(|(name, _)| name == key)
                                        .with_context(|| format!("unknown key `{key}` in `{name}`"))
                                })
                                .collect::<Result<_>>()?,
                        )
                    }
                };
                program.public_tables.insert(
                    name,
                    PublicTable {
                        params: args,
                        relation,
                    },
                );
            }
            _ => {}
        }
    }
    let mut validator = Validator {
        program: &program,
        row_refs: false,
        interactions: false,
        gen_relations: false,
    };
    for (name, table) in &program.public_tables {
        if let PublicRelation::Predicate(expr) = &table.relation {
            scalar(validator.expr(expr, &table.params.iter().cloned().collect(), None)?)
                .with_context(|| format!("public predicate `{name}`"))?;
        }
    }
    for table in program.tables() {
        let env = table
            .columns
            .iter()
            .map(|column| (column.name.clone(), column.ty))
            .collect::<Env>();
        if let Some(expr) = &table.observe_when {
            validator
                .expr(expr, &env, None)
                .and_then(scalar)
                .with_context(|| format!("{} observe_when", table.name))?;
        }
        validator
            .block(&table.generator, env.clone(), table, true)
            .with_context(|| format!("{} generator", table.name))?;
        validator
            .block(&table.constraints, env, table, false)
            .with_context(|| format!("{} constraints", table.name))?;
    }
    (
        program.row_references,
        program.interactions,
        program.generator_relations,
    ) = (
        validator.row_refs,
        validator.interactions,
        validator.gen_relations,
    );
    Ok(program)
}

type Env = HashMap<String, Type>;
fn table(name: String, members: Vec<Member>, program: &Program, boundary: bool) -> Result<Table> {
    let (mut rows, mut observe_when, mut generator, mut constraints) = (None, None, None, None);
    let mut columns = Vec::new();
    let mut seen = HashSet::new();
    for member in members {
        match member {
            Member::Rows(count) => ensure!(
                rows.replace(resolve_size(&count, "row count")?).is_none(),
                "duplicate rows in `{name}`"
            ),
            Member::ObserveWhen(expr) => ensure!(
                observe_when.replace(expr).is_none(),
                "duplicate observe_when in `{name}`"
            ),
            Member::Gen(body) => ensure!(
                generator.replace(body).is_none(),
                "duplicate generator in `{name}`"
            ),
            Member::Constraints(body) => ensure!(
                constraints.replace(body).is_none(),
                "duplicate constraints in `{name}`"
            ),
            Member::Column(role, name, ty) => {
                unique(&mut seen, &name)?;
                columns.push(Column {
                    name,
                    role,
                    ty: resolve_type(&ty, program)?,
                });
            }
        }
    }
    Ok(Table {
        name,
        rows: if boundary {
            1
        } else {
            rows.unwrap_or(program.verify.refine_rows)
        },
        columns,
        observe_when,
        generator: generator.unwrap_or_default(),
        constraints: constraints.unwrap_or_default(),
    })
}
struct Validator<'a> {
    program: &'a Program,
    row_refs: bool,
    interactions: bool,
    gen_relations: bool,
}
fn compatible(lhs: Type, rhs: Type) -> Result<()> {
    ensure!(
        matches!((lhs, rhs), (Type::Scalar(_), Type::Scalar(_)))
            || matches!((lhs,rhs),(Type::Array(_,lhs_len),Type::Array(_,rhs_len)) if lhs_len==rhs_len),
        "incompatible types {lhs:?} and {rhs:?}"
    );
    Ok(())
}
fn column_reference(expr: &Expr) -> Option<(&str, Option<&Expr>)> {
    match expr {
        Expr::Name(name) => Some((name, None)),
        Expr::Index(array, index) => {
            if let Expr::Name(name) = &**array {
                Some((name, Some(index)))
            } else {
                None
            }
        }
        _ => None,
    }
}
impl Validator<'_> {
    fn expr(&mut self, expr: &Expr, env: &Env, table: Option<&Table>) -> Result<Type> {
        let scalar_type = Type::Scalar;
        Ok(match expr {
            Expr::Int(_) => scalar_type(SymType::Int),
            Expr::Bool(_) => scalar_type(SymType::Bool),
            Expr::Name(name) if matches!(name.as_str(), "is_first" | "is_last") => {
                ensure!(table.is_some(), "`{name}` requires lhs row");
                self.row_refs = true;
                scalar_type(SymType::Bool)
            }
            Expr::Name(name) => env
                .get(name)
                .copied()
                .or_else(|| {
                    self.program
                        .constant_types
                        .get(name)
                        .map(|ty| scalar_type(*ty))
                })
                .with_context(|| format!("unknown variable `{name}`"))?,
            Expr::Index(lhs, index) => {
                scalar(self.expr(index, env, table)?)?;
                match self.expr(lhs, env, table)? {
                    Type::Array(ty, _) => scalar_type(ty),
                    _ => bail!("indexing lhs scalar"),
                }
            }
            Expr::Unary(op, expr) => {
                let ty = scalar(self.expr(expr, env, table)?)?;
                scalar_type(if *op == Unary::Not {
                    SymType::Bool
                } else {
                    arithmetic_type(ty, ty, Op::Sub)
                })
            }
            Expr::Binary(op, lhs, rhs) => {
                let lhs = self.expr(lhs, env, table)?;
                let rhs = self.expr(rhs, env, table)?;
                if matches!(op, Op::Eq | Op::Ne) {
                    compatible(lhs, rhs)?;
                    scalar_type(SymType::Bool)
                } else {
                    let (lhs, rhs) = (scalar(lhs)?, scalar(rhs)?);
                    scalar_type(
                        if matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod) {
                            arithmetic_type(lhs, rhs, *op)
                        } else {
                            SymType::Bool
                        },
                    )
                }
            }
            Expr::Call(name, args) if matches!(name.as_str(), "prev" | "next") => {
                self.row_refs = true;
                let table = table.context("relative row reference outside logical table")?;
                let [expr] = args.as_slice() else {
                    bail!("`{name}` expects one column");
                };
                let (column, index) = column_reference(expr)
                    .context("prev/next requires lhs column or indexed column")?;
                let ty = table
                    .columns
                    .iter()
                    .find(|entry| entry.name == column)
                    .with_context(|| format!("unknown column `{column}`"))?
                    .ty;
                if let Some(index) = index {
                    scalar(self.expr(index, env, Some(table))?)?;
                    match ty {
                        Type::Array(ty, _) => scalar_type(ty),
                        _ => bail!("indexing scalar column `{column}`"),
                    }
                } else {
                    ty
                }
            }
            Expr::Call(name, args) => {
                let (arity, ty) = match name.as_str() {
                    "int" => (1, scalar_type(SymType::Int)),
                    "inv" | "mod_p" => (1, scalar_type(SymType::Field)),
                    "range_u8" | "range_u16" | "range_u24" | "range_u32" => {
                        (1, scalar_type(SymType::Bool))
                    }
                    "byte_and" | "byte_or" | "byte_xor" | "bit_extract" => {
                        (3, scalar_type(SymType::Bool))
                    }
                    "bit_and" | "bit_or" | "bit_xor" => (2, scalar_type(SymType::Int)),
                    "u32_bytes" => (1, Type::Array(SymType::Uint(8), 4)),
                    _ => bail!("unknown builtin `{name}`"),
                };
                ensure!(
                    args.len() == arity,
                    "builtin `{name}` expects {arity} arguments"
                );
                for expr in args {
                    scalar(self.expr(expr, env, table)?)?;
                }
                ty
            }
        })
    }
    fn block(&mut self, block: &Block, mut env: Env, table: &Table, generator: bool) -> Result<()> {
        use Stmt::*;
        let declare = |env: &mut Env, name: &str, ty| -> Result<()> {
            ensure!(
                !matches!(name, "is_first" | "is_last" | "true" | "false")
                    && !env.contains_key(name),
                "duplicate or reserved variable `{name}`"
            );
            env.insert(name.into(), ty);
            Ok(())
        };
        for stmt in block {
            let old_refs = self.row_refs;
            self.row_refs = false;
            match stmt {
                Let(name, annotation, expr) => {
                    let lhs = self.expr(expr, &env, Some(table))?;
                    let rhs = annotation
                        .as_ref()
                        .map(|annotation| {
                            if let TypeRef::Array(_, name) = annotation {
                                check_const_names(name, &|name| {
                                    !env.contains_key(name)
                                        && self.program.constants.contains_key(name)
                                })
                                .context("array size must be constant")?;
                            }
                            resolve_type(annotation, self.program)
                        })
                        .transpose()?
                        .unwrap_or(lhs);
                    compatible(lhs, rhs)?;
                    declare(&mut env, name, rhs)?;
                }
                MapRead(timestamp, value, name, address) => {
                    ensure!(generator, "map read is only allowed in generator");
                    let map = self
                        .program
                        .maps
                        .get(name)
                        .with_context(|| format!("unknown map `{name}`"))?;
                    compatible(self.expr(address, &env, Some(table))?, map.address)?;
                    declare(&mut env, timestamp, map.timestamp)?;
                    declare(&mut env, value, map.value)?;
                }
                MapWrite(name, address, timestamp, value) => {
                    ensure!(generator, "map write is only allowed in generator");
                    let map = self
                        .program
                        .maps
                        .get(name)
                        .with_context(|| format!("unknown map `{name}`"))?;
                    for (expr, ty) in [
                        (address, map.address),
                        (timestamp, map.timestamp),
                        (value, map.value),
                    ] {
                        compatible(self.expr(expr, &env, Some(table))?, ty)?;
                    }
                }
                Assign(name, index, expr) => {
                    let mut ty = *env
                        .get(name)
                        .with_context(|| format!("unknown assignment target `{name}`"))?;
                    if let Some(column) = table.columns.iter().find(|column| column.name == *name) {
                        ensure!(
                            generator && column.role != Role::Pub,
                            "cannot assign column `{name}` here"
                        );
                    }
                    if let Some(index) = index {
                        scalar(self.expr(index, &env, Some(table))?)?;
                        ty = match ty {
                            Type::Array(element, _) => Type::Scalar(element),
                            _ => bail!("indexing scalar `{name}`"),
                        };
                    }
                    compatible(ty, self.expr(expr, &env, Some(table))?)?;
                }
                If(expr, then_block, else_block) => {
                    scalar(self.expr(expr, &env, Some(table))?)?;
                    self.block(then_block, env.clone(), table, generator)?;
                    self.block(else_block, env.clone(), table, generator)?;
                }
                When(expr, then_block) => {
                    scalar(self.expr(expr, &env, Some(table))?)?;
                    self.block(then_block, env.clone(), table, generator)?;
                }
                For(name, lo, hi, body) => {
                    for expr in [lo, hi] {
                        check_const_names(expr, &|name| {
                            !env.contains_key(name) && self.program.constants.contains_key(name)
                        })
                        .context("for bounds must be compile-time constants")?;
                        constant(expr, self.program)
                            .context("for bounds must be compile-time constants")?;
                    }
                    let mut nested = env.clone();
                    declare(&mut nested, name, Type::Scalar(SymType::Int))?;
                    self.block(body, nested, table, generator)?;
                }
                Assert(expr) | AssertBool(expr) | Assume(expr) => {
                    scalar(self.expr(expr, &env, Some(table))?)?;
                }
                AssertRange(expr, range) => {
                    scalar(self.expr(expr, &env, Some(table))?)?;
                    if let RangeSpec::Bounds(lhs, rhs) = range {
                        scalar(self.expr(lhs, &env, Some(table))?)?;
                        scalar(self.expr(rhs, &env, Some(table))?)?;
                    }
                }
                Reject => {}
                Lookup(name, args) => {
                    ensure!(!generator, "lookup is only allowed in constraints");
                    let types = if let Some(public_table) = self.program.public_tables.get(name) {
                        self.interactions |=
                            matches!(public_table.relation, PublicRelation::Functional(_))
                                && self.program.tables().any(|table| table.rows > 1);
                        public_table
                            .params
                            .iter()
                            .map(|param| param.1)
                            .collect::<Vec<_>>()
                    } else {
                        self.interactions = true;
                        self.program
                            .tables
                            .iter()
                            .find(|table| table.name == *name)
                            .with_context(|| format!("unknown lookup table `{name}`"))?
                            .columns
                            .iter()
                            .map(|column| column.ty)
                            .collect()
                    };
                    self.check_args(name, args, &types, &env, table)?;
                }
                Emit(_, name, args, weight) => {
                    ensure!(!generator, "bus emissions are only allowed in constraints");
                    self.interactions = true;
                    let bus = self
                        .program
                        .buses
                        .get(name)
                        .with_context(|| format!("unknown bus `{name}`"))?;
                    self.check_args(
                        name,
                        args,
                        &bus.params.iter().map(|param| param.1).collect::<Vec<_>>(),
                        &env,
                        table,
                    )?;
                    scalar(self.expr(weight, &env, Some(table))?)?;
                }
            }
            self.gen_relations |= generator && self.row_refs;
            self.row_refs |= old_refs;
        }
        Ok(())
    }
    fn check_args(
        &mut self,
        name: &str,
        args: &[Expr],
        types: &[Type],
        env: &Env,
        table: &Table,
    ) -> Result<()> {
        ensure!(
            args.len() == types.len(),
            "arity mismatch for `{name}`: expected {}, got {}",
            types.len(),
            args.len()
        );
        for (arg, ty) in args.iter().zip(types) {
            compatible(self.expr(arg, env, Some(table))?, *ty)?;
        }
        Ok(())
    }
}

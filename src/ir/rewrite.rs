//! Substitutes symbolic variables and collects free variables in expression DAGs.

use super::*;
use num_bigint::BigInt;
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    rc::Rc,
};

/// Memoized substitution over shared expression DAGs.
/// Source `Rc`s are kept alive in the cache so pointer keys cannot be reused.
#[derive(Default)]
pub struct Rewrite {
    pub default_zero: bool,
    pub replacements: HashMap<String, Term>,
    guarded: HashMap<String, (Formula, Term)>,
    terms: HashMap<*const SymExpr, (Term, Term)>,
    predicates: HashMap<*const BoolExpr, (Formula, Formula)>,
}
impl Rewrite {
    /// Call only after retaining the rewritten unconditional equation. Later
    /// reads `ite(g, v, old)` may use `new` if `v = ite(g, new, default)`.
    pub(crate) fn record_guarded_definition(&mut self, fact: &Formula) {
        if let BoolExpr::Eq(a, b) = &**fact {
            for (var, rhs) in [(a, b), (b, a)] {
                if let (SymExpr::Var(name, _), SymExpr::Ite(g, new, _)) = (&**var, &**rhs) {
                    self.guarded.insert(name.clone(), (g.clone(), new.clone()));
                }
            }
        }
    }
    pub fn assume(&mut self, guard: &Formula, value: bool) {
        if let BoolExpr::Not(inner) = &**guard {
            self.assume(inner, !value);
        }
        self.predicates
            .insert(Rc::as_ptr(guard), (guard.clone(), boolean(value)));
    }
    pub fn expr(&mut self, term: &Term) -> Term {
        let key = Rc::as_ptr(term);
        if let Some((_, rewritten)) = self.terms.get(&key) {
            return rewritten.clone();
        }
        use SymExpr::*;
        let rewritten = match &**term {
            Const(_) => term.clone(),
            Var(name, _) => self.replacements.get(name).cloned().unwrap_or_else(|| {
                if self.default_zero {
                    int(0)
                } else {
                    term.clone()
                }
            }),
            Neg(operand) => neg(self.expr(operand)),
            Add(operands) => add(operands.iter().map(|operand| self.expr(operand))),
            Sub(lhs, rhs) => sub(self.expr(lhs), self.expr(rhs)),
            Mul(factors) => mul(factors.iter().map(|factor| self.expr(factor))),
            Div(lhs, rhs) => div(self.expr(lhs), self.expr(rhs)),
            Mod(lhs, rhs) => modulo(self.expr(lhs), self.expr(rhs)),
            Ite(cond, then_term, else_term) => {
                let c = self.pred(cond);
                match truth(&c) {
                    Some(true) => self.expr(then_term),
                    Some(false) => self.expr(else_term),
                    None => {
                        let new = if let Var(name, _) = &**then_term
                            && let Some((g, v)) = self.guarded.get(name)
                            && Rc::ptr_eq(&c, g)
                        {
                            v.clone()
                        } else {
                            self.expr(then_term)
                        };
                        ite(c, new, self.expr(else_term))
                    }
                }
            }
            Bitwise(op, lhs, rhs) => bitwise_int(*op, self.expr(lhs), self.expr(rhs)),
            Pow2(exp) => pow2(self.expr(exp)),
        };
        self.terms.insert(key, (term.clone(), rewritten.clone()));
        rewritten
    }
    pub fn pred(&mut self, formula: &Formula) -> Formula {
        let key = Rc::as_ptr(formula);
        if let Some((_, rewritten)) = self.predicates.get(&key) {
            return rewritten.clone();
        }
        use BoolExpr::*;
        let rewritten = match &**formula {
            Bool(_) => formula.clone(),
            Not(inner) => not(self.pred(inner)),
            And(parts) => and(parts.iter().map(|part| self.pred(part))),
            Or(parts) => or(parts.iter().map(|part| self.pred(part))),
            Implies(lhs, rhs) => implies(self.pred(lhs), self.pred(rhs)),
            Eq(lhs, rhs) => eq(self.expr(lhs), self.expr(rhs)),
            Ne(lhs, rhs) => ne(self.expr(lhs), self.expr(rhs)),
            Lt(lhs, rhs) => lt(self.expr(lhs), self.expr(rhs)),
            Le(lhs, rhs) => le(self.expr(lhs), self.expr(rhs)),
            Gt(lhs, rhs) => gt(self.expr(lhs), self.expr(rhs)),
            Ge(lhs, rhs) => ge(self.expr(lhs), self.expr(rhs)),
            ModZero(term, modulus) => mod_zero(self.expr(term), modulus.clone()),
            Range {
                value,
                min,
                max,
                bits,
            } => in_range(self.expr(value), min.clone(), max.clone(), *bits),
        };
        self.predicates
            .insert(key, (formula.clone(), rewritten.clone()));
        rewritten
    }
}

/// Decide the cheap UNSAT cases of equality propagation without substituting
/// large definitions into the solver input. Only positive conjuncts are
/// hypotheses. The original query and observations are untouched on fallback.
pub(crate) fn contradicts_definitions(formula: &Formula, modulus: Option<&BigInt>) -> bool {
    fn conjuncts<'a>(
        f: &'a Formula,
        seen: &mut HashSet<*const BoolExpr>,
        out: &mut Vec<&'a Formula>,
    ) {
        if seen.insert(Rc::as_ptr(f)) {
            match &**f {
                BoolExpr::And(parts) => parts.iter().for_each(|f| conjuncts(f, seen, out)),
                _ => out.push(f),
            }
        }
    }
    let mut parts = Vec::new();
    conjuncts(formula, &mut HashSet::new(), &mut parts);
    let mut pass = Congruence {
        modulus,
        ..Congruence::default()
    };
    for part in &parts {
        if let BoolExpr::Eq(a, b) = &***part {
            // Prefer a definition over an alias. One equation per variable
            // suffices; any unused equations remain asserted in the query.
            for (left, right) in [(a, b), (b, a)] {
                if let SymExpr::Var(name, _) = &**left
                    && pass.definitions.get(name.as_str()).is_none_or(|old| {
                        matches!(&***old, SymExpr::Var(..)) && !matches!(&**right, SymExpr::Var(..))
                    })
                {
                    pass.definitions.insert(name, right);
                    break;
                }
            }
        }
    }
    parts.into_iter().rev().any(|part| {
        let id = pass.pred(part);
        pass.nodes[id].as_ref() == &Node::Truth(false)
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Head {
    Neg,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Ite,
    Bitwise(BitOp),
    Pow2,
    Not,
    And,
    Or,
    Implies,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

type Id = usize;
#[derive(PartialEq, Eq, Hash)]
enum Node<'a> {
    Constant(&'a BigInt),
    Variable(&'a str, SymType),
    Truth(bool),
    App(Head, Vec<Id>),
    ModZero(Id, &'a BigInt),
    Range(Id, &'a BigInt, &'a BigInt),
}

#[derive(Default)]
struct Congruence<'a> {
    modulus: Option<&'a BigInt>,
    definitions: HashMap<&'a str, &'a Term>,
    expanding: HashSet<&'a str>,
    interned: HashMap<Rc<Node<'a>>, Id>,
    nodes: Vec<Rc<Node<'a>>>,
    terms: HashMap<(*const SymExpr, bool), Id>,
    preds: HashMap<*const BoolExpr, Id>,
}

impl<'a> Congruence<'a> {
    fn intern(&mut self, node: Node<'a>) -> Id {
        if let Some(&id) = self.interned.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        let node = Rc::new(node);
        self.nodes.push(node.clone());
        self.interned.insert(node, id);
        id
    }

    fn app(&mut self, head: Head, mut args: Vec<Id>) -> Id {
        static ZERO: std::sync::LazyLock<BigInt> = std::sync::LazyLock::new(|| 0.into());
        if head == Head::Sub && args[0] == args[1] {
            return self.intern(Node::Constant(&ZERO));
        }
        if head == Head::Mod
            && matches!(&*self.nodes[args[0]], Node::Constant(x) if *x==&*ZERO)
            && matches!(&*self.nodes[args[1]],Node::Constant(y) if *y!=&*ZERO)
        {
            return args[0];
        }
        if matches!(head, Head::Add | Head::Mul) {
            // Sort and flatten small associative nodes, but never expand a
            // repeated-squaring DAG into exponentially many factors.
            const MAX_FLAT: usize = 64;
            let mut flat = Vec::new();
            for &arg in &args {
                match &*self.nodes[arg] {
                    Node::App(inner, xs) if *inner == head => flat.extend(xs),
                    _ => flat.push(arg),
                }
                if flat.len() > MAX_FLAT {
                    break;
                }
            }
            if flat.len() <= MAX_FLAT {
                args = flat;
            }
            args.sort_unstable();
        }
        self.intern(Node::App(head, args))
    }

    fn term(&mut self, term: &'a Term, residue: bool) -> Id {
        let key = (Rc::as_ptr(term), residue);
        if let Some(&id) = self.terms.get(&key) {
            return id;
        }
        use SymExpr::*;
        let id = match &**term {
            Const(n) => self.intern(Node::Constant(n)),
            Var(name, ty) => {
                if let Some(&rhs) = self.definitions.get(name.as_str())
                    && self.expanding.insert(name)
                {
                    let id = self.term(rhs, residue);
                    self.expanding.remove(name.as_str());
                    id
                } else {
                    // Leave a symbolic anchor in cyclic definitions. Do not
                    // cache it as the expansion of this variable.
                    return self.intern(Node::Variable(name, *ty));
                }
            }
            Neg(x) => {
                let x = self.term(x, residue);
                self.app(Head::Neg, vec![x])
            }
            Add(xs) | Mul(xs) => {
                let args = xs.iter().map(|x| self.term(x, residue)).collect();
                let head = if matches!(&**term, Add(_)) {
                    Head::Add
                } else {
                    Head::Mul
                };
                self.app(head, args)
            }
            Sub(a, b) => self.binary_term(Head::Sub, a, b, residue),
            Div(a, b) => self.binary_term(Head::Div, a, b, false),
            Mod(a, b) if self.modulus.is_some() && known(b) == self.modulus => {
                // Nested reductions can be ignored only in the same modulus'
                // polynomial context, never through division, ITE tests, etc.
                if residue {
                    self.term(a, true)
                } else {
                    let a = self.term(a, true);
                    let b = self.term(b, false);
                    self.app(Head::Mod, vec![a, b])
                }
            }
            Mod(a, b) => self.binary_term(Head::Mod, a, b, false),
            Bitwise(op, a, b) => self.binary_term(Head::Bitwise(*op), a, b, false),
            Pow2(x) => {
                let x = self.term(x, false);
                self.app(Head::Pow2, vec![x])
            }
            Ite(test, yes, no) => {
                let test = self.pred(test);
                match &*self.nodes[test] {
                    Node::Truth(true) => self.term(yes, residue),
                    Node::Truth(false) => self.term(no, residue),
                    _ => {
                        let yes = self.term(yes, false);
                        let no = self.term(no, false);
                        if yes == no {
                            yes
                        } else {
                            self.app(Head::Ite, vec![test, yes, no])
                        }
                    }
                }
            }
        };
        self.terms.insert(key, id);
        id
    }

    fn binary_term(&mut self, head: Head, a: &'a Term, b: &'a Term, residue: bool) -> Id {
        let args = vec![self.term(a, residue), self.term(b, residue)];
        self.app(head, args)
    }

    fn pred(&mut self, f: &'a Formula) -> Id {
        let key = Rc::as_ptr(f);
        if let Some(&id) = self.preds.get(&key) {
            return id;
        }
        use BoolExpr::*;
        let id = match &**f {
            Bool(b) => self.intern(Node::Truth(*b)),
            Not(x) => {
                let x = self.pred(x);
                match &*self.nodes[x] {
                    Node::Truth(b) => self.intern(Node::Truth(!b)),
                    _ => self.app(Head::Not, vec![x]),
                }
            }
            And(xs) | Or(xs) => {
                let conjunction = matches!(&**f, And(_));
                let mut args = vec![];
                for x in xs {
                    let id = self.pred(x);
                    if let Node::Truth(value) = *self.nodes[id] {
                        if value != conjunction {
                            return id;
                        }
                    } else {
                        args.push(id);
                    }
                }
                match args.len() {
                    0 => self.intern(Node::Truth(conjunction)),
                    1 => args[0],
                    _ => self.app(if conjunction { Head::And } else { Head::Or }, args),
                }
            }
            Implies(a, b) => {
                let (a, b) = (self.pred(a), self.pred(b));
                match (&*self.nodes[a], &*self.nodes[b]) {
                    (Node::Truth(false), _) | (_, Node::Truth(true)) => {
                        self.intern(Node::Truth(true))
                    }
                    (Node::Truth(true), _) => b,
                    _ => self.app(Head::Implies, vec![a, b]),
                }
            }
            Range {
                value, min, max, ..
            } => {
                let id = self.term(value, false);
                match &*self.nodes[id] {
                    Node::Constant(value) => {
                        self.intern(Node::Truth(min <= *value && *value <= max))
                    }
                    _ => self.intern(Node::Range(id, min, max)),
                }
            }
            Eq(a, b) => self.compare(Head::Eq, a, b),
            Ne(a, b) => self.compare(Head::Ne, a, b),
            Lt(a, b) => self.compare(Head::Lt, a, b),
            Le(a, b) => self.compare(Head::Le, a, b),
            Gt(a, b) => self.compare(Head::Gt, a, b),
            Ge(a, b) => self.compare(Head::Ge, a, b),
            ModZero(term, modulus) => {
                let id = self.term(term, self.modulus == Some(modulus));
                self.intern(Node::ModZero(id, modulus))
            }
        };
        self.preds.insert(key, id);
        id
    }

    fn compare(&mut self, head: Head, a: &'a Term, b: &'a Term) -> Id {
        let (a, b) = (self.term(a, false), self.term(b, false));
        let order = if a == b {
            Some(std::cmp::Ordering::Equal)
        } else if let (Node::Constant(a), Node::Constant(b)) = (&*self.nodes[a], &*self.nodes[b]) {
            Some(a.cmp(b))
        } else {
            None
        };
        if let Some(order) = order {
            self.intern(Node::Truth(match head {
                Head::Eq => order.is_eq(),
                Head::Ne => order.is_ne(),
                Head::Lt => order.is_lt(),
                Head::Le => order.is_le(),
                Head::Gt => order.is_gt(),
                Head::Ge => order.is_ge(),
                _ => unreachable!(),
            }))
        } else {
            self.app(head, vec![a, b])
        }
    }
}

pub fn variables(formula: &Formula) -> BTreeMap<String, Term> {
    let mut vars = Vars::default();
    vars.pred(formula);
    vars.names
}
pub(crate) fn controls(f: &Formula) -> (BTreeMap<String, Term>, Option<Term>) {
    let mut v = Vars::default();
    v.pred(f);
    (v.names, v.divisor)
}
pub fn free_vars(formula: &Formula) -> HashSet<String> {
    variables(formula).into_keys().collect()
}
pub fn term_vars(term: &Term) -> HashSet<String> {
    term_variables(term).into_keys().collect()
}
pub(crate) fn term_variables(term: &Term) -> BTreeMap<String, Term> {
    let mut vars = Vars::default();
    vars.expr(term);
    vars.names
}
#[derive(Default)]
struct Vars {
    divisor: Option<Term>,
    names: BTreeMap<String, Term>,
    terms: HashSet<*const SymExpr>,
    preds: HashSet<*const BoolExpr>,
}
impl Vars {
    fn expr(&mut self, term: &Term) {
        if !self.terms.insert(Rc::as_ptr(term)) {
            return;
        }
        use SymExpr::*;
        if self.divisor.is_none()
            && let Div(_, d) | Mod(_, d) = &**term
            && known(d).is_none()
        {
            self.divisor = Some(d.clone())
        }
        match &**term {
            Const(_) => {}
            Var(name, _) => {
                self.names.insert(name.clone(), term.clone());
            }
            Neg(operand) | Pow2(operand) => self.expr(operand),
            Add(operands) | Mul(operands) => operands.iter().for_each(|op| self.expr(op)),
            Sub(lhs, rhs) | Div(lhs, rhs) | Mod(lhs, rhs) | Bitwise(_, lhs, rhs) => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Ite(cond, then_term, else_term) => {
                self.pred(cond);
                self.expr(then_term);
                self.expr(else_term);
            }
        }
    }
    fn pred(&mut self, formula: &Formula) {
        if !self.preds.insert(Rc::as_ptr(formula)) {
            return;
        }
        use BoolExpr::*;
        match &**formula {
            Bool(_) => {}
            Not(inner) => self.pred(inner),
            And(parts) | Or(parts) => parts.iter().for_each(|part| self.pred(part)),
            Implies(lhs, rhs) => {
                self.pred(lhs);
                self.pred(rhs);
            }
            Eq(lhs, rhs)
            | Ne(lhs, rhs)
            | Lt(lhs, rhs)
            | Le(lhs, rhs)
            | Gt(lhs, rhs)
            | Ge(lhs, rhs) => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Range { value, .. } | ModZero(value, _) => self.expr(value),
        }
    }
}

/// Structural keys without any query hypotheses or residue assumptions.
#[derive(Default)]
pub(crate) struct TermKeys<'a>(Congruence<'a>);
impl<'a> TermKeys<'a> {
    pub(crate) fn key(&mut self, term: &'a Term) -> usize {
        self.0.term(term, false)
    }
}

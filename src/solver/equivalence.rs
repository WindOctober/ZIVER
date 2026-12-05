use super::*;
use num_bigint::BigInt;

fn holds(f: &Formula, assignment: &[(&str, i32)]) -> bool {
    let mut sub = rewrite::Rewrite::default();
    sub.replacements
        .extend(assignment.iter().map(|&(n, v)| (n.into(), int(v))));
    truth(&sub.pred(f)).unwrap()
}

#[test]
fn elimination_with_types_radix_units_and_cycles() {
    let p = BigInt::from(7);
    let x = var("x", SymType::Field);
    let q = var("q", SymType::Bool);
    let r = var("r", SymType::Field);
    let pack = add([mul([q.clone(), int(3)]), r.clone()]);
    for f in [
        and([
            eq(x.clone(), pack.clone()),
            in_range(r.clone(), 0.into(), 2.into(), None),
        ]),
        eq(
            modulo(sub(mul([int(3), r.clone()]), x.clone()), int(7)),
            int(0),
        ),
        and([
            eq(q.clone(), r.clone()),
            eq(r.clone(), add([q.clone(), x.clone()])),
        ]),
        and([eq(q.clone(), x.clone()), not(eq(q.clone(), r.clone()))]),
        not(and([eq(x.clone(), pack.clone()), eq(r.clone(), int(0))])),
    ] {
        let reduced = reduce::reduce(&f, &p);
        let domain = rewrite::variables(&f);
        let restored = and(std::iter::once(reduced.formula).chain(
            reduced
                .bindings
                .into_iter()
                .map(|(n, v)| eq(domain[&n].clone(), v)),
        ));
        for i in 0..7 {
            for j in 0..2 {
                for k in 0..7 {
                    let a = [("x", i), ("q", j), ("r", k)];
                    assert_eq!(holds(&f, &a), holds(&restored, &a), "{a:?}: {f:?}")
                }
            }
        }
    }
}

#[test]
fn exhaustive_partitions_preserve_padding_and_failure() {
    let vars = ["a_pub", "b_pub", "c_pub"].map(|n| var(n, SymType::Bool));
    let bad = not(and([
        eq(vars[0].clone(), vars[1].clone()),
        eq(vars[0].clone(), vars[2].clone()),
    ]));
    for p in [2, 7] {
        let f = and([eq(modulo(add(vars.clone()), int(p)), int(1)), bad.clone()]);
        let choices = cases::controls(&f, &p.into());
        let goals = plan::cases(&f);
        let split = and([or(choices), or(goals)]);
        for k in 0..8 {
            let a = [
                ("a_pub", k & 1),
                ("b_pub", (k >> 1) & 1),
                ("c_pub", (k >> 2) & 1),
            ];
            assert_eq!(holds(&f, &a), holds(&split, &a));
        }
    }
}

#[test]
fn bounded_words_match_integer_evaluation() {
    let p = BigInt::from(7);
    let x = var("x", SymType::Uint(2));
    let y = var("y", SymType::Uint(2));
    let n = sub(mul([x.clone(), y.clone()]), int(5));
    let d = add([int(1), y.clone()]);
    let mask = bitwise_int(BitOp::Xor, x.clone(), y.clone());
    let terms = [
        div(n.clone(), d.clone()),
        modulo(n.clone(), d),
        div(n.clone(), int(2)),
        modulo(n.clone(), int(7)),
        pow2(x.clone()),
        mask,
        n,
    ];
    // Require an output different from the mathematical value for some input.
    let mut errors = vec![];
    for i in 0..4 {
        for j in 0..4 {
            let mut sub = rewrite::Rewrite::default();
            sub.replacements
                .extend([("x".into(), int(i)), ("y".into(), int(j))]);
            let diff = or(terms.iter().map(|t| ne(t.clone(), sub.expr(t))));
            errors.push(and([eq(x.clone(), int(i)), eq(y.clone(), int(j)), diff]));
        }
    }
    assert_eq!(word::solve(&or(errors), &p, 5000), Some(SmtVerdict::Unsat));
    let negative = var("z", SymType::Int);
    let f = and([
        in_range(negative.clone(), (-2).into(), 2.into(), None),
        eq(mul([negative.clone(), negative.clone()]), int(4)),
        lt(negative.clone(), int(0)),
    ]);
    let Some(SmtVerdict::Sat(m)) = word::solve(&f, &p, 5000) else {
        panic!("expected negative model")
    };
    assert_eq!(m["z"], "-2");
    assert!(word::solve(&eq(negative, int(1)), &p, 5000).is_none());
}

#[test]
fn undefined_diagnostic_does_not_hide_projection_cells() {
    let mut model = BTreeMap::from([("x".to_owned(), "3".to_owned())]);
    let obs = [
        ("undefined".to_owned(), div(int(4), int(0))),
        ("unused".to_owned(), var("unused", SymType::Field)),
        ("cell".to_owned(), var("x", SymType::Field)),
    ];
    assert!(!model::complete(&mut model, &Default::default(), &obs));
    assert!(!model.contains_key("undefined"));
    assert_eq!(model["unused"], "0");
    assert_eq!(model["cell"], "3");
}

#[test]
fn one_hot_partitions_match_literal_cardinality() {
    let vars = ["a_pub", "b_pub", "c_pub"].map(|n| var(n, SymType::Bool));
    let sum = add(vars.clone());
    for (f, count) in [
        (eq(sum.clone(), int(1)), 3),
        (eq(int(0), sum.clone()), 1),
        (in_range(sum, 0.into(), 1.into(), None), 4),
    ] {
        let choices = cases::controls(&f, &7.into());
        assert_eq!(choices.len(), count);
        for mask in 0..8 {
            let a = [
                ("a_pub", mask & 1),
                ("b_pub", mask >> 1 & 1),
                ("c_pub", mask >> 2),
            ];
            assert_eq!(
                choices.iter().filter(|c| holds(c, &a)).count(),
                usize::from(holds(&f, &a))
            );
        }
    }
}

#[test]
fn true_leaf_restores_branch_and_root_bindings() {
    let x = var("x", SymType::Int);
    let y = var("y", SymType::Int);
    let f = and([
        eq(y.clone(), add([x.clone(), int(1)])),
        or([eq(x.clone(), int(4)), eq(x.clone(), int(8))]),
    ]);
    let settings = Settings {
        backend: Solver::Z3Nia,
        mod_opt: true,
        timeout_ms: 5000,
    };
    let obs = [("sum".into(), add([x, y]))];
    let SmtVerdict::Sat(m) = plan::solve(&f, &FieldSpec::M31, settings, &obs) else {
        panic!("expected a completed literal-true leaf");
    };
    assert!(matches!(
        (m["x"].as_str(), m["y"].as_str(), m["sum"].as_str()),
        ("4", "5", "9") | ("8", "9", "17")
    ));
}

#[test]
fn nia_refines_mod_zero_and_preserves_zero_budget_dumps() {
    let x = var("x", SymType::Int);
    let p = BigInt::from(7);
    let f = and([
        in_range(x.clone(), (-8).into(), (-6).into(), None),
        mod_zero(x, p.clone()),
    ]);
    let timeout = SmtVerdict::Unknown("timeout (0 ms budget)".into());
    assert_eq!(z3_nia::solve(&f, &p, true, 0, &[], None), timeout);
    let path =
        std::env::temp_dir().join(format!("ziver-refined-modzero-{}.smt2", std::process::id()));
    assert_eq!(z3_nia::solve(&f, &p, true, 0, &[], Some(&path)), timeout);
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(
        text.contains("(check-sat)") && !text.contains("(mod "),
        "{text}"
    );
    let SmtVerdict::Sat(m) = z3_nia::solve(&f, &p, true, 5000, &[], None) else {
        panic!("expected the unique in-range multiple");
    };
    assert_eq!(m["x"], "-7");
}

#[test]
fn ff_reuses_word_bits_and_tests_small_remainder_directly() {
    let p = 7.into();
    let x = var("x", SymType::Int);
    let f = in_range(x.clone(), (-3).into(), 2.into(), None);
    let script = cvc5_ff::encode(&f, &p, &[("obs".into(), x)]).unwrap();
    assert_eq!(script.text.matches("(declare-const b").count(), 3);
    assert!(!script.text.contains("(declare-const v"));

    let x = var("cell", SymType::Field);
    let reference = eq(modulo(x.clone(), int(3)), int(0));
    let reference = cvc5_ff::encode(&reference, &p, &[]).unwrap();
    let actual = cvc5_ff::encode(&mod_zero(x, 3.into()), &p, &[]).unwrap();
    assert_eq!(actual.text, reference.text);
}

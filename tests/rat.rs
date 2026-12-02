//! Exact rational semantics: unit tests for `bil::rat::Rat` plus language-level checks
//! (normalization, typing, builtins, model checking, SMT encoding).

use bil::rat::Rat;
use bil::{check_source, model_check_source, run_source, verify_source};
use std::cmp::Ordering;

fn r(n: i128, d: i128) -> Rat {
    Rat::new(n, d).unwrap()
}

fn value_of(src: &str, name: &str) -> String {
    let (out, _) = run_source(src, 0, false).unwrap_or_else(|e| panic!("{e}"));
    out.iter()
        .find(|(k, _)| k == name)
        .map(|(_, v)| v.to_string())
        .unwrap_or_else(|| panic!("missing {name}"))
}

#[test]
fn constructor_normalizes() {
    assert_eq!(r(2, 4), r(1, 2));
    assert_eq!(r(1, -2), r(-1, 2));
    assert_eq!(r(-3, -9), r(1, 3));
    assert_eq!(r(0, -5), Rat::ZERO);
    assert_eq!((r(0, -5).num, r(0, -5).den), (0, 1));
    assert!(Rat::new(1, 0).unwrap_err().contains("Rational division by zero"));
    assert!(Rat::new(i128::MIN, -1).is_err());
    assert_eq!(Rat::new(i128::MIN, 2).unwrap(), r(i128::MIN / 2, 1));
}

#[test]
fn arithmetic_is_exact() {
    assert_eq!(r(1, 3).checked_add(r(1, 6)).unwrap(), r(1, 2));
    assert_eq!(r(1, 3).checked_sub(r(1, 2)).unwrap(), r(-1, 6));
    assert_eq!(r(2, 3).checked_mul(r(3, 4)).unwrap(), r(1, 2));
    assert_eq!(r(2, 3).checked_div(r(4, 3)).unwrap(), r(1, 2));
    assert_eq!(r(2, 3).checked_div(r(-4, 3)).unwrap(), r(-1, 2));
    assert_eq!(r(-1, 2).checked_abs().unwrap(), r(1, 2));
    assert_eq!(r(5, 7).checked_neg().unwrap(), r(-5, 7));
    // Ten tenths make exactly one (0.1 * 10 is famously not 1.0 in binary floats).
    let mut acc = Rat::ZERO;
    for _ in 0..10 {
        acc = acc.checked_add(r(1, 10)).unwrap();
    }
    assert_eq!(acc, r(1, 1));
}

#[test]
fn checked_ops_report_errors() {
    assert!(r(1, 2).checked_div(Rat::ZERO).unwrap_err().contains("division by zero"));
    let big = r(i128::MAX, 1);
    assert!(big.checked_add(r(1, 1)).unwrap_err().contains("addition overflow"));
    assert!(big.checked_mul(r(2, 1)).unwrap_err().contains("multiplication overflow"));
    assert!(r(i128::MIN, 1).checked_neg().unwrap_err().contains("negation overflow"));
    assert!(r(i128::MIN, 1).checked_abs().unwrap_err().contains("abs overflow"));
    assert!(r(i128::MIN, 1).checked_sub(r(1, 1)).is_err());
    assert!(big.num_i64().unwrap_err().contains("does not fit"));
    assert!(r(1, i128::MAX).den_i64().unwrap_err().contains("does not fit"));
}

#[test]
fn compare_matches_cross_multiplication() {
    let vals: Vec<Rat> = (-6i128..=6)
        .flat_map(|n| (1i128..=7).map(move |d| r(n, d)))
        .collect();
    for a in &vals {
        for b in &vals {
            let expected = (a.num * b.den).cmp(&(b.num * a.den));
            assert_eq!(a.compare(*b), expected, "{a} vs {b}");
        }
    }
    // Operands whose cross products would overflow i128 still compare exactly.
    let a = r(i128::MAX, i128::MAX - 1);
    let b = r(i128::MAX - 1, i128::MAX - 2);
    assert_eq!(a.compare(b), Ordering::Less);
    assert_eq!(b.compare(a), Ordering::Greater);
    assert_eq!(a.compare(a), Ordering::Equal);
}

#[test]
fn language_normalization_and_display() {
    let src = "let a = rat(2, 4)\nlet b = rat(1, -2)\nlet z = rat(0, 9)\nlet i = rat(5, 1)\n\
               assert rat(2, 4) == rat(1, 2)\nassert rat(1, -2) == rat(-1, 2)\n";
    assert_eq!(value_of(src, "a"), "1/2");
    assert_eq!(value_of(src, "b"), "-1/2");
    assert_eq!(value_of(src, "z"), "0/1");
    assert_eq!(value_of(src, "i"), "5/1");
}

#[test]
fn int_rat_mixing_is_a_type_error() {
    for src in [
        "let x = rat(1, 2) + 1",
        "let x = 1 + rat(1, 2)",
        "let x = rat(1, 2) * 2",
        "let x = rat(1, 2) < 1",
        "let x = rat(1, 2) == 1",
        "let x = rat(1, 2) / 2",
        "let x = rat(1, 2) % rat(1, 3)",
        "let x = rat(1.5, 2)",
        "let x = rat(rat(1, 2), 2)",
        "let x = num(3)",
        "let x = den(1.0)",
        "let x = min(rat(1, 2), 1)",
        "let x = abs(rat(1, 2)) + 1",
        "fn f(x: Rat) -> Int = x",
        "fn f(x: Int) -> Rat = x",
        "let x = [rat(1, 2)] |> sum()",
    ] {
        assert!(check_source(src).is_err(), "should not type check: {src}");
    }
    for src in [
        "let x = rat(1, 2) + rat(1, 3)",
        "fn f(x: Rat, n: Int) -> Rat = x * rat(n, 1)",
        "let x = -rat(1, 2)",
    ] {
        check_source(src).unwrap_or_else(|e| panic!("{src}: {e}"));
    }
}

#[test]
fn runtime_errors_are_deterministic() {
    let e = run_source("let x = rat(1, 0)", 0, false).unwrap_err();
    assert!(e.to_string().contains("Rational division by zero"), "{e}");
    let e = run_source("let x = rat(1, 2) / rat(0, 1)", 0, false).unwrap_err();
    assert!(e.to_string().contains("Rational division by zero"), "{e}");
    let e = run_source("let x = num(rat(9223372036854775807, 1) * rat(4, 1))", 0, false)
        .unwrap_err();
    assert!(e.to_string().contains("does not fit in Int"), "{e}");
}

#[test]
fn model_check_states_hash_structurally() {
    // The balance walks 0, 1/2, 1, 1/2 ... through equal-but-differently-built values; the
    // state space must collapse to the 3 distinct rationals, not grow with each step.
    let src = r#"
        system Acct {
          state bal: Rat = rat(0, 1)
          invariant nonneg: bal >= rat(0, 1)
          invariant bounded: bal <= rat(1, 1)
          transition
              bal < rat(1, 1) -> bal := bal + rat(2, 4)
          [] bal > rat(0, 1) -> bal := bal - rat(3, 6)
        }
    "#;
    let reports = model_check_source(src, 1000).expect("model check");
    let rep = reports.first().expect("one system");
    assert!(rep.violations.is_empty(), "{:?}", rep.violations);
    assert_eq!(rep.states_explored, 3, "{:?}", rep);

    let bad = src.replace("bal <= rat(1, 1)", "bal <= rat(1, 2)");
    let reports = model_check_source(&bad, 1000).expect("model check");
    assert!(!reports[0].violations.is_empty());
}

#[test]
fn contracts_over_rat_are_sampled_and_encoded() {
    let ok = r#"
        fn half_of(x: Rat) -> Rat
          requires x >= rat(0, 1)
          ensures result <= x
        = x / rat(2, 1)
    "#;
    for ob in verify_source(ok).expect("verify") {
        assert!(ob.verified, "{}", ob.kind);
    }
    let bad = ok.replace("result <= x", "result < x").replace("x >= rat(0, 1)", "true");
    let obs = verify_source(&bad).expect("verify");
    assert!(
        obs.iter().any(|o| !o.verified && o.counterexample.is_some()),
        "x = 0 (or negative) must refute `result < x`"
    );
}

#[test]
fn num_den_are_not_encoded_to_smt() {
    use bil::ast::Expr;
    let ont = bil::ontology::OntologyRegistry::default();
    let call = |f: &str| Expr::Call {
        func: f.into(),
        args: vec![Expr::Var("x".into())],
    };
    assert_eq!(bil::smt::expr_to_smt(&call("num"), &ont, None), None);
    assert_eq!(bil::smt::expr_to_smt(&call("den"), &ont, None), None);
    let rat_call = Expr::Call {
        func: "rat".into(),
        args: vec![Expr::Int(1), Expr::Int(2)],
    };
    assert_eq!(
        bil::smt::expr_to_smt(&rat_call, &ont, None).unwrap(),
        "(/ (to_real 1) (to_real 2))"
    );
    // Rat division is Real `/`, never integer `div`.
    let div = Expr::Binary {
        op: bil::ast::BinOp::Div,
        left: Box::new(Expr::Var("x".into())),
        right: Box::new(Expr::Var("y".into())),
    };
    let rats = ["x".to_string(), "y".to_string()].into_iter().collect();
    assert_eq!(
        bil::smt::expr_to_smt_with(&div, &ont, None, &rats).unwrap(),
        "(/ x y)"
    );
}

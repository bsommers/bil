//! `SOL-204`: under `--int64`, an `i64` overflow is a verification failure, not an excluded model.

use bil::smt::Prover;
use bil::wp::{ObligationKind, ProofObligation, Status};

fn verify(src: &str, prover: Prover) -> Vec<ProofObligation> {
    let session = bil::CompilationSession::from_source(src).expect("check");
    session.verify_int64(prover)
}

/// Verifies with `bilz`-first and with z3, checks they never contradict each other, and returns
/// whether each proved or refuted every obligation.
fn assert_outcome(src: &str, expect_proved: bool) {
    let auto = verify(src, Prover::Auto);
    let z3 = verify(src, Prover::Z3);
    for obs in [&auto, &z3] {
        let safety: Vec<_> = obs
            .iter()
            .filter(|o| o.kind == ObligationKind::Int64Overflow)
            .collect();
        assert!(!safety.is_empty(), "no overflow obligation for {src}");
        if expect_proved {
            assert!(
                obs.iter()
                    .all(|o| matches!(o.status, Status::Proved { .. })),
                "{src}\n{obs:#?}"
            );
        } else {
            assert!(
                safety.iter().any(|o| !matches!(o.status, Status::Proved { .. })),
                "{src}\n{obs:#?}"
            );
        }
    }
}

#[test]
fn unbounded_increment_overflows() {
    let src = "fn inc(x: Int) -> Int ensures result > x = x + 1\n";
    assert_outcome(src, false);
    assert!(verify(src, Prover::Auto)
        .iter()
        .any(|o| matches!(o.status, Status::Refuted { .. })));
}

#[test]
fn bounded_increment_is_safe() {
    assert_outcome(
        "fn inc(x: Int) -> Int requires x < 100 ensures result > x = x + 1\n",
        true,
    );
}

#[test]
fn short_circuit_guards_the_right_operand() {
    assert_outcome(
        "fn f(x: Int) -> Bool ensures result == true = x >= 100 || x + 1 <= 100\n",
        true,
    );
}

#[test]
fn overflow_in_a_contract_is_a_failure() {
    assert_outcome("fn f(x: Int) -> Int requires x + 1 > x ensures true = x\n", false);
    assert_outcome("fn f(x: Int) -> Int ensures result * result >= 0 = x\n", false);
}

#[test]
fn an_unused_binding_is_still_evaluated() {
    assert_outcome(
        "fn f(x: Int) -> Int ensures result == 0 = let y = x * x in 0\n",
        false,
    );
}

#[test]
fn division_and_negation_edges() {
    assert_outcome("fn f(x: Int) -> Int ensures true = -x\n", false);
    assert_outcome("fn f(x: Int, y: Int) -> Int ensures true = x / y\n", false);
    assert_outcome(
        "fn f(x: Int, y: Int) -> Int requires y > 0 ensures true = x / y\n",
        true,
    );
}

/// `acc` appears in neither the invariant nor the postcondition, so only an obligation over the
/// loop body itself can see it overflow.
#[test]
fn loop_variable_outside_the_invariant_is_checked() {
    let src = |update: &str| {
        format!(
            "fn f(n: Int) -> Int requires n >= 0 && n <= 10 ensures result == n =\n  \
             do i = 0, acc = 1\n     invariant i >= 0 && i <= n\n     variant n - i\n  \
             : i < n -> i := i + 1, acc := {update}\n  od then i\n"
        )
    };
    assert_outcome(&src("acc * 1000000000000"), false);
    assert_outcome(&src("i"), true);
}

#[test]
fn unsupported_arithmetic_is_not_proved() {
    let obs = verify(
        "fn f(xs: List<Int>) -> Int ensures true = sum(xs)\n",
        Prover::Auto,
    );
    assert!(obs
        .iter()
        .any(|o| o.kind == ObligationKind::Int64Overflow && !o.verified));
}

#[test]
fn without_int64_there_is_no_overflow_obligation() {
    let session = bil::CompilationSession::from_source(
        "fn inc(x: Int) -> Int ensures result > x = x + 1\n",
    )
    .unwrap();
    assert!(session
        .verify_with_prover(Prover::Auto)
        .iter()
        .all(|o| o.kind != ObligationKind::Int64Overflow));
}

#[test]
fn concept_fields_are_i64_too() {
    assert_outcome(
        "concept Box { side: Int }\n\
         fn f(b: Box) -> Int requires b.side > 0 ensures true = b.side - 1\n",
        true,
    );
}

#[test]
fn guarded_branches_with_a_postcondition_over_result() {
    assert_outcome(
        "fn f(x: Int) -> Int requires x >= 0 && x <= 1000 ensures result * 2 >= 0 =\n  \
         if x > 10 -> x * 3 [] x <= 10 -> x + 1 fi\n",
        true,
    );
}

/// Sampled states that break the invariant by overflowing it are unreachable, not counterexamples.
#[test]
fn overflowing_an_assumed_invariant_is_not_a_counterexample() {
    assert_outcome(
        "fn f(n: Int) -> Int requires n >= 0 && n <= 100 ensures result == n =\n  \
         do i = 0, left = n\n     invariant i >= 0 && left >= 0 && i + left == n\n     variant left\n  \
         : left > 0 -> i := i + 1, left := left - 1\n  od then i\n",
        true,
    );
}

#[test]
fn bindings_ahead_of_a_loop_are_in_scope() {
    assert_outcome(
        "fn f(n: Int) -> Int requires n >= 0 && n <= 100 ensures result == n =\n  \
         let top = n in\n  \
         do i = 0\n     invariant i >= 0 && i <= top\n     variant top - i\n  \
         : i < top -> i := i + 1\n  od then i\n",
        true,
    );
}

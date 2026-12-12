use bil::{model_check_source, smt::Verdict, verify_source};

#[test]
fn test_p0_1_false_lemma_not_proved_and_not_assumed() {
    let src = r#"
        proof bogus()
          requires true
          ensures  false
        {
          true
        }

        fn bad(x: Int) -> Int
          requires x > 0
          ensures  result < 0
        =
          x
    "#;
    let obligations = verify_source(src).expect("should typecheck");
    let bogus_ob = obligations
        .iter()
        .find(|o| o.fn_name == "bogus")
        .expect("bogus lemma obligation");
    assert!(
        !bogus_ob.verified,
        "false lemma `bogus` must not verify, got: {:?}",
        bogus_ob
    );
    assert_ne!(
        bogus_ob.smt_verdict,
        Some(Verdict::Inconsistent),
        "false lemma `bogus` must not be SMT-proved via self-assumption"
    );

    let bad_ob = obligations
        .iter()
        .find(|o| o.fn_name == "bad")
        .expect("bad fn obligation");
    assert!(
        !bad_ob.verified,
        "bad(x) must not be proved via unverified bogus lemma, got: {:?}",
        bad_ob
    );

    // Vacuity check: inconsistent domain axioms must not allow proving a false function contract
    let vacuous_src = r#"
        concept Tank { level: Int, cap: Int }
        axiom A1: forall t in Tank : t.level > t.cap
        axiom A2: forall t in Tank : t.cap >= t.level

        fn impossible(t: Tank) -> Int
          requires t.level >= 0
          ensures  result < 0
        =
          t.level
    "#;
    let vac_obs = verify_source(vacuous_src).expect("should typecheck");
    let imp_ob = vac_obs
        .iter()
        .find(|o| o.fn_name == "impossible")
        .expect("impossible fn obligation");
    assert!(
        !imp_ob.verified,
        "inconsistent axioms must not vacuously prove false postcondition"
    );
}

#[test]
fn test_p0_2_concrete_counterexample_beats_smt_and_honest_status() {
    use bil::smt::{ProverResult, Verdict};
    use bil::wp::{decide_status, Status};

    // 1. Concrete counterexample from bounded search ALWAYS wins over any SMT verdict
    let fake_unsat = ProverResult {
        prover: "z3".into(),
        verdict: Verdict::Inconsistent,
        stdout: "unsat".into(),
        stderr: String::new(),
        elapsed_ms: 1,
        detail: "unsat".into(),
    };
    let st = decide_status(Some("{ x = 1 }".into()), 8, Some(&fake_unsat));
    assert_eq!(
        st,
        Status::Refuted {
            counterexample: "{ x = 1 }".into()
        }
    );

    // 2. Function contract that passes the 8-sample bounded check (x == 7 is not in sample set)
    //    but is refuted by SMT (sat on negation) MUST be Refuted (verified == false)
    let missed_by_bounded_src = r#"
        fn sneaky(x: Int) -> Int
          requires x == 7
          ensures  result == 0
        =
          x
    "#;
    let obs = verify_source(missed_by_bounded_src).expect("typecheck sneaky");
    let ob = obs.iter().find(|o| o.fn_name == "sneaky").unwrap();
    if ob.smt_verdict == Some(Verdict::Consistent) {
        assert!(
            !ob.verified,
            "FunctionContract refuted by SMT (x == 7) must not be marked verified: {:?}",
            ob
        );
        assert!(matches!(ob.status, Status::Refuted { .. }));
        assert!(ob.counterexample.is_some());
    }

    // 3. Obligation that cannot be lowered to SMT (uses ADT with payload) is BoundedOnly, not Proved
    let grid_src = std::fs::read_to_string("examples/smart_grid.bil").unwrap();
    let grid_obs = verify_source(&grid_src).expect("verify smart_grid");
    let classify_br = grid_obs
        .iter()
        .find(|o| o.fn_name == "classify_pipeline" && o.smt2_script.is_none())
        .expect("classify_pipeline obligation with non-SMT ADT payload");
    assert!(matches!(classify_br.status, Status::BoundedOnly { .. }));
}

#[test]
fn test_p0_6_ir_lowering_and_vm_do_not_invoke_smt_solver() {
    let grid_src = std::fs::read_to_string("examples/smart_grid.bil").unwrap();
    let ir = bil::lower_ir_source(&grid_src).expect("lower IR without invoking SMT solver");
    assert_eq!(ir.vir.proof_obligations.len(), 12);
    for ob in &ir.vir.proof_obligations {
        assert!(
            ob.smt_prover.is_none() && ob.smt_verdict.is_none(),
            "VIR lowering must not spawn external SMT solvers during IR lowering/VM/build, got: {:?}",
            ob
        );
    }
}

#[test]
fn test_p0_3_euclidean_div_mod_and_checked_overflow_parity() {
    let src = r#"
        proof euclid_mod()
          requires true
          ensures  (-7) % 2 == 1 && (-7) / 2 == -4
        {
          true
        }

        fn neg_mod(x: Int) -> Int
          requires x == -7
          ensures  result == 1
        =
          x % 2

        fn neg_div(x: Int) -> Int
          requires x == -7
          ensures  result == -4
        =
          x / 2

        let r_mod = neg_mod(-7)
        let r_div = neg_div(-7)
        assert r_mod == 1
        assert r_div == -4
    "#;

    // 1. Formal verification (bounded + SMT) agrees on Euclidean div/mod
    let obs = verify_source(src).expect("verify euclid div/mod");
    for ob in &obs {
        assert!(ob.verified, "obligation failed: {:?}", ob);
    }

    // 2. AST Interpreter produces r_mod = 1, r_div = -4
    let (interp_out, _) = bil::run_source(src, 42, false).expect("interp euclid div/mod");
    assert_eq!(interp_out[0], ("r_mod".into(), bil::eval::Value::Int(1)));
    assert_eq!(interp_out[1], ("r_div".into(), bil::eval::Value::Int(-4)));

    // 3. Bytecode VM produces identical results
    let (vm_out, _) = bil::run_vm_source(src, 42).expect("vm euclid div/mod");
    assert_eq!(interp_out, vm_out);

    // 4. Native AOT binary produces identical results
    let out_bin = std::env::temp_dir().join("bil_test_p0_3_euclid_aot");
    bil::build_native_source(src, &out_bin).expect("build native euclid div/mod");
    let out = std::process::Command::new(&out_bin)
        .output()
        .expect("run native euclid binary");
    let _ = std::fs::remove_file(&out_bin);
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("r_mod = 1"), "stdout: {}", stdout);
    assert!(stdout.contains("r_div = -4"), "stdout: {}", stdout);

    // 5. Checked i64 overflow returns clean error instead of panicking or wrapping
    let overflow_src = r#"
        let max_int = 9223372036854775807
        let boom = max_int + 1
    "#;
    let interp_err = bil::run_source(overflow_src, 42, false).unwrap_err();
    assert!(
        interp_err.to_lowercase().contains("overflow"),
        "expected overflow error from interpreter, got: {}",
        interp_err
    );
    let vm_err = bil::run_vm_source(overflow_src, 42).unwrap_err();
    assert!(
        vm_err.to_lowercase().contains("overflow"),
        "expected overflow error from VM, got: {}",
        vm_err
    );
}

#[test]
fn test_p0_4_capture_avoiding_complete_subst_and_eval_error_refutes() {
    use bil::ast::{BinOp, Expr, MatchArm, Pattern, QuantifierKind};
    use bil::wp::subst_expr;
    use std::collections::BTreeMap;

    // 1. Capture-avoiding substitution under Quantifier:
    //    (forall y in 0..=1 : y != result)[result := y]
    //    must alpha-rename bound `y` so free `y` in replacement is not captured!
    let src = r#"
        fn add_ten(y: Int) -> Int
          requires y == 10
          ensures  forall y in 0..=1 : y != result
        =
          y
    "#;
    let obs = verify_source(src).expect("verify add_ten with quantifier capture");
    let ob = obs.iter().find(|o| o.fn_name == "add_ten").unwrap();
    assert!(
        ob.verified,
        "Variable capture in subst_expr corrupted quantifier postcondition: {:?}",
        ob
    );

    // 2. Complete substitution inside Match arms:
    let match_expr = Expr::Match {
        scrutinee: Box::new(Expr::Var("x".into())),
        arms: vec![MatchArm {
            pattern: Pattern::Wildcard,
            body: Expr::Binary {
                op: BinOp::Add,
                left: Box::new(Expr::Var("target".into())),
                right: Box::new(Expr::Int(1)),
            },
        }],
    };
    let mut map = BTreeMap::new();
    map.insert("target".to_string(), Expr::Int(41));
    let sub_match = subst_expr(&match_expr, &map);
    if let Expr::Match { arms, .. } = sub_match {
        assert_eq!(
            arms[0].body,
            Expr::Binary {
                op: BinOp::Add,
                left: Box::new(Expr::Int(41)),
                right: Box::new(Expr::Int(1)),
            },
            "subst_expr must substitute inside Match.arms"
        );
    } else {
        panic!("expected Expr::Match");
    }

    // 3. Complete substitution inside Quantifier with direct AST check
    let q_expr = Expr::Quantifier {
        kind: QuantifierKind::Forall,
        var: "y".into(),
        domain: Box::new(Expr::Var("dom".into())),
        body: Box::new(Expr::Binary {
            op: BinOp::Neq,
            left: Box::new(Expr::Var("y".into())),
            right: Box::new(Expr::Var("result".into())),
        }),
    };
    let mut q_map = BTreeMap::new();
    q_map.insert("result".into(), Expr::Var("y".into()));
    let sub_q = subst_expr(&q_expr, &q_map);
    if let Expr::Quantifier { var, body, .. } = sub_q {
        assert_ne!(
            var, "y",
            "bound variable `y` must be alpha-renamed when replacement contains free `y`"
        );
        if let Expr::Binary { left, right, .. } = *body {
            assert_eq!(*left, Expr::Var(var));
            assert_eq!(*right, Expr::Var("y".into()));
        }
    }

    // 4. Division-by-zero during bounded VC evaluation must refute (fail-closed), not pass!
    let div_zero_vc_src = r#"
        fn unsafe_div_guard(x: Int) -> Int
          requires x >= 0
          ensures  result >= 0
        =
          if 10 / x >= 0 -> 1
          [] 10 / x < 0  -> 0
          fi
    "#;
    let div_obs = verify_source(div_zero_vc_src).expect("typecheck unsafe_div_guard");
    let totality_ob = div_obs
        .iter()
        .find(|o| o.fn_name == "unsafe_div_guard" && o.kind.to_string().contains("Guard Totality"))
        .expect("Guard Totality obligation");
    assert!(
        !totality_ob.verified,
        "Guard Totality with division by zero at x = 0 must be refuted, got: {:?}",
        totality_ob
    );

    // 5. LetIn wrapping IfFi must still generate IfFiGuardTotality obligation
    let let_iffi_src = r#"
        fn let_wrapped_bad_if(x: Int) -> Int
          requires x >= 0
          ensures  result > 0
        =
          let shifted = x + 1 in
          if shifted > 10 -> shifted
          fi
    "#;
    let let_obs = verify_source(let_iffi_src).expect("typecheck let_wrapped_bad_if");
    let let_totality = let_obs
        .iter()
        .find(|o| {
            o.fn_name == "let_wrapped_bad_if" && o.kind.to_string().contains("Guard Totality")
        })
        .expect("LetIn wrapping IfFi must still emit Guard Totality obligation");
    assert!(!let_totality.verified);
}

#[test]
fn test_p0_5_model_checker_truncation_completeness_and_linear_scaling() {
    // 1. Truncated state space (max_states = 5 on a 21-state chain) must report
    //    complete == false, truncated_at == Some(5), and must NOT report a bogus
    //    "Halted in ¬Q terminal state" violation on the unexpanded frontier state.
    let chain_src = r#"
        system LongChain {
          state c: Int = 0
          invariant bounded: c <= 20
          temporal reaches_goal: eventually(c == 20)
          terminal: c == 20

          transition:
            c < 20 -> c := c + 1
        }
    "#;
    let truncated_reports = model_check_source(chain_src, 5).expect("model_check truncated");
    assert_eq!(truncated_reports.len(), 1);
    let tr_rep = &truncated_reports[0];
    assert_eq!(tr_rep.states_explored, 5);
    assert!(
        !tr_rep.complete,
        "State space truncated at max_states=5 must set complete = false"
    );
    assert_eq!(tr_rep.truncated_at, Some(5));
    assert!(
        tr_rep.violations.is_empty(),
        "Truncated frontier must not fabricate a false terminal ¬Q LTL violation, got: {:?}",
        tr_rep.violations
    );

    // Full exploration with max_states = 50 must complete and verify
    let full_reports = model_check_source(chain_src, 50).expect("model_check full");
    let full_rep = &full_reports[0];
    assert_eq!(full_rep.states_explored, 21);
    assert!(full_rep.complete);
    assert_eq!(full_rep.truncated_at, None);
    assert!(full_rep.violations.is_empty());

    // 2. Collision resistance: two distinct states whose naive "k=v; k=v" strings
    //    are identical ("a=x; b=1; b=2") must NOT collide in visited state table.
    let collision_src = r#"
        system KeyCollision {
          state a: String = "x"
          state b: String = "1; b=2"

          invariant no_shifted_delim: a != "x; b=1"
          terminal: a == "x; b=1"

          transition:
            a == "x" -> a := "x; b=1", b := "2"
        }
    "#;
    let col_reports = model_check_source(collision_src, 50).expect("model_check collision");
    let col_rep = &col_reports[0];
    assert!(
        !col_rep.violations.is_empty(),
        "State (a=\"x; b=1\", b=\"2\") must not collide with (a=\"x\", b=\"1; b=2\") and must trigger invariant violation"
    );
    assert_eq!(col_rep.violations[0].trace.len(), 2);
}

#[test]
fn test_p2_1_nested_do_od_under_let_and_boundary_constant_sampling() {
    use bil::wp::{ObligationKind, Status};

    // 1. A `do..od` nested inside `let start = n in do ... od` must generate full
    //    Dijkstra loop obligations (Initialization, Preservation, VariantNonNegative, VariantDecrease, ExitPostcondition)
    let nested_loop_src = r#"
        fn countdown(n: Int) -> Int
          requires n >= 0
          ensures  result == 0
        =
          let start = n in
          do c = start
            invariant c >= 0
            variant c
            c > 0 -> c := c - 1
          od then c
    "#;
    let obs = verify_source(nested_loop_src).expect("verify nested do..od under let");
    assert!(
        obs.iter()
            .any(|o| matches!(o.kind, ObligationKind::DoOdInitialization)),
        "do..od nested under let must generate DoOdInitialization obligation, got: {:?}",
        obs
    );
    assert!(
        obs.iter().all(|o| o.verified),
        "all countdown obligations must verify: {:?}",
        obs
    );

    // 2. Constant-guided boundary sampling must catch a bug that only triggers at x == 4321
    //    (outside the static [-1, 0, 1, 2, 6, 12, 800, 950, 1250] list) even without SMT:
    let threshold_src = r#"
        fn buggy_threshold(x: Int) -> Int
          requires x >= 0
          ensures  result > 0
        =
          if x == 4321 -> 0
          [] x != 4321 -> 1
          fi
    "#;
    let thresh_obs = verify_source(threshold_src).expect("verify buggy_threshold");
    let branch_0 = thresh_obs
        .iter()
        .find(|o| matches!(o.kind, ObligationKind::IfFiBranchPostcondition(0)))
        .expect("Branch #1 obligation");
    assert!(
        matches!(branch_0.status, Status::Refuted { .. }),
        "Constant-guided boundary sampling must find x = 4321 counterexample, got: {:?}",
        branch_0
    );
}

#[test]
fn test_p3_2_and_p3_3_symbolic_bmc_and_compilation_session() {
    use bil::model_check::symbolic_bmc_program;
    use bil::smt::{Prover, Verdict};
    use bil::CompilationSession;

    let safe_counter_src = r#"
        system BoundedCounter {
            state count: Int = 0
            state locked: Bool = false

            invariant CountWithinBounds:
                count >= 0 && count <= 3

            transition
                !locked && count < 3 -> count := count + 1
            []  !locked && count == 3 -> locked := true
            []  locked && count > 0 -> count := count - 1
            []  locked && count == 0 -> locked := false
        }

        let init_ok = 1
    "#;

    let mut session =
        CompilationSession::from_source(safe_counter_src).expect("session from_source");
    let mc_reports = session.model_check(500).expect("explicit model check");
    assert_eq!(mc_reports.len(), 1);
    assert!(mc_reports[0].violations.is_empty());

    let ir = session.lower_ir();
    assert_eq!(ir.lir.globals.len(), 1);

    let bmc_reports = symbolic_bmc_program(&session.program, &session.ontology, 6, Prover::Auto);
    assert_eq!(bmc_reports.len(), 1);
    assert!(bmc_reports[0]
        .smt2_script
        .contains("(declare-const count__0 Int)"));
    assert!(bmc_reports[0]
        .smt2_script
        .contains("(declare-const count__6 Int)"));
    if bmc_reports[0].verdict != Verdict::Skipped {
        assert!(bmc_reports[0].safe_up_to_k);
    }

    // Buggy system that violates invariant at depth 3 must be caught by symbolic BMC:
    let buggy_counter_src = r#"
        system OverflowCounter {
            state count: Int = 0

            invariant MaxTwo:
                count <= 2

            transition
                count < 5 -> count := count + 1
            []  count >= 5 -> count := 0
        }
    "#;
    let buggy_session = CompilationSession::from_source(buggy_counter_src).expect("buggy session");
    let buggy_bmc = symbolic_bmc_program(
        &buggy_session.program,
        &buggy_session.ontology,
        4,
        Prover::Auto,
    );
    assert_eq!(buggy_bmc.len(), 1);
    if buggy_bmc[0].verdict != Verdict::Skipped {
        assert_eq!(buggy_bmc[0].verdict, Verdict::Consistent);
        assert!(!buggy_bmc[0].safe_up_to_k);
    }
}

fn prover_result(verdict: Verdict, stdout: &str, detail: &str) -> bil::smt::ProverResult {
    bil::smt::ProverResult {
        prover: "z3".into(),
        verdict,
        stdout: stdout.into(),
        stderr: String::new(),
        elapsed_ms: 1,
        detail: detail.into(),
    }
}

#[test]
fn test_decide_status_covers_every_verdict_arm() {
    use bil::wp::{decide_status, Status};

    let unsat = prover_result(Verdict::Inconsistent, "unsat", "unsat");
    let sat = prover_result(Verdict::Consistent, "sat\n(model)\n", "sat");
    let unknown = prover_result(Verdict::Unknown, "unknown", "z3 inconclusive");
    let skipped = prover_result(Verdict::Skipped, "", "z3 binary not found");

    // A concrete bounded counterexample wins over every SMT verdict, including none.
    for smt in [
        Some(&unsat),
        Some(&sat),
        Some(&unknown),
        Some(&skipped),
        None,
    ] {
        assert_eq!(
            decide_status(Some("{ x = 1 }".into()), 4, smt),
            Status::Refuted {
                counterexample: "{ x = 1 }".into()
            }
        );
    }

    // unsat on the negated VC proves it, with or without samples.
    for samples in [0, 4] {
        assert_eq!(
            decide_status(None, samples, Some(&unsat)),
            Status::Proved { by: "z3".into() }
        );
    }

    // sat on the negated VC refutes it even when bounded search found nothing.
    assert_eq!(
        decide_status(None, 4, Some(&sat)),
        Status::Refuted {
            counterexample: "SMT model: sat\n(model)".into()
        }
    );

    // A sat answer that carries a model is reported as concrete assignments.
    let sat_model = prover_result(
        Verdict::Consistent,
        "sat\n(\n  (define-fun x () Int\n    (- 37))\n)\n",
        "sat",
    );
    assert_eq!(
        decide_status(None, 4, Some(&sat_model)),
        Status::Refuted {
            counterexample: "{ x = -37 }".into()
        }
    );

    // Inconclusive or missing solver with samples is bounded evidence only.
    for smt in [Some(&unknown), Some(&skipped), None] {
        assert_eq!(
            decide_status(None, 4, smt),
            Status::BoundedOnly {
                samples: 4,
                space: 4
            }
        );
    }

    // No samples and no decisive solver answer is Unknown, never Proved.
    assert_eq!(
        decide_status(None, 0, Some(&unknown)),
        Status::Unknown {
            reason: "z3 inconclusive".into()
        }
    );
    assert_eq!(
        decide_status(None, 0, Some(&skipped)),
        Status::Unknown {
            reason: "z3 binary not found".into()
        }
    );
    assert_eq!(
        decide_status(None, 0, None),
        Status::Unknown {
            reason: "no solver and no samples".into()
        }
    );
}

#[test]
fn test_parse_smt_model_renders_constants_like_bounded_counterexamples() {
    use bil::smt::parse_smt_model;

    // z3 layout: values on their own line, negatives as (- n), reals as (/ a b).
    let z3 = "sat\n(\n  (define-fun x () Int\n    (- 37))\n  (define-fun r () Real\n    (/ 3.0 4.0))\n  (define-fun b () Bool\n    false)\n)\n";
    assert_eq!(
        parse_smt_model(z3).as_deref(),
        Some("{ b = false, r = 3.0/4.0, x = -37 }")
    );

    // cvc5 layout, plus uninterpreted predicates with arguments, which are not inputs.
    let cvc5 =
        "sat\n(\n(define-fun is_Person ((_arg_1 Entity)) Bool false)\n(define-fun y () Int 5)\n)\n";
    assert_eq!(parse_smt_model(cvc5).as_deref(), Some("{ y = 5 }"));

    // No model at all (plain sat, unknown, or garbage) yields None.
    assert_eq!(parse_smt_model("sat\n"), None);
    assert_eq!(parse_smt_model("sat\n(model)\n"), None);
    assert_eq!(parse_smt_model("(error \"model is not available\")"), None);
}

#[test]
fn test_model_check_explores_every_list_valued_state() {
    // [1, 2] and [12] are different states; both branches must be explored and the
    // invariant checked in each. The display form would also differ, but the dedup key is
    // what decides whether a state is skipped.
    let src = r#"
        system Lists {
          state xs: List<Int> = [0]
          state n: Int = 0
          invariant small: count(xs) <= 2
          terminal: n == 2
          transition
             n == 0 -> xs := [1, 2], n := 1
          [] n == 0 -> xs := [12], n := 1
          [] n == 1 -> n := 2
        }
    "#;
    let reports = model_check_source(src, 100).expect("model_check lists");
    let rep = &reports[0];
    assert!(rep.complete);
    assert_eq!(rep.states_explored, 5, "init + two branches x two steps");
    assert!(rep.violations.is_empty(), "{:?}", rep.violations);

    // Tightening the invariant must be caught on the [1, 2] branch only.
    let tight = src.replace("count(xs) <= 2", "count(xs) <= 1");
    let reports = model_check_source(&tight, 100).expect("model_check tight");
    let v = &reports[0].violations;
    assert!(!v.is_empty(), "invariant violation on [1, 2] was missed");
    assert!(v[0].state_str.contains("[1, 2]"), "{:?}", v[0]);
}

#[test]
fn bounded_check_samples_large_spaces_within_budget_and_says_so() {
    use bil::wp::{Status, SAMPLE_BUDGET};
    // A List parameter keeps SMT out of it, and the product of five sample domains exceeds the budget.
    let src = r#"
        fn total(xs: List<Int>, a: Int, b: Int, c: Int, d: Int) -> Int
          requires a >= 0 && b >= 0 && c >= 0 && d >= 0
          ensures  result >= 0
        = a + b + c + d

        fn bug(xs: List<Int>, a: Int, b: Int, c: Int, d: Int) -> Int
          requires true
          ensures  result != 4242
        = a + b + c + d
    "#;
    let obs = verify_source(src).expect("should typecheck");
    let total = obs.iter().find(|o| o.fn_name == "total").unwrap();
    match &total.status {
        Status::BoundedOnly { samples, space } => {
            assert_eq!(*samples, SAMPLE_BUDGET);
            assert!(*space > SAMPLE_BUDGET, "{space}");
            assert!(total
                .status
                .to_string()
                .contains(&format!("{samples} of {space} samples")));
        }
        other => panic!("expected sampled BoundedOnly, got {other:?}"),
    }
    // The fixed-seed sample still hits a = 4242 with b + c + d = 0.
    let bug = obs.iter().find(|o| o.fn_name == "bug").unwrap();
    assert!(
        matches!(bug.status, Status::Refuted { .. }),
        "{:?}",
        bug.status
    );
}

#[test]
fn recursion_with_a_variant_is_proved_by_induction_and_bad_variants_are_refuted() {
    use bil::wp::Status;
    let src = r#"
        fn sum_to(n: Int) -> Int
          requires n >= 0
          ensures  2 * result == n * (n + 1)
          variant  n
        =
          if n == 0 -> 0
          [] n > 0  -> n + sum_to(n - 1)
          fi

        fn caller(k: Int) -> Int
          requires k >= 1
          ensures  result >= 1
        = sum_to(k)

        fn no_variant(n: Int) -> Int
          requires n >= 0
          ensures  result >= 0
        =
          if n == 0 -> 0
          [] n > 0  -> no_variant(n - 1)
          fi

        fn spin(n: Int) -> Int
          requires n >= 0
          ensures  result == 0
          variant  n
        =
          if n == 0 -> 0
          [] n > 0  -> spin(n)
          fi

        fn loopy(n: Int) -> Int
          ensures false
          variant n
        = loopy(n + 1)

        fn req_bad(n: Int) -> Int
          requires n >= 1
          ensures  result >= 1
          variant  n
        =
          if n == 1 -> 1
          [] n > 1  -> req_bad(n - 2) + 1
          fi
    "#;
    // Sampling drives the interpreter to its 64-call depth limit, which needs more than a test
    // thread's default stack in a debug build.
    let obs = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || verify_source(src).expect("should typecheck"))
        .unwrap()
        .join()
        .unwrap();
    let of = |name: &'static str| obs.iter().filter(move |o| o.fn_name == name);
    for name in ["sum_to", "caller"] {
        for o in of(name) {
            assert!(
                matches!(o.status, Status::Proved { .. }),
                "{name}: {:?}",
                o.status
            );
        }
    }
    // Without a variant the recursive call is not assumed to meet its contract.
    assert!(of("no_variant").any(|o| matches!(o.status, Status::BoundedOnly { .. })));
    // A variant that does not decrease, an unprovable non-terminating contract, and a recursive
    // call outside the precondition must all be refuted rather than proved by the hypothesis.
    for name in ["spin", "loopy", "req_bad"] {
        assert!(
            of(name).any(|o| matches!(o.status, Status::Refuted { .. })),
            "{name}: {:?}",
            of(name).map(|o| &o.status).collect::<Vec<_>>()
        );
    }
}

#[test]
fn do_od_recursive_invariant_soundness_rejects_broken_invariants_variants_and_nondet_fns() {
    use bil::wp::{ObligationKind, Status};

    let src = r#"
        fn gcd_val(u: Int, v: Int) -> Int
          variant max(0, u + v)
        =
          if u <= 0 || v <= 0         -> 0
          [] u > 0 && v > 0 && u == v -> u
          [] u > 0 && v > 0 && u > v  -> gcd_val(u - v, v)
          [] u > 0 && v > 0 && v > u  -> gcd_val(u, v - u)
          fi

        // Negative 1: broken initialization invariant
        fn bad_init(a: Int, b: Int) -> Int
          requires a > 0 && b > 0
          ensures  result > 0
        =
          do x = a, y = b
            invariant x > 0 && y > 0 && gcd_val(x, y) == gcd_val(a, b) + 1
            variant   x + y
          :
            x > y -> x := x - y
          [] y > x -> y := y - x
          od
          then x

        // Negative 2: broken preservation update (x := x - 1 breaks gcd_val invariant)
        fn bad_step(a: Int, b: Int) -> Int
          requires a > 0 && b > 0
          ensures  result == gcd_val(a, b)
        =
          do x = a, y = b
            invariant x > 0 && y > 0 && gcd_val(x, y) == gcd_val(a, b)
            variant   x + y
          :
            x > y -> x := x - 1
          [] y > x -> y := y - x
          od
          then x

        // Negative 3: bad variant (x - y can be negative when y > x)
        fn bad_variant(a: Int, b: Int) -> Int
          requires a > 0 && b > 0
          ensures  result == gcd_val(a, b)
        =
          do x = a, y = b
            invariant x > 0 && y > 0 && gcd_val(x, y) == gcd_val(a, b)
            variant   x - y
          :
            x > y -> x := x - y
          [] y > x -> y := y - x
          od
          then x

        // Negative 4: non-terminating variant function without ensures must be REFUTED
        // and must NOT be granted an SMT UF defining axiom in callers.
        fn spin_no_ens(n: Int) -> Int
          variant n
        =
          if n <= 0 -> 0
          [] n > 0  -> spin_no_ens(n)
          fi

        fn uses_spin(k: Int) -> Int
          requires k >= 0
          ensures  result >= 0
        =
          do x = k
            invariant x >= 0 && spin_no_ens(x) == spin_no_ens(k)
            variant   x
          :
            x > 0 -> x := x - 1
          od
          then x

        // Negative 5: direct-body non-terminating variant without ensures must be REFUTED
        fn div_no_ens(n: Int) -> Int
          variant n
        = div_no_ens(n + 1)

        // Negative 6: overlapping nondeterministic if..fi guards must NOT become a deterministic SMT UF
        fn nd_rec(n: Int) -> Int
          variant max(0, n)
        =
          if n <= 0 -> 0
          [] n > 0  -> nd_rec(n - 1)
          [] n > 0  -> nd_rec(n - 1) + 1
          fi

        fn uses_nd_false(k: Int) -> Int
          requires k > 0
          ensures  false
        =
          do x = k
            invariant x >= 0 && nd_rec(x) == nd_rec(k)
            variant   x
          :
            x > 0 -> x := x - 1
          od
          then x

        // Positive: iterative sum_to proving all 5 do..od obligations via UF defining axiom + proved ensures
        fn sum_to(n: Int) -> Int
          requires n >= 0
          ensures  2 * result == n * (n + 1)
          variant  n
        =
          if n == 0 -> 0
          [] n > 0  -> n + sum_to(n - 1)
          fi

        fn sum_iter(n: Int) -> Int
          requires n >= 0
          ensures  result == sum_to(n) && 2 * result == n * (n + 1)
        =
          do i = 0, acc = 0
            invariant 0 <= i && i <= n && acc == sum_to(i)
            variant   n - i
          :
            i < n -> i := i + 1, acc := acc + (i + 1)
          od
          then acc
    "#;

    let obs = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || verify_source(src).expect("should typecheck"))
        .unwrap()
        .join()
        .unwrap();

    let find = |fn_name: &str, kind: ObligationKind| {
        obs.iter()
            .find(|o| o.fn_name == fn_name && o.kind == kind)
            .unwrap_or_else(|| panic!("missing {} {:?}", fn_name, kind))
    };

    assert!(matches!(
        find("bad_init", ObligationKind::DoOdInitialization).status,
        Status::Refuted { .. }
    ));
    assert!(matches!(
        find("bad_step", ObligationKind::DoOdPreservation(0)).status,
        Status::Refuted { .. }
    ));
    assert!(matches!(
        find("bad_variant", ObligationKind::DoOdVariantNonNegative(1)).status,
        Status::Refuted { .. }
    ));
    assert!(
        obs.iter()
            .any(|o| o.fn_name == "spin_no_ens" && matches!(o.status, Status::Refuted { .. })),
        "spin_no_ens must be refuted"
    );
    assert!(
        !obs.iter()
            .any(|o| o.fn_name == "uses_spin" && matches!(o.status, Status::Proved { .. })),
        "uses_spin must never be proved via an unverified recursive function"
    );
    assert!(
        obs.iter()
            .any(|o| o.fn_name == "div_no_ens" && matches!(o.status, Status::Refuted { .. })),
        "div_no_ens must be refuted"
    );
    assert!(
        matches!(
            find("uses_nd_false", ObligationKind::DoOdExitPostcondition).status,
            Status::Refuted { .. }
        ),
        "nondeterministic nd_rec must never produce contradictory UF axioms that prove false"
    );
    assert!(
        matches!(
            find("uses_nd_false", ObligationKind::DoOdInitialization).status,
            Status::Refuted { .. }
        ),
        "nondeterministic nd_rec(k) == nd_rec(k) must NOT be proved as a deterministic UF"
    );
    if bil::smt::find_solver_binary("z3").is_some() {
        for ob in obs.iter().filter(|o| o.fn_name == "sum_iter") {
            assert!(
                matches!(ob.status, Status::Proved { .. }),
                "sum_iter {:?} should be PROVED, got {:?}",
                ob.kind,
                ob.status
            );
        }
    }
}

#[test]
fn recursive_uf_qualification_rejects_nondet_helper_failing_base_helper_and_unused_let_divergence()
{
    use bil::wp::{ObligationKind, Status};

    let src = r#"
        // Case 1: recursive fn with disjoint guards calling a nondeterministic helper `nd`
        fn nd(x: Int) -> Int =
          if true -> 1
          [] true -> 2
          fi

        fn rec_calling_nd(n: Int) -> Int
          variant max(0, n)
        =
          if n <= 0 -> nd(0)
          [] n > 0  -> rec_calling_nd(n - 1)
          fi

        fn caller_of_rec_nd(k: Int) -> Bool
          requires k >= 0
          ensures  result == true
        =
          rec_calling_nd(k) == rec_calling_nd(k)

        // Case 2: variant-only recursive fn whose base branch calls a helper with `requires false`
        fn bad_helper(x: Int) -> Int
          requires false
        = x

        fn rec_with_bad_base(n: Int) -> Int
          variant max(0, n)
        =
          if n <= 0 -> bad_helper(n)
          [] n > 0  -> rec_with_bad_base(n - 1)
          fi

        fn caller_of_bad_base(k: Int) -> Int
          requires k >= 0
          ensures  result == rec_with_bad_base(k)
        =
          do x = k
            invariant x >= 0 && rec_with_bad_base(x) == rec_with_bad_base(k)
            variant   x
          :
            x > 0 -> x := x - 1
          od
          then x

        // Case 3: unused `let` binding wrapping an `if..fi` with a diverging recursive call
        fn sneaky_div(n: Int) -> Int
          variant max(0, n)
        =
          let unused = sneaky_div(n) in
          if n <= 0 -> 0
          [] n > 0  -> 1
          fi

        fn caller_of_sneaky_div(k: Int) -> Bool
          requires k >= 0
          ensures  result == true
        =
          sneaky_div(k) == sneaky_div(k)
    "#;

    let obs = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || verify_source(src).expect("should typecheck"))
        .unwrap()
        .join()
        .unwrap();

    // Case 1: `rec_calling_nd` must NOT qualify as a deterministic UF; `caller_of_rec_nd`
    // claiming `rec_calling_nd(k) == rec_calling_nd(k)` must be REFUTED (not PROVED).
    let c1 = obs
        .iter()
        .find(|o| o.fn_name == "caller_of_rec_nd")
        .expect("missing caller_of_rec_nd");
    assert!(
        matches!(c1.status, Status::Refuted { .. }),
        "caller_of_rec_nd must be REFUTED (not proved via UF), got {:?}",
        c1.status
    );

    // Case 2: `rec_with_bad_base` branch #0 must be REFUTED because `bad_helper` has `requires false`,
    // and `caller_of_bad_base` must NOT prove its loop initialization via UF.
    let b0 = obs
        .iter()
        .find(|o| {
            o.fn_name == "rec_with_bad_base" && o.kind == ObligationKind::IfFiBranchPostcondition(0)
        })
        .expect("missing rec_with_bad_base branch 0");
    assert!(
        matches!(b0.status, Status::Refuted { .. }),
        "rec_with_bad_base base branch must be REFUTED, got {:?}",
        b0.status
    );
    let c2_init = obs
        .iter()
        .find(|o| o.fn_name == "caller_of_bad_base" && o.kind == ObligationKind::DoOdInitialization)
        .expect("missing caller_of_bad_base init");
    assert!(
        !matches!(c2_init.status, Status::Proved { .. }),
        "caller_of_bad_base init must NOT be PROVED, got {:?}",
        c2_init.status
    );

    // Case 3: `sneaky_div` must be REFUTED (diverging call in unused `let` must not be peeled away),
    // and `caller_of_sneaky_div` must NOT be PROVED.
    assert!(
        obs.iter()
            .any(|o| o.fn_name == "sneaky_div" && matches!(o.status, Status::Refuted { .. })),
        "sneaky_div must be REFUTED, got {:?}",
        obs.iter()
            .filter(|o| o.fn_name == "sneaky_div")
            .map(|o| &o.status)
            .collect::<Vec<_>>()
    );
    let c3 = obs
        .iter()
        .find(|o| o.fn_name == "caller_of_sneaky_div")
        .expect("missing caller_of_sneaky_div");
    assert!(
        !matches!(c3.status, Status::Proved { .. }),
        "caller_of_sneaky_div must NOT be PROVED, got {:?}",
        c3.status
    );
}

#[test]
fn requires_runtime_error_refutes_instead_of_silently_passing() {
    use bil::wp::Status;

    let src = r#"
spec S(x: Int) -> Int
  requires true
  ensures  result == x

fn f(x: Int) -> Int
  refines S
  requires (x / 0) == 0
  ensures  result == x
=
  x
"#;
    let obs = verify_source(src).expect("should verify");
    let has_refuted = obs.iter().any(|o| {
        o.fn_name == "f"
            && matches!(
                &o.status,
                Status::Refuted { counterexample } if counterexample.contains("error") || counterexample.contains("Division") || counterexample.contains("division")
            )
    });
    assert!(
        has_refuted,
        "runtime error in `requires` must refute the obligation, got: {:?}",
        obs
    );
}

#[test]
fn eval_vm_and_native_aot_share_short_circuit_sum_overflow_and_simultaneous_assign_parity() {
    use bil::{build_native_source, run_source, run_vm_source};
    use std::fs;
    use std::process::Command;

    // 1. Short-circuiting `&&`, `||`, `=>` must not evaluate a diverging RHS.
    let sc_src = r#"
let a: Bool = false && ((1 / 0) == 0)
let b: Bool = true || ((1 / 0) == 0)
let c: Bool = false => ((1 / 0) == 0)
let swap_out: Int =
  do x = 10, y = 20, step = 0
    invariant step >= 0
    variant   1 - step
  :
    step == 0 -> x := y, y := x, step := step + 1
  od
  then (x * 100 + y)
"#;
    let (eval_res, _) =
        run_source(sc_src, 0, false).expect("eval short-circuit + swap should succeed");
    let (vm_res, _) = run_vm_source(sc_src, 0).expect("vm short-circuit + swap should succeed");
    assert_eq!(eval_res, vm_res);
    let swap_val = eval_res
        .iter()
        .find(|(k, _)| k == "swap_out")
        .map(|(_, v)| v.to_string());
    assert_eq!(swap_val.as_deref(), Some("2010"));

    let sc_bin = std::env::temp_dir().join(format!("bil_parity_sc_{}", std::process::id()));
    build_native_source(sc_src, &sc_bin).expect("native AOT build should succeed");
    let sc_out = Command::new(&sc_bin)
        .output()
        .expect("run native AOT binary");
    let _ = fs::remove_file(&sc_bin);
    assert!(
        sc_out.status.success(),
        "native AOT short-circuit/swap should exit 0: {:?}",
        sc_out
    );
    let sc_stdout = String::from_utf8_lossy(&sc_out.stdout);
    assert!(sc_stdout.contains("a = false"), "stdout: {}", sc_stdout);
    assert!(sc_stdout.contains("b = true"), "stdout: {}", sc_stdout);
    assert!(sc_stdout.contains("c = true"), "stdout: {}", sc_stdout);
    assert!(
        sc_stdout.contains("swap_out = 2010"),
        "stdout: {}",
        sc_stdout
    );

    // 2. Checked `sum` overflow in pipe stage must fail/panic in all 3 backends.
    let ov_src = "let ov: Int = [9223372036854775807, 1] |> sum()\n";
    let eval_err = run_source(ov_src, 0, false).expect_err("eval sum overflow must fail");
    let vm_err = run_vm_source(ov_src, 0).expect_err("vm sum overflow must fail");
    assert!(
        eval_err.contains("overflow") || eval_err.contains("Overflow"),
        "eval_err: {}",
        eval_err
    );
    assert!(
        vm_err.contains("overflow") || vm_err.contains("Overflow"),
        "vm_err: {}",
        vm_err
    );

    let ov_bin = std::env::temp_dir().join(format!("bil_parity_ov_{}", std::process::id()));
    build_native_source(ov_src, &ov_bin)
        .expect("native AOT build for overflow test should succeed");
    let ov_out = Command::new(&ov_bin)
        .output()
        .expect("run native AOT overflow binary");
    let _ = fs::remove_file(&ov_bin);
    assert!(
        !ov_out.status.success(),
        "native AOT pipe sum overflow must panic/exit non-zero"
    );
}

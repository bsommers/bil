//! End-to-end tests of the `bil` binary: exit codes and the verdicts printed to users.
//!
//! These run the real executable, so they also cover `src/cli.rs` and `src/main.rs`,
//! which the library-facade tests never reach.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIL: &str = env!("CARGO_BIN_EXE_bil");

/// A false contract whose only counterexamples are x = ±37, which bounded sampling misses.
/// Only the SMT solver can refute it.
const SMT_ONLY_REFUTABLE: &str = r#"
fn sq(x: Int) -> Int
  requires x * x == 1369
  ensures  result == 0
=
  if true -> 0 - x fi
"#;

fn scratch_dir(test: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("bil-cli-{}-{}", std::process::id(), test));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write_source(dir: &Path, src: &str) -> PathBuf {
    let path = dir.join("input.bil");
    fs::write(&path, src).unwrap();
    path
}

/// Writes an executable shell script that stands in for every SMT solver.
fn fake_solver(dir: &Path, body: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let path = dir.join("fake-solver");
    fs::write(&path, format!("#!/bin/sh\ncat >/dev/null\n{}\n", body)).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn bil(args: &[&str]) -> Output {
    Command::new(BIL).args(args).output().expect("spawn bil")
}

fn bil_with_solver(solver: &Path, args: &[&str]) -> Output {
    Command::new(BIL)
        .args(args)
        .env("BIL_Z3_PATH", solver)
        .env("BIL_CVC5_PATH", solver)
        .env("BIL_VAMPIRE_PATH", solver)
        .env("BIL_SOLVER_TIMEOUT_MS", "2000")
        .output()
        .expect("spawn bil")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn usage_errors_exit_nonzero() {
    assert_eq!(bil(&[]).status.code(), Some(1));
    assert_eq!(bil(&["frobnicate", "x.bil"]).status.code(), Some(1));
    assert_eq!(
        bil(&["verify", "/nonexistent/input.bil"]).status.code(),
        Some(1)
    );
}

/// Examples whose obligations are all proved exit 0. Examples with bounded-only
/// obligations exit 1 by default and 0 with `--allow-bounded`.
#[test]
fn verify_exit_code_on_every_example() {
    let bounded_only = ["gcd_refinement.bil", "smart_grid.bil"];
    for entry in fs::read_dir("examples").unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "bil") {
            continue;
        }
        let file = path.to_str().unwrap();
        let name = path.file_name().unwrap().to_str().unwrap();
        let strict = bil(&["verify", file]);
        if name == "rational.bil" {
            // Real-sorted VCs: z3 refutes them, but whether the proof certificate checker
            // accepts nonlinear Real proofs is solver/build dependent, so strict mode may
            // report them as bounded (1). Nothing may be refuted or error out otherwise.
            assert!(
                matches!(strict.status.code(), Some(0) | Some(1)),
                "{}:\n{}",
                name,
                stdout(&strict)
            );
            let lenient = bil(&["verify", file, "--allow-bounded"]);
            assert_eq!(lenient.status.code(), Some(0), "{}:\n{}", name, stdout(&lenient));
            continue;
        }
        let expected = if bounded_only.contains(&name) { 1 } else { 0 };
        assert_eq!(
            strict.status.code(),
            Some(expected),
            "{}:\n{}",
            name,
            stdout(&strict)
        );
        if expected == 1 {
            assert!(String::from_utf8_lossy(&strict.stderr).contains("--allow-bounded"));
        }
        let lenient = bil(&["verify", file, "--allow-bounded"]);
        assert_eq!(
            lenient.status.code(),
            Some(0),
            "{}:\n{}",
            name,
            stdout(&lenient)
        );
    }
}

#[test]
fn verify_exits_nonzero_on_bounded_counterexample() {
    let dir = scratch_dir("bounded-ce");
    let src = write_source(
        &dir,
        "fn f(x: Int) -> Int requires true ensures result == x + 1 = if true -> x fi\n",
    );
    let out = bil(&["verify", src.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
    assert!(stdout(&out).contains("[REFUTED]"));
}

#[test]
fn verify_exits_nonzero_on_false_lemma_and_never_proves_it() {
    let dir = scratch_dir("false-lemma");
    let src = write_source(
        &dir,
        "proof bogus() requires true ensures false { true }\n\
         fn f(x: Int) -> Int requires true ensures result == x + 1 = if true -> x fi\n",
    );
    let out = bil(&["verify", src.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{}", text);
    for line in text.lines().filter(|l| l.contains("`bogus`")) {
        assert!(
            !line.contains("PROVED"),
            "false lemma reported proved: {}",
            line
        );
    }
}

#[test]
fn verify_exits_nonzero_when_only_smt_finds_the_counterexample() {
    if bil::smt::find_solver_binary("z3").is_none() {
        eprintln!("skipping: z3 not installed");
        return;
    }
    let dir = scratch_dir("smt-only-ce");
    let src = write_source(&dir, SMT_ONLY_REFUTABLE);
    let out = bil(&["verify", src.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{}", text);
    assert!(
        text.lines()
            .any(|l| l.contains("Postcondition") && l.contains("[REFUTED]")),
        "{}",
        text
    );
    // The solver's model is shown as concrete values, not just "sat".
    assert!(
        text.contains("x = 37") || text.contains("x = -37"),
        "{}",
        text
    );
    assert!(!text.contains("SMT model: sat"), "{}", text);
}

#[test]
fn verify_json_exits_nonzero_on_refuted_obligation() {
    let dir = scratch_dir("json-refuted");
    let src = write_source(
        &dir,
        "fn f(x: Int) -> Int requires true ensures result == x + 1 = if true -> x fi\n",
    );
    let out = bil(&["verify", src.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(1));
    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert!(parsed.as_array().is_some_and(|a| !a.is_empty()));
}

/// A broken solver must never turn into PROVED. Each case is solver output that
/// a naive parser could misread as `unsat`.
#[test]
fn broken_solver_output_is_never_reported_as_proved() {
    let cases = [
        (
            "smtlib-error-then-unsat",
            "echo '(error \"boom\")'\necho unsat",
        ),
        ("crash-no-output", "exit 139"),
        (
            "garbage",
            "echo 'segmentation fault (core dumped) unsatisfiable?'",
        ),
        ("timeout", "sleep 5\necho unsat"),
        ("unsat-without-proof", "echo unsat"),
        (
            "forged-asserted-false-proof",
            "echo unsat\necho '((proof (asserted false)))'",
        ),
    ];
    for (name, body) in cases {
        let dir = scratch_dir(name);
        let solver = fake_solver(&dir, body);
        let src = write_source(&dir, SMT_ONLY_REFUTABLE);
        let out = bil_with_solver(&solver, &["verify", src.to_str().unwrap()]);
        let text = stdout(&out);
        for line in text.lines().filter(|l| l.contains("Postcondition")) {
            assert!(
                !line.contains("PROVED"),
                "case `{}`: broken solver produced a proof:\n{}",
                name,
                text
            );
        }
    }
}

/// A broken solver plus sampling that misses the counterexample leaves only
/// bounded evidence for a false contract, which must not exit 0 by default.
#[test]
fn verify_exits_nonzero_when_solver_fails_and_sampling_misses() {
    let dir = scratch_dir("bounded-only-exit");
    let solver = fake_solver(&dir, "echo '(error \"boom\")'");
    let src = write_source(&dir, SMT_ONLY_REFUTABLE);
    let out = bil_with_solver(&solver, &["verify", src.to_str().unwrap()]);
    assert_ne!(out.status.code(), Some(0), "{}", stdout(&out));
}

fn bil_no_external_solvers(args: &[&str]) -> Output {
    Command::new(BIL)
        .args(args)
        .env("BIL_Z3_PATH", "/nonexistent")
        .env("BIL_Z3", "/nonexistent")
        .env("CLIF2OL_Z3", "/nonexistent")
        .env("BIL_CVC5_PATH", "/nonexistent")
        .env("BIL_CVC5", "/nonexistent")
        .env("CLIF2OL_CVC5", "/nonexistent")
        .env("BIL_VAMPIRE_PATH", "/nonexistent")
        .env("BIL_VAMPIRE", "/nonexistent")
        .env("CLIF2OL_VAMPIRE", "/nonexistent")
        .env("BIL_SOLVER_DIR", "/nonexistent")
        .env("HOME", "/nonexistent")
        .env("PATH", "/nonexistent")
        .output()
        .expect("spawn bil")
}

#[test]
fn prover_auto_falls_back_to_bilz_and_bil_smt_when_no_external_solver_is_installed() {
    let dir = scratch_dir("auto-fallback-bilz");
    let valid_src = write_source(
        &dir,
        "fn inc(x: Int) -> Int requires x >= 0 ensures result > x = x + 1\n",
    );
    let out = bil_no_external_solvers(&["verify", valid_src.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{}", text);
    assert!(text.contains("[PROVED (by bilz)]"), "{}", text);
    assert!(!text.contains("vampire"), "{}", text);

    let out_bil_smt = bil_no_external_solvers(&[
        "verify",
        valid_src.to_str().unwrap(),
        "--prover",
        "bil-smt",
    ]);
    let text_bil_smt = stdout(&out_bil_smt);
    assert_eq!(out_bil_smt.status.code(), Some(0), "{}", text_bil_smt);
    assert!(
        text_bil_smt.contains("[PROVED (by bil-smt)]"),
        "{}",
        text_bil_smt
    );

    // Out-of-fragment query (nonlinear x * x == 1369) returns Unknown from bilz and bil-smt,
    // leaving only bounded evidence, which exits 1 unless --allow-bounded is passed.
    let nonlinear_src = write_source(&dir, SMT_ONLY_REFUTABLE);
    let out_nl = bil_no_external_solvers(&["verify", nonlinear_src.to_str().unwrap()]);
    assert_eq!(out_nl.status.code(), Some(1), "{}", stdout(&out_nl));
    assert!(stdout(&out_nl).contains("[BOUNDED"), "{}", stdout(&out_nl));
    assert!(!stdout(&out_nl).contains("vampire"), "{}", stdout(&out_nl));
}

#[test]
fn solve_and_bmc_exit_nonzero_when_no_verdict_is_produced() {
    let dir = scratch_dir("no-verdict-exit");
    // Out-of-fragment ontology axiom (nonlinear multiplication on Entity field)
    let nl_ont = write_source(
        &dir,
        "concept Box { side: Int }\n\
         concept Cube <: Box { vol: Int }\n\
         axiom NonLin: forall b in Box : b.side * b.side >= 0\n",
    );
    let nl_path = nl_ont.to_str().unwrap();

    // 1. `bil solve` on an out-of-fragment ontology with no external solver returns Unknown -> exit 1
    let solve_nl = bil_no_external_solvers(&["solve", nl_path]);
    let solve_nl_text = stdout(&solve_nl);
    assert_eq!(solve_nl.status.code(), Some(1), "{}", solve_nl_text);
    assert!(solve_nl_text.contains("no external solver found"), "{}", solve_nl_text);
    assert!(!solve_nl_text.contains("vampire"), "{}", solve_nl_text);

    // 2. `bil solve --subsumes` on an out-of-fragment ontology with no external solver returns Unknown -> exit 1
    let sub_nl = bil_no_external_solvers(&["solve", nl_path, "--subsumes", "Cube", "Box"]);
    let sub_nl_text = stdout(&sub_nl);
    assert_eq!(sub_nl.status.code(), Some(1), "{}", sub_nl_text);
    assert!(sub_nl_text.contains("Subsumption Unknown"), "{}", sub_nl_text);
    assert!(!sub_nl_text.contains("vampire"), "{}", sub_nl_text);

    // 3. `bil solve` with an explicitly requested missing solver returns Skipped -> exit 1
    let solve_skip = bil_no_external_solvers(&["solve", nl_path, "--prover", "z3"]);
    assert_eq!(solve_skip.status.code(), Some(1), "{}", stdout(&solve_skip));

    // 4. `bil model-check --bmc` on a system with nonlinear invariant returns INCONCLUSIVE -> exit 1 (text & json)
    let nl_sys = write_source(
        &dir,
        "system NonLinSys {\n\
           state x: Int = 2\n\
           invariant SqPos: x * x >= 0\n\
           terminal x == 4\n\
           transition x < 4 -> x := x + 1\n\
         }\n",
    );
    let sys_path = nl_sys.to_str().unwrap();
    let bmc_inc = bil_no_external_solvers(&["model-check", sys_path, "--bmc", "2"]);
    let bmc_text = stdout(&bmc_inc);
    assert_eq!(bmc_inc.status.code(), Some(1), "{}", bmc_text);
    assert!(bmc_text.contains("[BMC INCONCLUSIVE"), "{}", bmc_text);
    assert!(!bmc_text.contains("vampire"), "{}", bmc_text);

    let bmc_json = bil_no_external_solvers(&["model-check", sys_path, "--bmc=2", "--json"]);
    assert_eq!(bmc_json.status.code(), Some(1), "{}", stdout(&bmc_json));
}

#[test]
fn model_check_exit_codes_follow_violations() {
    let dir = scratch_dir("mc-exit");
    let bad = write_source(
        &dir,
        "system Bad { state n: Int = 0  invariant Small: n < 3  terminal n == 5  \
         transition n < 5 -> n := n + 1 }\n",
    );
    let out = bil(&["model-check", bad.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stdout(&out).contains("[VIOLATION]"));

    let json = bil(&["model-check", bad.to_str().unwrap(), "--json"]);
    assert_eq!(json.status.code(), Some(1));

    let good = dir.join("good.bil");
    fs::write(
        &good,
        "system Lin { state n: Int = 0  terminal n == 10  transition n < 10 -> n := n + 1 }\n",
    )
    .unwrap();
    let out = bil(&["model-check", good.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert!(stdout(&out).contains("[VERIFIED]"));
}

#[test]
fn model_check_truncation_is_not_reported_as_verified() {
    let dir = scratch_dir("mc-truncated");
    let src = write_source(
        &dir,
        "system Lin { state n: Int = 0  terminal n == 100  transition n < 100 -> n := n + 1 }\n",
    );
    let out = bil(&["model-check", src.to_str().unwrap(), "--max-states", "10"]);
    let text = stdout(&out);
    assert!(!text.contains("[VERIFIED]"), "{}", text);
    assert!(text.contains("INCOMPLETE"), "{}", text);
}

// Bad flag values and unknown flags must fail loudly. Silently ignoring them would
// run a different analysis than the one requested.

#[test]
fn model_check_rejects_unparseable_bmc_depth() {
    let dir = scratch_dir("bad-bmc");
    let src = write_source(
        &dir,
        "system Lin { state n: Int = 0  terminal n == 10  transition n < 10 -> n := n + 1 }\n",
    );
    let out = bil(&["model-check", src.to_str().unwrap(), "--bmc", "abc"]);
    assert_ne!(out.status.code(), Some(0), "{}", stdout(&out));
}

#[test]
fn model_check_rejects_unparseable_max_states() {
    let dir = scratch_dir("bad-max-states");
    let src = write_source(
        &dir,
        "system Lin { state n: Int = 0  terminal n == 10  transition n < 10 -> n := n + 1 }\n",
    );
    let out = bil(&["model-check", src.to_str().unwrap(), "--max-states", "1O0"]);
    assert_ne!(out.status.code(), Some(0), "{}", stdout(&out));
}

#[test]
fn unknown_flags_are_rejected() {
    let src = "examples/gcd_refinement.bil";
    for args in [
        ["verify", src, "--jsno"],
        ["model-check", src, "--bmcc"],
        ["vm", src, "--dump-bytcode"],
    ] {
        let out = bil(&args);
        assert_ne!(out.status.code(), Some(0), "{:?} was accepted", args);
    }
}

#[test]
fn invalid_flag_values_and_missing_values_are_rejected() {
    let src = "examples/gcd_refinement.bil";
    let cases: &[&[&str]] = &[
        &["run", src, "--seed"],
        &["run", src, "--seed", "x"],
        &["vm", src, "--seed", "-1"],
        &["verify", src, "--format", "xml"],
        &["solve", src, "--prover", "z4"],
        &["solve", src, "--subsumes", "OnlyOne"],
        &["dump-ir", src, "--level", "mir"],
        &["build", src, "-o"],
    ];
    for args in cases {
        let out = bil(args);
        assert_eq!(out.status.code(), Some(1), "{:?} was accepted", args);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("error:"),
            "{:?} gave no error message: {}",
            args,
            err
        );
    }
}

#[test]
fn valid_flags_are_still_accepted() {
    let dir = scratch_dir("valid-flags");
    let sys = write_source(
        &dir,
        "system Lin { state n: Int = 0  terminal n == 10  transition n < 10 -> n := n + 1 }\n",
    );
    let sys = sys.to_str().unwrap();
    let ex = "examples/gcd_refinement.bil";
    let cases: &[&[&str]] = &[
        &["model-check", sys, "--max-states", "1000", "--seed", "7"],
        &["model-check", sys, "--format", "json"],
        &["model-check", sys, "--format", "text"],
        &["model-check", sys, "--bmc", "2", "--prover", "bilz"],
        &["model-check", sys, "--bmc", "2", "--prover", "bil-smt"],
        &["verify", ex, "--prover", "bilz", "--allow-bounded"],
        &["verify", ex, "--prover", "bil-smt", "--allow-bounded"],
        &["solve", ex, "--prover", "bil-smt"],
        &["run", ex, "--seed", "7", "--trace"],
        &["vm", ex, "--seed", "7", "--dump-bytecode"],
        &["dump-ir", ex, "--level", "lir"],
        &["check", ex],
    ];
    for args in cases {
        let out = bil(args);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn oversized_source_file_is_rejected_before_reading_it_all() {
    let dir = scratch_dir("oversized");
    let path = dir.join("huge.bil");
    // 16 MiB of comment plus one byte: just over the cap.
    let mut src = String::from("// ");
    src.push_str(&"a".repeat(16 * 1024 * 1024 - 2));
    fs::write(&path, src).unwrap();
    let out = bil(&["check", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("exceeds maximum size"), "{err}");
}

#[test]
fn endless_input_stream_is_rejected_instead_of_exhausting_memory() {
    let out = Command::new(BIL)
        .args(["check", "/dev/zero"])
        .output()
        .expect("spawn bil");
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("exceeds maximum size"), "{err}");
}

#[test]
fn source_at_the_size_cap_is_still_accepted() {
    let dir = scratch_dir("at-cap");
    let path = dir.join("big.bil");
    let mut src = String::from("let x = 1\n// ");
    src.push_str(&"a".repeat(16 * 1024 * 1024 - src.len()));
    assert_eq!(src.len(), 16 * 1024 * 1024);
    fs::write(&path, src).unwrap();
    let out = bil(&["check", path.to_str().unwrap()]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

const TRIVIAL_PROGRAM: &str = "let x: Int = 1\n";

#[test]
fn build_rejects_a_rustc_override_that_is_not_a_file() {
    let dir = scratch_dir("rustc-missing");
    let src = write_source(&dir, TRIVIAL_PROGRAM);
    let out_bin = dir.join("out");
    for (var, value) in [
        ("BIL_RUSTC_PATH", dir.join("no-such-rustc")),
        ("RUSTC", dir.clone()), // a directory is not a compiler
    ] {
        let out = Command::new(BIL)
            .args([
                "build",
                src.to_str().unwrap(),
                "-o",
                out_bin.to_str().unwrap(),
            ])
            .env_remove("BIL_RUSTC_PATH")
            .env_remove("RUSTC")
            .env(var, &value)
            .output()
            .expect("spawn bil");
        assert_eq!(out.status.code(), Some(1), "{var}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains(var) && err.contains("is not a file"),
            "{var}: {err}"
        );
        assert!(!out_bin.exists(), "{var}: no binary may be produced");
    }
}

#[test]
fn build_trims_whitespace_around_the_rustc_override() {
    let dir = scratch_dir("rustc-trim");
    let src = write_source(&dir, TRIVIAL_PROGRAM);
    let marker = dir.join("invoked");
    let fake = fake_rustc(&dir, &marker);
    let out = Command::new(BIL)
        .args([
            "build",
            src.to_str().unwrap(),
            "-o",
            dir.join("out").to_str().unwrap(),
        ])
        .env_remove("RUSTC")
        .env("BIL_RUSTC_PATH", format!("  {}\n", fake.display()))
        .output()
        .expect("spawn bil");
    assert!(
        marker.exists(),
        "padded override must still run the fake rustc: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A stand-in compiler that records it ran and then fails.
fn fake_rustc(dir: &Path, marker: &Path) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let path = dir.join("fake-rustc");
    fs::write(
        &path,
        format!("#!/bin/sh\ntouch '{}'\nexit 1\n", marker.display()),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

#[test]
fn rational_example_checks_runs_and_is_rejected_by_emit_verus() {
    let file = "examples/rational.bil";
    let check = bil(&["check", file]);
    assert_eq!(check.status.code(), Some(0), "{}", stdout(&check));

    let run = bil(&["run", file]);
    assert_eq!(run.status.code(), Some(0), "{}", stdout(&run));
    let out = stdout(&run);
    assert!(out.contains("sum = 5/6"), "{out}");
    assert!(out.contains("tax = 41979/20000"), "{out}");

    let vm = bil(&["vm", file]);
    assert_eq!(vm.status.code(), Some(0), "{}", stdout(&vm));
    assert!(stdout(&vm).contains("quot = 3/2"));

    let verus = bil(&["emit-verus", file]);
    assert_ne!(verus.status.code(), Some(0));
    let err = String::from_utf8_lossy(&verus.stderr);
    assert!(err.contains("`Rat`") && err.contains("unsound"), "{err}");
}

#[test]
fn rational_overflow_and_division_by_zero_exit_nonzero() {
    let dir = scratch_dir("rat-errors");
    let src = write_source(&dir, "let z = rat(1, 2) / rat(0, 1)\n");
    let out = bil(&["run", src.to_str().unwrap()]);
    assert_ne!(out.status.code(), Some(0));
    let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
    assert!(text.contains("Rational division by zero"), "{text}");
}

#[test]
fn verify_gcd_refinement_proves_loop_invariants_and_variants_end_to_end() {
    let out_bil = bil(&[
        "verify",
        "examples/gcd_refinement.bil",
        "--prover",
        "bil-smt",
        "--allow-bounded",
    ]);
    let text_bil = stdout(&out_bil);
    assert_eq!(out_bil.status.code(), Some(0), "{text_bil}");
    for needle in [
        "[PROVED (by bil-smt)] fn `gcd` — do..od Invariant Initialization",
        "[PROVED (by bil-smt)] fn `gcd` — do..od Invariant Preservation Branch #1",
        "[PROVED (by bil-smt)] fn `gcd` — do..od Invariant Preservation Branch #2",
        "[PROVED (by bil-smt)] fn `gcd` — do..od Variant Non-Negativity Branch #1",
        "[PROVED (by bil-smt)] fn `gcd` — do..od Variant Strict Decrease Branch #1",
        "[PROVED (by bil-smt)] fn `gcd` — do..od Variant Non-Negativity Branch #2",
        "[PROVED (by bil-smt)] fn `gcd` — do..od Variant Strict Decrease Branch #2",
    ] {
        assert!(text_bil.contains(needle), "missing `{needle}` in:\n{text_bil}");
    }

    let out_bilz = bil(&[
        "verify",
        "examples/gcd_refinement.bil",
        "--prover",
        "bilz",
        "--allow-bounded",
    ]);
    let text_bilz = stdout(&out_bilz);
    assert_eq!(out_bilz.status.code(), Some(0), "{text_bilz}");
    for needle in [
        "[PROVED (by bilz)] fn `gcd` — do..od Invariant Initialization",
        "[PROVED (by bilz)] fn `gcd` — do..od Invariant Preservation Branch #1",
        "[PROVED (by bilz)] fn `gcd` — do..od Invariant Preservation Branch #2",
        "[PROVED (by bilz)] fn `gcd` — do..od Variant Non-Negativity Branch #1",
        "[PROVED (by bilz)] fn `gcd` — do..od Variant Strict Decrease Branch #1",
        "[PROVED (by bilz)] fn `gcd` — do..od Variant Non-Negativity Branch #2",
        "[PROVED (by bilz)] fn `gcd` — do..od Variant Strict Decrease Branch #2",
    ] {
        assert!(
            text_bilz.contains(needle),
            "missing `{needle}` in:\n{text_bilz}"
        );
    }

    if bil::smt::find_solver_binary("z3").is_some() {
        let out_z3 = bil(&[
            "verify",
            "examples/gcd_refinement.bil",
            "--prover",
            "z3",
            "--allow-bounded",
        ]);
        let text_z3 = stdout(&out_z3);
        assert_eq!(out_z3.status.code(), Some(0), "{text_z3}");
        for needle in [
            "[PROVED (by z3)] fn `gcd` — do..od Invariant Initialization",
            "[PROVED (by z3)] fn `gcd` — do..od Invariant Preservation Branch #1",
            "[PROVED (by z3)] fn `gcd` — do..od Invariant Preservation Branch #2",
            "[PROVED (by z3)] fn `gcd` — do..od Variant Strict Decrease Branch #1",
            "[PROVED (by z3)] fn `gcd` — do..od Variant Strict Decrease Branch #2",
            "fn `gcd` — do..od Exit Correctness",
        ] {
            assert!(text_z3.contains(needle), "missing `{needle}` in:\n{text_z3}");
        }
    }

    // A pure do..od program with a recursive invariant and a Bool-state loop must exit 0
    // strictly (without `--allow-bounded`) under both default auto (z3) and standalone bil-smt.
    let dir = scratch_dir("do-od-strict-proved");
    let src = write_source(
        &dir,
        "fn gcd_val(u: Int, v: Int) -> Int variant max(0, u + v) =\n\
           if u <= 0 || v <= 0 -> 0\n\
           [] u > 0 && v > 0 && u == v -> u\n\
           [] u > 0 && v > 0 && u > v -> gcd_val(u - v, v)\n\
           [] u > 0 && v > 0 && v > u -> gcd_val(u, v - u)\n\
           fi\n\
         fn gcd_pure(a: Int, b: Int) -> Int\n\
           requires a > 0 && b > 0\n\
           ensures  result > 0 && result == gcd_val(a, b)\n\
         =\n\
           do x = a, y = b\n\
             invariant x > 0 && y > 0 && gcd_val(x, y) == gcd_val(a, b)\n\
             variant   x + y\n\
           :\n\
             x > y -> x := x - y\n\
           [] y > x -> y := y - x\n\
           od\n\
           then x\n\
         fn countdown_flag(n: Int) -> Bool\n\
           requires n >= 0\n\
           ensures  result == true\n\
         =\n\
           do i = n, done = (n == 0)\n\
             invariant i >= 0 && (done == (i == 0))\n\
             variant   i\n\
           :\n\
             !done -> i := i - 1, done := (i - 1 == 0)\n\
           od\n\
           then done\n",
    );
    let strict_auto = bil(&["verify", src.to_str().unwrap()]);
    assert_eq!(strict_auto.status.code(), Some(0), "{}", stdout(&strict_auto));
    let strict_bil = bil(&["verify", src.to_str().unwrap(), "--prover", "bil-smt"]);
    assert_eq!(strict_bil.status.code(), Some(0), "{}", stdout(&strict_bil));
}

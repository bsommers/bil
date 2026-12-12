//! Phase 2.1 (`SOL-201`, `SOL-205`): `bilz` backend integration & `bilz` vs `z3` differential gate.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

use bil::check_source;
use bil::model_check::symbolic_bmc_program;
use bil::smt::{find_solver_binary, parse_smt_model, BilzSolver, Prover, SolverBackend, Verdict};
use bil::wp::verify_program_with_prover;

const BIL: &str = env!("CARGO_BIN_EXE_bil");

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
        .expect("spawn bil without external solvers")
}

fn collect_bil_files(dir: &str) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {dir}: {e}"))
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "bil"))
        .collect();
    files.sort();
    files
}

#[test]
fn bilz_solver_backend_unit_and_reasons() {
    let solver = BilzSolver;
    assert_eq!(solver.name(), "bilz");

    let unsat = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 5))\n(assert (< x 5))\n(check-sat)\n";
    let res_u = solver.check(unsat);
    assert_eq!(res_u.prover, "bilz");
    assert_eq!(res_u.verdict, Verdict::Inconsistent);

    let sat = "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(assert (= (+ x y) 7))\n(assert (> x 3))\n(check-sat)\n(get-model)\n";
    let res_s = solver.check(sat);
    assert_eq!(res_s.prover, "bilz");
    assert_eq!(res_s.verdict, Verdict::Consistent);
    assert!(
        parse_smt_model(&res_s.stdout).is_some(),
        "expected parseable model from bilz:\n{}",
        res_s.stdout
    );

    let nl = "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(assert (= (* x y) 12))\n(check-sat)\n";
    let res_n = solver.check(nl);
    assert_eq!(res_n.prover, "bilz");
    assert_eq!(res_n.verdict, Verdict::Unknown);
    assert!(
        res_n.detail.contains("out-of-fragment:nonlinear-mul"),
        "expected nonlinear-mul reason, got: {}",
        res_n.detail
    );
}

#[test]
fn bilz_zero_external_solvers_verifies_domains_and_bmc() {
    let domain_files = collect_bil_files("examples/domains");
    assert!(
        domain_files.len() >= 14,
        "expected >= 14 domain examples, found {}",
        domain_files.len()
    );

    std::thread::scope(|scope| {
        for path in &domain_files {
            scope.spawn(move || {
                let p = path.to_str().unwrap();

                // Default `--prover auto` without external solvers verifies every domain model 100%,
                // using `bilz` on all in-fragment obligations and falling back to `bil-smt` for
                // quantified Entity axioms (e.g. `se_site_valid` in `semiconductor_se_spe.bil`).
                let auto_out = bil_no_external_solvers(&["verify", p]);
                let auto_text = format!(
                    "{}{}",
                    String::from_utf8_lossy(&auto_out.stdout),
                    String::from_utf8_lossy(&auto_out.stderr)
                );
                assert_eq!(
                    auto_out.status.code(),
                    Some(0),
                    "auto verify {p} failed without external solvers:\n{auto_text}"
                );
                assert!(
                    auto_text.contains("[PROVED (by bilz)]"),
                    "auto verify {p} missing PROVED (by bilz):\n{auto_text}"
                );
                assert!(
                    !auto_text.contains("BOUNDED") && !auto_text.contains("REFUTED"),
                    "auto verify {p} unexpected bounded/refuted:\n{auto_text}"
                );

                // Explicit `--prover bilz` proves all 13 quantifier-free domain models strictly,
                // and proves 24/25 obligations on `semiconductor_se_spe.bil` while declining the
                // quantified `SeThicknessNonNegative` axiom.
                let is_se_spe = p.ends_with("semiconductor_se_spe.bil");
                let bilz_args: &[&str] = if is_se_spe {
                    &["verify", p, "--prover", "bilz", "--allow-bounded"]
                } else {
                    &["verify", p, "--prover", "bilz"]
                };
                let bilz_out = bil_no_external_solvers(bilz_args);
                let bilz_text = format!(
                    "{}{}",
                    String::from_utf8_lossy(&bilz_out.stdout),
                    String::from_utf8_lossy(&bilz_out.stderr)
                );
                assert_eq!(
                    bilz_out.status.code(),
                    Some(0),
                    "{bilz_args:?} failed without external solvers:\n{bilz_text}"
                );
                assert!(
                    bilz_text.contains("[PROVED (by bilz)]"),
                    "{bilz_args:?} missing PROVED (by bilz):\n{bilz_text}"
                );
                if !is_se_spe {
                    assert!(
                        !bilz_text.contains("BOUNDED") && !bilz_text.contains("REFUTED"),
                        "{bilz_args:?} unexpected bounded/refuted:\n{bilz_text}"
                    );
                }
            });
        }
    });

    for bmc_path in [
        "examples/domains/control_antiwindup_pi.bil",
        "examples/domains/process_safety_reactor.bil",
    ] {
        let out = bil_no_external_solvers(&[
            "model-check",
            bmc_path,
            "--bmc",
            "5",
            "--prover",
            "bilz",
        ]);
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            out.status.code(),
            Some(0),
            "bmc --prover bilz {bmc_path} failed:\n{combined}"
        );
        assert!(
            combined.contains("[BMC PROVED SAFE (k=5)] Prover `bilz`"),
            "bmc --prover bilz {bmc_path} missing label:\n{combined}"
        );
    }
}

#[test]
fn bilz_vs_z3_differential_gate() {
    if find_solver_binary("z3").is_none() {
        println!("z3: skipped (differential gate requires z3)");
        return;
    }

    let mut all_files = collect_bil_files("examples");
    all_files.extend(collect_bil_files("examples/domains"));
    all_files.extend(collect_bil_files("examples/domains/seeded_bugs"));

    let mut total_obs = 0usize;
    let mut bilz_proved = 0usize;
    let mut bilz_refuted = 0usize;
    let mut bilz_unknown = 0usize;
    let mut bmc_total = 0usize;
    let mut bmc_agreed = 0usize;
    let mut z3_checked = 0usize;
    let mut disagreements = 0usize;

    for path in &all_files {
        let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        let (program, ontology, _) =
            check_source(&src).unwrap_or_else(|e| panic!("check {}: {e}", path.display()));

        let obs_bilz = verify_program_with_prover(&program, &ontology, Prover::Bilz);
        let obs_z3 = verify_program_with_prover(&program, &ontology, Prover::Z3);
        assert_eq!(
            obs_bilz.len(),
            obs_z3.len(),
            "obligation count mismatch on {}",
            path.display()
        );

        for (ob_b, ob_z) in obs_bilz.iter().zip(obs_z3.iter()) {
            total_obs += 1;
            match ob_b.smt_verdict {
                Some(Verdict::Inconsistent) => bilz_proved += 1,
                Some(Verdict::Consistent) => bilz_refuted += 1,
                _ => bilz_unknown += 1,
            }
            if let (Some(vb), Some(vz)) = (ob_b.smt_verdict, ob_z.smt_verdict) {
                match (vb, vz) {
                    (Verdict::Inconsistent, Verdict::Inconsistent)
                    | (Verdict::Consistent, Verdict::Consistent) => {
                        z3_checked += 1;
                    }
                    (Verdict::Inconsistent, Verdict::Consistent)
                    | (Verdict::Consistent, Verdict::Inconsistent) => {
                        disagreements += 1;
                        eprintln!(
                            "DISAGREEMENT {} fn `{}` ({}): bilz={:?} z3={:?}",
                            path.display(),
                            ob_b.fn_name,
                            ob_b.kind,
                            vb,
                            vz
                        );
                    }
                    _ => {}
                }
            }
        }

        let bmc_b = symbolic_bmc_program(&program, &ontology, 5, Prover::Bilz);
        let bmc_z = symbolic_bmc_program(&program, &ontology, 5, Prover::Z3);
        assert_eq!(bmc_b.len(), bmc_z.len());
        for (rb, rz) in bmc_b.iter().zip(bmc_z.iter()) {
            bmc_total += 1;
            match (rb.verdict, rz.verdict) {
                (Verdict::Inconsistent, Verdict::Inconsistent)
                | (Verdict::Consistent, Verdict::Consistent) => {
                    bmc_agreed += 1;
                }
                (Verdict::Inconsistent, Verdict::Consistent)
                | (Verdict::Consistent, Verdict::Inconsistent) => {
                    disagreements += 1;
                    eprintln!(
                        "BMC DISAGREEMENT {} system `{}`: bilz={:?} z3={:?}",
                        path.display(),
                        rb.system_name,
                        rb.verdict,
                        rz.verdict
                    );
                }
                _ => {}
            }
        }
    }

    println!(
        "bilz-vs-z3 files={} total_obs={total_obs} bilz_unsat={bilz_proved} bilz_sat={bilz_refuted} bilz_unknown={bilz_unknown} z3_checked={z3_checked} bmc_agreed={bmc_agreed}/{bmc_total} disagreements={disagreements}",
        all_files.len()
    );
    assert_eq!(disagreements, 0, "bilz vs z3 soundness disagreements must be 0");
    assert!(bilz_proved > 0, "expected bilz to prove > 0 obligations");
}

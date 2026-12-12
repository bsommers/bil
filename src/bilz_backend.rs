//! In-process `bilz` SMT solver adapter implementing [`crate::smt::SolverBackend`].

use std::env;
use std::time::{Duration, Instant};

use crate::smt::{ProverResult, SolverBackend, Verdict};

pub struct BilzSolver;

impl SolverBackend for BilzSolver {
    fn name(&self) -> &str {
        "bilz"
    }

    fn check(&self, smt2_input: &str) -> ProverResult {
        run_bilz(smt2_input)
    }
}

/// Runs `smt2_input` in-process through `bilz`, executing every `(check-sat)` in script order
/// and rendering `(get-model)` outputs when requested.
pub fn run_bilz(smt2_input: &str) -> ProverResult {
    let start = Instant::now();
    let timeout_ms: u64 = env::var("BIL_SOLVER_TIMEOUT_MS")
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(5_000);
    let opts = bilz::Options {
        timeout: Some(Duration::from_millis(timeout_ms)),
        ..bilz::Options::default()
    };

    let script = match bilz::smt2::parse_script(smt2_input) {
        Ok(s) => s,
        Err(e) => {
            return ProverResult {
                prover: "bilz".to_string(),
                verdict: Verdict::Unknown,
                stdout: "unknown\n".to_string(),
                stderr: String::new(),
                elapsed_ms: start.elapsed().as_millis(),
                detail: format!("bilz parse error: {e}"),
            };
        }
    };

    let mut q_idx = 0usize;
    let mut last_outcome: Option<bilz::Outcome> = None;
    let mut first_verdict: Option<(Verdict, String)> = None;
    let mut stdout = String::new();

    for cmd in &script.commands {
        match cmd {
            bilz::smt2::Command::CheckSat => {
                if let Some(query) = script.queries().get(q_idx) {
                    let outcome = bilz::solve_single_query(&script, query, &opts);
                    q_idx += 1;
                    stdout.push_str(&format!("{}\n", outcome.verdict));

                    let (v, detail) = match outcome.verdict {
                        bilz::Verdict::Sat => (
                            Verdict::Consistent,
                            "bilz found satisfying model (sat)".to_string(),
                        ),
                        bilz::Verdict::Unsat => (
                            Verdict::Inconsistent,
                            "bilz proved unsatisfiable (unsat)".to_string(),
                        ),
                        bilz::Verdict::Unknown => {
                            let r = outcome
                                .reason
                                .as_ref()
                                .map(ToString::to_string)
                                .unwrap_or_else(|| "unknown".to_string());
                            (Verdict::Unknown, format!("bilz inconclusive ({r})"))
                        }
                    };
                    if first_verdict.is_none() {
                        first_verdict = Some((v, detail));
                    }
                    last_outcome = Some(outcome);
                }
            }
            bilz::smt2::Command::GetModel => {
                if let Some(ref outcome) = last_outcome {
                    if let Some(ref model) = outcome.model {
                        stdout.push_str(&bilz::format_model_smt2(model));
                        stdout.push('\n');
                    }
                }
            }
            _ => {}
        }
    }

    let (verdict, detail) = first_verdict
        .unwrap_or_else(|| (Verdict::Unknown, "bilz no check-sat command".to_string()));
    if stdout.is_empty() {
        stdout.push_str("unknown\n");
    }

    ProverResult {
        prover: "bilz".to_string(),
        verdict,
        stdout,
        stderr: String::new(),
        elapsed_ms: start.elapsed().as_millis(),
        detail,
    }
}

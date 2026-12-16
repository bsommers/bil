pub use crate::bil_smt::{instantiate_entity_quantifiers, run_bil_smt, OutOfFragment};
pub use crate::bilz_backend::{run_bilz, BilzSolver};
pub use crate::proof_check::{
    check_z3_proof, check_z3_proof_batch, verify_z3_unsat_script, ProofCheckError, ProofSummary,
};
use crate::ast::*;
use crate::ontology::OntologyRegistry;
use serde::Serialize;
use std::collections::BTreeSet;
use std::env;
use std::fmt;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

/// Tri-state verdict model ported from `clif2OntoLogic/verify/prover.py` (ADR 0002)
/// and `OntoLogic/src/Solver.hs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Verdict {
    /// Satisfiable (`sat` in Z3/CVC5 or model found by Mace4)
    Consistent,
    /// Unsatisfiable (`unsat` in Z3/CVC5 or refutation found by Prover9)
    Inconsistent,
    /// Timeout, resource limit, or inconclusive search
    Unknown,
    /// Prover binary not installed on host
    Skipped,
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Verdict::Consistent => write!(f, "consistent (SAT)"),
            Verdict::Inconsistent => write!(f, "inconsistent (UNSAT)"),
            Verdict::Unknown => write!(f, "unknown"),
            Verdict::Skipped => write!(f, "skipped"),
        }
    }
}

/// Comparative solver agreement outcome ported from `clif2OntoLogic/verify/comparator.py` (VERIFY-04)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum AgreementOutcome {
    /// Both bounded model finder and unbounded SMT solver agree
    Match,
    /// One or both solvers returned Unknown
    Inconclusive,
    /// Critical disagreement between solvers (SAT vs UNSAT)
    Disagreement,
    /// External solver binary not installed
    Skipped,
}

impl fmt::Display for AgreementOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AgreementOutcome::Match => write!(f, "MATCH"),
            AgreementOutcome::Inconclusive => write!(f, "INCONCLUSIVE"),
            AgreementOutcome::Disagreement => write!(f, "DISAGREEMENT"),
            AgreementOutcome::Skipped => write!(f, "SKIPPED"),
        }
    }
}

/// Supported automated theorem prover backends (`OntoLogic/src/Solver.hs` + `clif2OntoLogic`)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prover {
    Z3,
    Cvc5,
    Vampire,
    Bilz,
    BilSmt,
    Auto,
}

impl Prover {
    pub fn parse(s: &str) -> Self {
        match s.to_ascii_lowercase().as_str() {
            "z3" => Prover::Z3,
            "cvc5" => Prover::Cvc5,
            "vampire" => Prover::Vampire,
            "bilz" => Prover::Bilz,
            "bil-smt" => Prover::BilSmt,
            _ => Prover::Auto,
        }
    }

    pub fn name(&self) -> &'static str {
        match self {
            Prover::Z3 => "z3",
            Prover::Cvc5 => "cvc5",
            Prover::Vampire => "vampire",
            Prover::Bilz => "bilz",
            Prover::BilSmt => "bil-smt",
            Prover::Auto => "auto(bilz->z3->cvc5->vampire->bil-smt)",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProverResult {
    pub prover: String,
    pub verdict: Verdict,
    pub stdout: String,
    pub stderr: String,
    pub elapsed_ms: u128,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubsumptionResult {
    Subsumed { prover: String },
    NotSubsumed { prover: String, witness: String },
    Unknown { detail: String },
}

/// Resolves an external solver binary using configurable resolution order:
/// 1. `BIL_<NAME>_PATH`, `BIL_<NAME>`, or `CLIF2OL_<NAME>` environment variable
/// 2. `BIL_SOLVER_DIR/<name>` directory override
/// 3. `~/.local/bin/<name>`
/// 4. `PATH` lookup
pub fn find_solver_binary(name: &str) -> Option<PathBuf> {
    let upper = name.to_ascii_uppercase().replace('-', "_");
    for env_key in [
        format!("BIL_{}_PATH", upper),
        format!("BIL_{}", upper),
        format!("CLIF2OL_{}", upper),
    ] {
        if let Ok(val) = env::var(&env_key) {
            let p = PathBuf::from(val.trim());
            if p.is_file() {
                return Some(p);
            }
        }
    }

    if let Ok(dir) = env::var("BIL_SOLVER_DIR") {
        let candidate = Path::new(dir.trim()).join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }

    if let Ok(home) = env::var("HOME") {
        let local_bin = Path::new(&home).join(".local/bin").join(name);
        if local_bin.is_file() {
            return Some(local_bin);
        }
    }

    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join(name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }

    None
}

/// Pluggable SMT solver backend port (`ProcessSolver` for real Z3/CVC5/Vampire subprocesses,
/// `MockSolver` for deterministic unit tests without external solver binaries).
pub trait SolverBackend: Send + Sync {
    fn name(&self) -> &str;
    fn check(&self, smt2_input: &str) -> ProverResult;
}

pub struct ProcessSolver {
    pub prover: Prover,
}

impl SolverBackend for ProcessSolver {
    fn name(&self) -> &str {
        match self.prover {
            Prover::Z3 => "z3",
            Prover::Cvc5 => "cvc5",
            Prover::Vampire => "vampire",
            Prover::Bilz => "bilz",
            Prover::BilSmt => "bil-smt",
            Prover::Auto => "auto",
        }
    }

    fn check(&self, smt2_input: &str) -> ProverResult {
        run_smt_prover(self.prover, smt2_input)
    }
}

pub struct BilSmtSolver;

impl SolverBackend for BilSmtSolver {
    fn name(&self) -> &str {
        "bil-smt"
    }

    fn check(&self, smt2_input: &str) -> ProverResult {
        run_bil_smt(smt2_input)
    }
}

pub struct MockSolver {
    pub solver_name: String,
    pub handler: fn(&str) -> Verdict,
}

impl SolverBackend for MockSolver {
    fn name(&self) -> &str {
        &self.solver_name
    }

    fn check(&self, smt2_input: &str) -> ProverResult {
        let verdict = (self.handler)(smt2_input);
        ProverResult {
            prover: self.solver_name.clone(),
            verdict,
            stdout: String::new(),
            stderr: String::new(),
            elapsed_ms: 0,
            detail: format!("mock {} returned {:?}", self.solver_name, verdict),
        }
    }
}

/// Runs raw SMT-LIB2 input through the selected solver backend (`OntoLogic/Solver.hs::runProver`
/// + `clif2OntoLogic/verify/prover.py::run_z3`).
pub fn run_smt_prover(prover: Prover, smt2_input: &str) -> ProverResult {
    match prover {
        Prover::Z3 => run_single_binary(
            "z3",
            &["-in", "-T:5"],
            smt2_input,
        ),
        Prover::Cvc5 => run_single_binary(
            "cvc5",
            &["--lang=smt2", "--produce-models", "--tlimit=5000", "-"],
            smt2_input,
        ),
        Prover::Vampire => run_single_binary(
            "vampire",
            &["--input_syntax", "smtlib2", "--mode", "smtcomp", "-t", "5"],
            smt2_input,
        ),
        Prover::Bilz => run_bilz(smt2_input),
        Prover::BilSmt => run_bil_smt(smt2_input),
        Prover::Auto => {
            let bilz_res = run_smt_prover(Prover::Bilz, smt2_input);
            if bilz_res.verdict != Verdict::Unknown && bilz_res.verdict != Verdict::Skipped {
                return bilz_res;
            }
            let z3_res = run_smt_prover(Prover::Z3, smt2_input);
            if z3_res.verdict != Verdict::Skipped {
                return z3_res;
            }
            let cvc5_res = run_smt_prover(Prover::Cvc5, smt2_input);
            if cvc5_res.verdict != Verdict::Skipped {
                return cvc5_res;
            }
            let vamp_res = run_smt_prover(Prover::Vampire, smt2_input);
            if vamp_res.verdict != Verdict::Skipped {
                return vamp_res;
            }
            let mut bil_res = run_smt_prover(Prover::BilSmt, smt2_input);
            if bil_res.verdict == Verdict::Unknown {
                bil_res.detail = format!(
                    "{}; {} (no external solver found)",
                    bilz_res.detail, bil_res.detail
                );
            }
            bil_res
        }
    }
}

/// Executes multiple refutation assertions `(not VC_i)` in a single incremental `(push 1)` / `(pop 1)`
/// solver session sharing `base_theory` so ontology sorts and axioms are parsed only once.
pub fn run_smt_incremental_batch(
    prover: Prover,
    base_theory: &str,
    refutation_assertions: &[String],
) -> Option<Vec<Verdict>> {
    run_smt_incremental_batch_with_prover(prover, base_theory, refutation_assertions)
        .map(|(_, verdicts)| verdicts)
}

/// Executes multiple refutation assertions `(not VC_i)` in a single incremental `(push 1)` / `(pop 1)`
/// solver session and returns `(prover_name, verdicts)`.
pub fn run_smt_incremental_batch_with_prover(
    prover: Prover,
    base_theory: &str,
    refutation_assertions: &[String],
) -> Option<(String, Vec<Verdict>)> {
    if refutation_assertions.is_empty() {
        return Some((prover.name().to_string(), Vec::new()));
    }
    let mut script = String::from(base_theory);
    if !script.ends_with('\n') {
        script.push('\n');
    }
    for assertion in refutation_assertions {
        script.push_str("(push 1)\n");
        script.push_str(&format!("(assert {})\n", assertion));
        script.push_str("(check-sat)\n");
        script.push_str("(pop 1)\n");
    }
    let res = if prover == Prover::Auto {
        let bilz_res = run_smt_prover(Prover::Bilz, &script);
        let bilz_ok = !bilz_res.stdout.contains("(error")
            && !bilz_res.stderr.contains("(error")
            && {
                let mut count = 0usize;
                let mut any_unknown = false;
                for line in bilz_res.stdout.lines().map(str::trim).filter(|l| !l.is_empty()) {
                    match line {
                        "unsat" | "sat" => count += 1,
                        "unknown" => {
                            any_unknown = true;
                            break;
                        }
                        _ => {}
                    }
                }
                !any_unknown && count == refutation_assertions.len()
            };
        if bilz_ok {
            bilz_res
        } else {
            // Keep the batch in z3: it proves some quantified queries incrementally that
            // it reports `unknown` for one at a time. Without z3 this is `Skipped`.
            run_smt_prover(Prover::Z3, &script)
        }
    } else {
        run_smt_prover(prover, &script)
    };
    if res.verdict == Verdict::Skipped || res.stdout.contains("(error") || res.stderr.contains("(error") {
        return None;
    }
    let mut verdicts = Vec::new();
    for line in res.stdout.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if line == "unsat" {
            verdicts.push(Verdict::Inconsistent);
        } else if line == "sat" {
            verdicts.push(Verdict::Consistent);
        } else if line == "unknown" {
            verdicts.push(Verdict::Unknown);
        }
    }
    if verdicts.len() == refutation_assertions.len() {
        let unsat_count = verdicts
            .iter()
            .filter(|&&v| v == Verdict::Inconsistent)
            .count();
        if res.prover == "z3" && unsat_count > 0 {
            let mut proof_script = String::from("(set-option :produce-proofs true)\n");
            proof_script.push_str(base_theory);
            if !proof_script.ends_with('\n') {
                proof_script.push('\n');
            }
            for (assertion, &v) in refutation_assertions.iter().zip(verdicts.iter()) {
                if v == Verdict::Inconsistent {
                    proof_script.push_str("(push 1)\n");
                    proof_script.push_str(&format!("(assert {})\n", assertion));
                    proof_script.push_str("(check-sat)\n(get-proof)\n(pop 1)\n");
                }
            }
            let proof_res = run_smt_prover(Prover::Z3, &proof_script);
            if check_z3_proof_batch(&proof_script, &proof_res.stdout, unsat_count).is_err() {
                for v in &mut verdicts {
                    if *v == Verdict::Inconsistent {
                        *v = Verdict::Unknown;
                    }
                }
            }
        }
        Some((res.prover, verdicts))
    } else {
        None
    }
}

/// Re-runs a refutation script that came back `sat` with `(get-model)` appended, on the same solver,
/// and replaces `res.stdout` with the model so `decide_status` can show concrete values.
/// The original script is left untouched (`(get-model)` after `unsat` is an error on z3).
pub fn attach_model(mut res: ProverResult, script: &str) -> ProverResult {
    if res.verdict != Verdict::Consistent {
        return res;
    }
    let with_model = format!("{}(get-model)\n", script);
    let model_res = run_smt_prover(Prover::parse(&res.prover), &with_model);
    if model_res.verdict == Verdict::Consistent && parse_smt_model(&model_res.stdout).is_some() {
        res.stdout = model_res.stdout;
    }
    res
}

/// Extracts constant definitions `(define-fun NAME () SORT VALUE)` from an SMT-LIB2 `(get-model)`
/// output into a map from constant name to rendered value string.
pub fn parse_smt_model_map(output: &str) -> std::collections::BTreeMap<String, String> {
    let tokens = tokenize_sexpr(output);
    let mut pos = 0;
    let mut assignments = std::collections::BTreeMap::new();
    while pos < tokens.len() {
        if tokens[pos] == "(" && tokens.get(pos + 1).map(String::as_str) == Some("define-fun") {
            let (form, next) = read_sexpr(&tokens, pos);
            pos = next;
            if let SExpr::List(items) = form {
                // (define-fun NAME () SORT VALUE)
                if let [_, SExpr::Atom(name), SExpr::List(args), _, value] = items.as_slice() {
                    if args.is_empty() {
                        assignments
                            .insert(name.trim_matches('|').to_string(), render_smt_value(value));
                    }
                }
            }
        } else {
            pos += 1;
        }
    }
    assignments
}

/// Renders the constants of an SMT-LIB2 `(get-model)` answer as `{ a = 1, b = -2 }`, the same shape as
/// bounded counterexamples. Functions with arguments (ontology predicates, fields) are skipped.
/// Returns `None` when the output holds no constant definitions.
pub fn parse_smt_model(output: &str) -> Option<String> {
    let assignments = parse_smt_model_map(output);
    if assignments.is_empty() {
        return None;
    }
    let parts: Vec<String> = assignments
        .iter()
        .map(|(k, v)| format!("{} = {}", k, v))
        .collect();
    Some(format!("{{ {} }}", parts.join(", ")))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

/// Strips `;...\n` line comments before tokenizing an SMT-LIB2 script.
fn strip_smt_comments(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_quote: Option<char> = None;
    let mut in_comment = false;
    for c in s.chars() {
        if in_comment {
            if c == '\n' {
                in_comment = false;
                out.push('\n');
            }
        } else if let Some(q) = in_quote {
            out.push(c);
            if c == q {
                in_quote = None;
            }
        } else if c == ';' {
            in_comment = true;
        } else if c == '"' || c == '|' {
            in_quote = Some(c);
            out.push(c);
        } else {
            out.push(c);
        }
    }
    out
}

pub fn parse_sexprs(s: &str) -> Option<Vec<SExpr>> {
    let stripped = strip_smt_comments(s);
    let tokens = tokenize_sexpr(&stripped);
    let mut pos = 0;
    let mut forms = Vec::new();
    let mut depth = 0i32;
    for t in &tokens {
        if t == "(" {
            depth += 1;
        } else if t == ")" {
            depth -= 1;
            if depth < 0 {
                return None;
            }
        }
    }
    if depth != 0 {
        return None;
    }
    while pos < tokens.len() {
        let (form, next) = read_sexpr(&tokens, pos);
        forms.push(form);
        pos = next;
    }
    Some(forms)
}

fn tokenize_sexpr(s: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut chars = s.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c == '(' || c == ')' {
            tokens.push(c.to_string());
            chars.next();
        } else if c.is_whitespace() {
            chars.next();
        } else if c == '"' || c == '|' {
            let mut tok = String::new();
            tok.push(c);
            chars.next();
            for d in chars.by_ref() {
                tok.push(d);
                if d == c {
                    break;
                }
            }
            tokens.push(tok);
        } else {
            let mut tok = String::new();
            while let Some(&d) = chars.peek() {
                if d == '(' || d == ')' || d.is_whitespace() {
                    break;
                }
                tok.push(d);
                chars.next();
            }
            tokens.push(tok);
        }
    }
    tokens
}

fn read_sexpr(tokens: &[String], pos: usize) -> (SExpr, usize) {
    if tokens[pos] != "(" {
        return (SExpr::Atom(tokens[pos].clone()), pos + 1);
    }
    let mut items = Vec::new();
    let mut i = pos + 1;
    while i < tokens.len() && tokens[i] != ")" {
        let (item, next) = read_sexpr(tokens, i);
        items.push(item);
        i = next;
    }
    (SExpr::List(items), i + 1)
}

fn render_smt_value(v: &SExpr) -> String {
    match v {
        SExpr::Atom(a) => a.clone(),
        SExpr::List(items) => match items.as_slice() {
            [SExpr::Atom(op), x] if op == "-" => format!("-{}", render_smt_value(x)),
            [SExpr::Atom(op), a, b] if op == "/" => {
                format!("{}/{}", render_smt_value(a), render_smt_value(b))
            }
            _ => format!(
                "({})",
                items
                    .iter()
                    .map(render_smt_value)
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
        },
    }
}

fn run_single_binary(bin_name: &str, args: &[&str], smt2_input: &str) -> ProverResult {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    use std::io::Read as _;
    use std::sync::{Mutex, OnceLock};
    use std::time::Duration;

    static SMT_CACHE: OnceLock<Mutex<std::collections::BTreeMap<u64, ProverResult>>> =
        OnceLock::new();

    let Some(bin_path) = find_solver_binary(bin_name) else {
        return ProverResult {
            prover: bin_name.to_string(),
            verdict: Verdict::Skipped,
            stdout: String::new(),
            stderr: String::new(),
            elapsed_ms: 0,
            detail: format!("{} binary not found", bin_name),
        };
    };

    let timeout_ms: u64 = env::var("BIL_SOLVER_TIMEOUT_MS")
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(6000);
    let timeout = Duration::from_millis(timeout_ms);

    let cache_key = {
        let mut hasher = DefaultHasher::new();
        bin_name.hash(&mut hasher);
        bin_path.hash(&mut hasher);
        args.hash(&mut hasher);
        timeout_ms.hash(&mut hasher);
        smt2_input.hash(&mut hasher);
        hasher.finish()
    };

    if timeout_ms >= 1000 {
        if let Some(cached) = SMT_CACHE
            .get_or_init(|| Mutex::new(std::collections::BTreeMap::new()))
            .lock()
            .ok()
            .and_then(|m| m.get(&cache_key).cloned())
        {
            return cached;
        }
    }

    let start = Instant::now();
    let mut child = match Command::new(&bin_path)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            return ProverResult {
                prover: bin_name.to_string(),
                verdict: Verdict::Unknown,
                stdout: String::new(),
                stderr: e.to_string(),
                elapsed_ms: start.elapsed().as_millis(),
                detail: format!("Failed to spawn {}: {}", bin_name, e),
            };
        }
    };

    // Write stdin on its own thread so a solver that stops reading cannot block us
    // before the wall-clock timeout below starts. Killing the child unblocks it (EPIPE).
    if let Some(mut stdin) = child.stdin.take() {
        let input = smt2_input.to_owned();
        std::thread::spawn(move || {
            let _ = stdin.write_all(input.as_bytes());
        });
    }

    let stdout_handle = child.stdout.take().map(|mut s| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = s.read_to_end(&mut buf);
            buf
        })
    });
    let stderr_handle = child.stderr.take().map(|mut s| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = s.read_to_end(&mut buf);
            buf
        })
    });

    loop {
        match child.try_wait() {
            Ok(Some(_status)) => break,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let elapsed_ms = start.elapsed().as_millis();
                    drop(stdout_handle);
                    drop(stderr_handle);
                    return ProverResult {
                        prover: bin_name.to_string(),
                        verdict: Verdict::Unknown,
                        stdout: String::new(),
                        stderr: String::new(),
                        elapsed_ms,
                        detail: format!(
                            "{} killed after wall-clock timeout ({} ms)",
                            bin_name, timeout_ms
                        ),
                    };
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                return ProverResult {
                    prover: bin_name.to_string(),
                    verdict: Verdict::Unknown,
                    stdout: String::new(),
                    stderr: e.to_string(),
                    elapsed_ms: start.elapsed().as_millis(),
                    detail: format!("Wait failed: {}", e),
                };
            }
        }
    }

    let elapsed_ms = start.elapsed().as_millis();
    let stdout = stdout_handle
        .and_then(|h| h.join().ok())
        .map(|b| String::from_utf8_lossy(&b).to_string())
        .unwrap_or_default();
    let stderr = stderr_handle
        .and_then(|h| h.join().ok())
        .map(|b| String::from_utf8_lossy(&b).to_string())
        .unwrap_or_default();

    let mut verdict = Verdict::Unknown;
    let mut detail = format!("{} inconclusive", bin_name);

    if stdout.contains("(error") || stderr.contains("(error") {
        verdict = Verdict::Unknown;
        detail = format!("{} reported SMT-LIB error", bin_name);
    } else {
        for line in stdout.lines().map(str::trim).filter(|l| !l.is_empty()) {
            if line == "sat" || line.starts_with("sat") {
                verdict = Verdict::Consistent;
                detail = format!("{} found satisfying model (sat)", bin_name);
                break;
            }
            if line == "unsat" || line.starts_with("unsat") {
                verdict = Verdict::Inconsistent;
                detail = format!("{} proved unsatisfiable (unsat)", bin_name);
                break;
            }
            if line == "unknown" || line.to_ascii_lowercase().contains("timeout") {
                verdict = Verdict::Unknown;
                detail = format!("{} returned unknown/timeout", bin_name);
                break;
            }
        }
    }

    if bin_name == "z3"
        && verdict == Verdict::Inconsistent
        && !smt2_input.contains("(push ")
        && !smt2_input.contains("(get-proof)")
    {
        match verify_z3_unsat_script(smt2_input, |proof_script| {
            run_single_binary("z3", args, proof_script)
        }) {
            Ok(summary) => {
                detail = format!(
                    "z3 proved unsatisfiable (unsat, proof checked: {} steps)",
                    summary.steps
                );
            }
            Err(err) => {
                verdict = Verdict::Unknown;
                detail = format!("z3 proof check failed: {}", err);
            }
        }
    }

    let result = ProverResult {
        prover: bin_name.to_string(),
        verdict,
        stdout,
        stderr,
        elapsed_ms,
        detail,
    };

    if timeout_ms >= 1000 && env::var("BIL_Z3").is_err() && env::var("BIL_Z3_PATH").is_err() {
        if let Ok(mut guard) = SMT_CACHE
            .get_or_init(|| Mutex::new(std::collections::BTreeMap::new()))
            .lock()
        {
            if guard.len() < 512 {
                guard.insert(cache_key, result.clone());
            }
        }
    }

    result
}

/// Evaluates agreement between bounded counterexample search and unbounded SMT refutation
/// (`clif2OntoLogic/verify/comparator.py::evaluate_agreement`).
/// Note: For a Verification Condition (VC), `verified == true` corresponds to `!(VC)` being `Inconsistent` (`unsat`).
pub fn evaluate_vc_agreement(bounded_verified: bool, smt_refutation_verdict: Verdict) -> AgreementOutcome {
    match smt_refutation_verdict {
        Verdict::Skipped => AgreementOutcome::Skipped,
        Verdict::Unknown => AgreementOutcome::Inconclusive,
        Verdict::Inconsistent => {
            // Refutation `not(VC)` is UNSAT => VC is universally valid!
            if bounded_verified {
                AgreementOutcome::Match
            } else {
                AgreementOutcome::Disagreement
            }
        }
        Verdict::Consistent => {
            // Refutation `not(VC)` is SAT => SMT found a counterexample!
            // If bounded search also found a counterexample (`!bounded_verified`), they MATCH.
            if !bounded_verified {
                AgreementOutcome::Match
            } else {
                // SMT found an out-of-bounds counterexample that small-domain sampling missed, or uninterpreted functions were unconstrained
                AgreementOutcome::Inconclusive
            }
        }
    }
}

/// Sanitizes an identifier for SMT-LIB2 (`clif2OntoLogic/verify/smt.py::sanitize_smt_ident`).
pub fn sanitize_smt_ident(name: &str) -> String {
    let mut s: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if s.is_empty() {
        s = "id".to_string();
    }
    if s.chars().next().unwrap().is_ascii_digit() {
        s = format!("n_{}", s);
    }
    s
}

/// Emits the base SMT-LIB2 ontology encoding (`OntoLogic/src/Solver.hs::emitSMTBase` +
/// `clif2OntoLogic/verify/smt.py` guarded quantifier relativization).
pub fn emit_ontology_smt2_base(program: &Program, ontology: &OntologyRegistry) -> String {
    let mut lines = vec![
        ";; SMT-LIB2 Base Theory generated by `bil` (OntoLogic + clif2OntoLogic Solver Bridge)"
            .to_string(),
        "(set-logic ALL)".to_string(),
        "(declare-sort Entity 0)".to_string(),
        "(declare-fun subClassOf (Entity Entity) Bool)".to_string(),
        // Reflexivity & Transitivity of `subClassOf` (`OntoLogic/src/Solver.hs` lines 155-160)
        "(assert (forall ((x Entity)) (subClassOf x x)))".to_string(),
        "(assert (forall ((x Entity) (y Entity) (z Entity)) (=> (and (subClassOf x y) (subClassOf y z)) (subClassOf x z))))"
            .to_string(),
    ];

    // Pass 1: Declare all concept constants, membership predicates, and field accessors first
    let mut declared_fields = BTreeSet::new();
    for (cname, cinfo) in &ontology.concepts {
        let cid = sanitize_smt_ident(cname);
        lines.push(format!("(declare-const {} Entity)", cid));
        lines.push(format!("(declare-fun is_{} (Entity) Bool)", cid));
        for (fname, fty) in &cinfo.all_fields {
            let fid = format!("field_{}", sanitize_smt_ident(fname));
            if declared_fields.insert(fid.clone()) {
                let smt_ty = map_type_to_smt(fty, ontology);
                lines.push(format!("(declare-fun {} (Entity) {})", fid, smt_ty));
            }
        }
    }

    // Pass 2: Emit taxonomic hierarchy & guarded subsumption assertions (`OntoLogic/Solver.hs` + `clif2OntoLogic/verify/smt.py`)
    for (cname, cinfo) in &ontology.concepts {
        if let Some(parent) = &cinfo.parent {
            let cid = sanitize_smt_ident(cname);
            let pid = sanitize_smt_ident(parent);
            lines.push(format!("(assert (subClassOf {} {}))", cid, pid));
            lines.push(format!(
                "(assert (forall ((x Entity)) (=> (is_{} x) (is_{} x))))",
                cid, pid
            ));
        }
    }

    // Emit FOL `axiom` declarations with guarded quantifier relativization (`clif2OntoLogic/verify/smt.py`)
    for item in &program.items {
        if let Item::Axiom(ax) = item {
            if let Some(smt_ax) = expr_to_smt(&ax.formula, ontology, None) {
                lines.push(format!(";; axiom {}", ax.name));
                lines.push(format!("(assert {})", smt_ax));
            }
        }
    }

    lines.join("\n") + "\n"
}

/// Emits complete SMT-LIB2 script for checking ontology consistency (`OntoLogic/Solver.hs::emitSMTForConsistency`).
pub fn emit_ontology_consistency_smt2(program: &Program, ontology: &OntologyRegistry) -> String {
    let mut s = emit_ontology_smt2_base(program, ontology);
    // Witness at least one instance per declared concept so single-concept axiom contradictions trigger UNSAT
    for cname in ontology.concepts.keys() {
        let cid = sanitize_smt_ident(cname);
        s.push_str(&format!("(declare-const witness_{} Entity)\n", cid));
        s.push_str(&format!("(assert (is_{} witness_{}))\n", cid, cid));
    }
    s.push_str("(check-sat)\n");
    s
}

/// Checks ontology consistency using the selected SMT prover (`OntoLogic/Solver.hs::checkConsistencyWith`).
pub fn check_ontology_consistency(
    program: &Program,
    ontology: &OntologyRegistry,
    prover: Prover,
) -> ProverResult {
    // Without axioms the concept DAG alone is always satisfiable (`SOL-203`).
    if prover == Prover::Auto && !has_axioms(program) {
        return ProverResult {
            prover: "dag".to_string(),
            verdict: Verdict::Consistent,
            stdout: "sat\n".to_string(),
            stderr: String::new(),
            elapsed_ms: 0,
            detail: "concept hierarchy without axioms is consistent".to_string(),
        };
    }
    let smt = emit_ontology_consistency_smt2(program, ontology);
    run_smt_prover(prover, &smt)
}

/// Emits complete SMT-LIB2 refutation script for checking whether `child` is subsumed by `parent` ($A \sqsubseteq B$).
pub fn emit_subsumption_smt2(
    program: &Program,
    ontology: &OntologyRegistry,
    child: &str,
    parent: &str,
) -> String {
    let mut smt = emit_ontology_smt2_base(program, ontology);
    let cid = sanitize_smt_ident(child);
    let pid = sanitize_smt_ident(parent);
    smt.push_str(&format!(
        ";; Negation of Subsumption Goal: NOT (subClassOf {} {})\n",
        cid, pid
    ));
    smt.push_str(&format!("(assert (not (subClassOf {} {})))\n", cid, pid));
    smt.push_str("(check-sat)\n");
    smt
}

/// Proves whether `child` is subsumed by `parent` ($A \sqsubseteq B$) via refutation (`OntoLogic/Solver.hs::proveSubsumptionWith`).
pub fn prove_subsumption(
    program: &Program,
    ontology: &OntologyRegistry,
    child: &str,
    parent: &str,
    prover: Prover,
) -> SubsumptionResult {
    // `SOL-203`: reachability on the concept DAG. An unreachable pair needs SMT when there are
    // axioms, because contradictory axioms entail every subsumption.
    let declared = |c: &str| ontology.concepts.contains_key(c);
    if prover == Prover::Auto && declared(child) && declared(parent) {
        if ontology.is_subconcept(child, parent) {
            return SubsumptionResult::Subsumed {
                prover: "dag".to_string(),
            };
        }
        if !has_axioms(program) {
            return SubsumptionResult::NotSubsumed {
                prover: "dag".to_string(),
                witness: String::new(),
            };
        }
    }
    let smt = emit_subsumption_smt2(program, ontology, child, parent);
    let res = run_smt_prover(prover, &smt);
    match res.verdict {
        Verdict::Inconsistent => SubsumptionResult::Subsumed { prover: res.prover },
        Verdict::Consistent => SubsumptionResult::NotSubsumed {
            prover: res.prover,
            witness: res.stdout,
        },
        _ => SubsumptionResult::Unknown { detail: res.detail },
    }
}

/// Emits the shared SMT-LIB2 preamble (sorts, ontology predicates, ADT constants, parameter declarations,
/// and proved parameterless lemmas) for one or more Verification Conditions.
pub fn emit_vc_smt2_header(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    include_axioms: bool,
    proved_lemmas: &[ProofDecl],
) -> Option<String> {
    emit_vc_smt2_header_with_ufs(
        program,
        ontology,
        params,
        include_axioms,
        proved_lemmas,
        &[],
        None,
    )
}

fn has_axioms(program: &Program) -> bool {
    program.items.iter().any(|i| matches!(i, Item::Axiom(_)))
}

/// Whether SMT-LIB2 text names the ontology sort, a predicate, a field accessor or a concept.
/// A user variable called `is_x` or `field_x` also matches, which only keeps the preamble.
fn mentions_ontology(smt: &str, ontology: &OntologyRegistry) -> bool {
    let concepts: BTreeSet<String> = ontology
        .concepts
        .keys()
        .map(|c| sanitize_smt_ident(c))
        .collect();
    smt.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .any(|t| {
            t == "Entity"
                || t == "subClassOf"
                || t.starts_with("is_")
                || t.starts_with("field_")
                || concepts.contains(t)
        })
}

/// Like [`emit_vc_smt2_header`], also declaring uninterpreted SMT functions (`fn_<name>`) for
/// verified pure recursive `bil` functions referenced by the Verification Condition(s).
pub fn emit_vc_smt2_header_with_ufs(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    include_axioms: bool,
    proved_lemmas: &[ProofDecl],
    uf_decls: &[crate::unfold::UfDecl],
    goals: Option<&[String]>,
) -> Option<String> {
    let is_concept =
        |t: &TypeExpr| matches!(t, TypeExpr::Named(n) if ontology.concepts.contains_key(n));
    // Without axioms the ontology theory is always satisfiable, so goals that never name it
    // have the same verdict without it. `goals: None` means the goals are unknown.
    let omit_ontology = goals.is_some_and(|goals| {
        !(include_axioms && has_axioms(program))
            && !goals.iter().any(|g| mentions_ontology(g, ontology))
            && !params.iter().any(|p| is_concept(&p.ty))
            && !uf_decls
                .iter()
                .any(|u| is_concept(&u.ret_ty) || u.params.iter().any(is_concept))
            && !proved_lemmas.iter().any(|pr| {
                pr.params.is_empty()
                    && std::iter::once(&pr.ensures)
                        .chain(pr.requires.as_ref())
                        .filter_map(|e| vc_to_smt(program, ontology, e))
                        .any(|s| mentions_ontology(&s, ontology))
            })
    });
    let mut lines = Vec::new();
    if omit_ontology {
        lines.push("(set-logic ALL)".to_string());
    } else if include_axioms {
        lines.push(emit_ontology_smt2_base(program, ontology));
    } else {
        lines.push("(set-logic ALL)".to_string());
        lines.push("(declare-sort Entity 0)".to_string());
        let mut declared_fields = BTreeSet::new();
        for (cname, cinfo) in &ontology.concepts {
            let cid = sanitize_smt_ident(cname);
            lines.push(format!("(declare-fun is_{} (Entity) Bool)", cid));
            for (fname, fty) in &cinfo.all_fields {
                let fid = format!("field_{}", sanitize_smt_ident(fname));
                if declared_fields.insert(fid.clone()) {
                    let smt_ty = map_type_to_smt(fty, ontology);
                    lines.push(format!("(declare-fun {} (Entity) {})", fid, smt_ty));
                }
            }
        }
        for (cname, cinfo) in &ontology.concepts {
            if let Some(parent) = &cinfo.parent {
                let cid = sanitize_smt_ident(cname);
                let pid = sanitize_smt_ident(parent);
                lines.push(format!(
                    "(assert (forall ((x Entity)) (=> (is_{} x) (is_{} x))))",
                    cid, pid
                ));
            }
        }
    }

    let mut seen = BTreeSet::new();
    for item in &program.items {
        if let Item::TypeDecl(adt) = item {
            if adt.variants.iter().all(|v| v.payload.is_empty()) {
                for (idx, v) in adt.variants.iter().enumerate() {
                    let vname = sanitize_smt_ident(&v.name);
                    if seen.insert(vname.clone()) {
                        lines.push(format!("(define-const {} Int {})", vname, idx));
                    }
                }
            }
        }
    }
    for p in params {
        let vname = sanitize_smt_ident(&p.name);
        if seen.insert(vname.clone()) {
            let smt_ty = map_type_to_smt_opt(&p.ty, ontology, program)?;
            lines.push(format!("(declare-const {} {})", vname, smt_ty));
            if let TypeExpr::Named(cname) = &p.ty {
                if ontology.concepts.contains_key(cname) {
                    lines.push(format!(
                        "(assert (is_{} {}))",
                        sanitize_smt_ident(cname),
                        vname
                    ));
                }
            }
        }
    }
    for uf in uf_decls {
        let fname = format!("fn_{}", sanitize_smt_ident(&uf.name));
        if seen.insert(fname.clone()) {
            let mut arg_sorts = Vec::with_capacity(uf.params.len());
            for pty in &uf.params {
                arg_sorts.push(map_type_to_smt_opt(pty, ontology, program)?);
            }
            let ret_sort = map_type_to_smt_opt(&uf.ret_ty, ontology, program)?;
            lines.push(format!(
                "(declare-fun {} ({}) {})",
                fname,
                arg_sorts.join(" "),
                ret_sort
            ));
        }
    }

    // Only include previously SMT-proved parameterless `proof` lemmas as assumptions
    for pr in proved_lemmas {
        if pr.params.is_empty() {
            let lemma_formula = match &pr.requires {
                Some(req) => Expr::Binary {
                    op: BinOp::Implies,
                    left: Box::new(req.clone()),
                    right: Box::new(pr.ensures.clone()),
                },
                None => pr.ensures.clone(),
            };
            if let Some(lemma_smt) = vc_to_smt(program, ontology, &lemma_formula) {
                lines.push(format!(";; proved lemma {}", pr.name));
                lines.push(format!("(assert {})", lemma_smt));
            }
        }
    }

    Some(lines.join("\n") + "\n")
}

/// Emits an SMT-LIB2 refutation script for a Dijkstra `wp` or Verus `proof` Verification Condition (`VC`).
/// Proves validity of `VC` by checking unsatisfiability (`unsat`) of `(not VC)`.
pub fn emit_vc_smt2(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    vc: &Expr,
    include_axioms: bool,
    proved_lemmas: &[ProofDecl],
) -> Option<String> {
    let empty = BTreeSet::new();
    let ctx = crate::unfold::UnfoldContext {
        enclosing_fn: None,
        recursive_ufs: &empty,
    };
    emit_vc_smt2_with_context(program, ontology, params, vc, include_axioms, proved_lemmas, &ctx)
        .map(|(script, _)| script)
}

/// Like [`emit_vc_smt2`], returning `(smt2_script, uses_recursive_uf)` using `ctx`.
pub fn emit_vc_smt2_with_context(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    vc: &Expr,
    include_axioms: bool,
    proved_lemmas: &[ProofDecl],
    ctx: &crate::unfold::UnfoldContext<'_>,
) -> Option<(String, bool)> {
    let (vc_smt, uf_decls) = vc_to_smt_with_context(program, ontology, params, vc, ctx)?;
    let uses_uf = !uf_decls.is_empty();
    let mut s = emit_vc_smt2_header_with_ufs(
        program,
        ontology,
        params,
        include_axioms,
        proved_lemmas,
        &uf_decls,
        Some(std::slice::from_ref(&vc_smt)),
    )?;
    s.push_str(&format!(
        ";; Refutation of VC: {}\n(assert (not {}))\n(check-sat)\n",
        crate::expr_utils::format_expr_concise(vc),
        vc_smt
    ));
    Some((s, uses_uf))
}

/// Translates a Verification Condition to SMT-LIB2, unfolding calls to user-defined functions first.
/// The fresh values that unfolding introduces (results of recursive calls and of `if..fi`) are
/// universally quantified.
pub fn vc_to_smt(program: &Program, ontology: &OntologyRegistry, vc: &Expr) -> Option<String> {
    vc_to_smt_with_params(program, ontology, &[], vc)
}

/// [`vc_to_smt`] with the VC's free parameters, so `Rat`-typed ones select Real operators.
pub fn vc_to_smt_with_params(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    vc: &Expr,
) -> Option<String> {
    let empty = BTreeSet::new();
    let ctx = crate::unfold::UnfoldContext {
        enclosing_fn: None,
        recursive_ufs: &empty,
    };
    vc_to_smt_with_context(program, ontology, params, vc, &ctx).map(|(s, _)| s)
}

/// Like [`vc_to_smt_with_params`], returning `(smt_term, required_uf_decls)` using `ctx`.
pub fn vc_to_smt_with_context(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    vc: &Expr,
    ctx: &crate::unfold::UnfoldContext<'_>,
) -> Option<(String, Vec<crate::unfold::UfDecl>)> {
    let unfolded = crate::unfold::unfold_user_calls_with_context(program, vc, ctx)?;
    let is_rat_ty = |t: &TypeExpr| matches!(t, TypeExpr::Named(n) if n == "Rat");
    let mut rats: BTreeSet<String> = params
        .iter()
        .filter(|p| is_rat_ty(&p.ty))
        .map(|p| p.name.clone())
        .collect();
    rats.extend(
        unfolded
            .fresh
            .iter()
            .filter(|(_, t)| is_rat_ty(t))
            .map(|(n, _)| n.clone()),
    );
    let uf_names: BTreeSet<String> = unfolded.uf_decls.iter().map(|d| d.name.clone()).collect();
    let rat_ufs: BTreeSet<String> = unfolded
        .uf_decls
        .iter()
        .filter(|d| is_rat_ty(&d.ret_ty))
        .map(|d| d.name.clone())
        .collect();
    let body = expr_to_smt_with_ufs_and_rats(
        &unfolded.expr,
        ontology,
        None,
        &uf_names,
        &rats,
        &rat_ufs,
    )?;
    if unfolded.fresh.is_empty() {
        return Some((body, unfolded.uf_decls));
    }
    let mut binders = Vec::with_capacity(unfolded.fresh.len());
    for (name, ty) in &unfolded.fresh {
        let sort = map_type_to_smt_opt(ty, ontology, program)?;
        binders.push(format!("({} {})", sanitize_smt_ident(name), sort));
    }
    Some((
        format!("(forall ({}) {})", binders.join(" "), body),
        unfolded.uf_decls,
    ))
}

fn map_type_to_smt(ty: &TypeExpr, ontology: &OntologyRegistry) -> String {
    match ty {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Integer" => "Int".to_string(),
            "Float" | "Double" | "Rat" => "Real".to_string(),
            "Bool" | "Boolean" => "Bool".to_string(),
            "String" | "Str" => "String".to_string(),
            other if ontology.concepts.contains_key(other) => "Entity".to_string(),
            _ => "Int".to_string(),
        },
        _ => "Int".to_string(),
    }
}

pub(crate) fn map_type_to_smt_opt(
    ty: &TypeExpr,
    ontology: &OntologyRegistry,
    program: &Program,
) -> Option<String> {
    match ty {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Integer" => Some("Int".to_string()),
            "Float" | "Double" | "Rat" => Some("Real".to_string()),
            "Bool" | "Boolean" => Some("Bool".to_string()),
            "String" | "Str" => Some("String".to_string()),
            other if ontology.concepts.contains_key(other) => Some("Entity".to_string()),
            other => {
                for item in &program.items {
                    if let Item::TypeDecl(adt) = item {
                        if adt.name == other && adt.variants.iter().all(|v| v.payload.is_empty()) {
                            return Some("Int".to_string());
                        }
                    }
                }
                None
            }
        },
        _ => None,
    }
}

/// Translates a `bil` AST `Expr` into SMT-LIB2 syntax (`OntoLogic/Emitters/SMT.hs::emitFOLToSMT`
/// + `clif2OntoLogic/verify/smt.py::sentence_to_smtlib2`).
///
/// The encoder is untyped, so Rat-ness (needed to pick `/` over `div`) is inferred syntactically
/// with an empty set of Rat variables; use [`expr_to_smt_with`] to supply the Rat-typed names.
pub fn expr_to_smt(
    expr: &Expr,
    ontology: &OntologyRegistry,
    entity_var: Option<&str>,
) -> Option<String> {
    let empty = BTreeSet::new();
    expr_to_smt_with_ufs_and_rats(expr, ontology, entity_var, &empty, &empty, &empty)
}

/// True when `e` is syntactically known to have type `Rat` (a `Rat`-typed variable in `rats`,
/// a `rat(..)` call, a `Rat`-returning UF call in `rat_ufs`, a Rat-typed concept field, or
/// arithmetic/`min`/`max`/`abs`/`let`/`if` over those).
fn is_rat_expr(
    e: &Expr,
    ontology: &OntologyRegistry,
    rats: &BTreeSet<String>,
    rat_ufs: &BTreeSet<String>,
) -> bool {
    match e {
        Expr::Var(v) => rats.contains(v),
        Expr::Call { func, args } => match func.as_str() {
            "rat" => true,
            "min" | "max" | "abs" => args.iter().any(|a| is_rat_expr(a, ontology, rats, rat_ufs)),
            _ => rat_ufs.contains(func),
        },
        Expr::Unary { op: UnaryOp::Neg, expr } => is_rat_expr(expr, ontology, rats, rat_ufs),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div,
            left,
            right,
        } => {
            is_rat_expr(left, ontology, rats, rat_ufs)
                || is_rat_expr(right, ontology, rats, rat_ufs)
        }
        Expr::FieldAccess { field, .. } => ontology.concepts.values().any(|c| {
            matches!(c.all_fields.get(field), Some(TypeExpr::Named(n)) if n == "Rat")
        }),
        Expr::LetIn { name, value, body } => {
            let mut inner = rats.clone();
            if is_rat_expr(value, ontology, rats, rat_ufs) {
                inner.insert(name.clone());
            } else {
                inner.remove(name);
            }
            is_rat_expr(body, ontology, &inner, rat_ufs)
        }
        Expr::IfFi { branches } => branches.iter().any(|b| match &b.body {
            GclBody::Expr(x) => is_rat_expr(x, ontology, rats, rat_ufs),
            _ => false,
        }),
        _ => false,
    }
}

/// Like [`expr_to_smt`], with the set of variable names known to be `Rat`-typed.
/// Rat is encoded as SMT `Real` (unbounded; the runtime's i128 overflow is not modelled).
pub fn expr_to_smt_with(
    expr: &Expr,
    ontology: &OntologyRegistry,
    entity_var: Option<&str>,
    rats: &BTreeSet<String>,
) -> Option<String> {
    let empty = BTreeSet::new();
    expr_to_smt_with_ufs_and_rats(expr, ontology, entity_var, &empty, rats, &empty)
}

/// Like [`expr_to_smt`], encoding calls to functions listed in `uf_names` as SMT uninterpreted
/// function applications `(fn_<name> args...)`.
pub fn expr_to_smt_with_ufs(
    expr: &Expr,
    ontology: &OntologyRegistry,
    entity_var: Option<&str>,
    uf_names: &BTreeSet<String>,
) -> Option<String> {
    let empty = BTreeSet::new();
    expr_to_smt_with_ufs_and_rats(expr, ontology, entity_var, uf_names, &empty, &empty)
}

/// Like [`expr_to_smt`], supplying both uninterpreted function names (`uf_names`) and `Rat`-typed
/// variable / UF names (`rats`, `rat_ufs`) so `/` lowers to Real `/` rather than integer `div`.
#[allow(clippy::only_used_in_recursion)]
pub fn expr_to_smt_with_ufs_and_rats(
    expr: &Expr,
    ontology: &OntologyRegistry,
    entity_var: Option<&str>,
    uf_names: &BTreeSet<String>,
    rats: &BTreeSet<String>,
    rat_ufs: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        Expr::Int(v) => {
            if *v < 0 {
                Some(format!("(- {})", v.unsigned_abs()))
            } else {
                Some(v.to_string())
            }
        }
        Expr::Float(v) => {
            let s = format!("{}", v);
            let s = if s.contains('.') { s } else { format!("{}.0", s) };
            Some(s)
        }
        Expr::Bool(b) => Some(b.to_string()),
        Expr::Str(s) => Some(format!("\"{}\"", s.replace('"', "\"\""))),
        Expr::Var(v) => Some(sanitize_smt_ident(v)),
        Expr::Unary { op, expr: inner } => {
            let sub = expr_to_smt_with_ufs_and_rats(
                inner, ontology, entity_var, uf_names, rats, rat_ufs,
            )?;
            match op {
                UnaryOp::Not => Some(format!("(not {})", sub)),
                UnaryOp::Neg => Some(format!("(- {})", sub)),
            }
        }
        Expr::Binary { op, left, right } => {
            let l = expr_to_smt_with_ufs_and_rats(
                left, ontology, entity_var, uf_names, rats, rat_ufs,
            )?;
            let r = expr_to_smt_with_ufs_and_rats(
                right, ontology, entity_var, uf_names, rats, rat_ufs,
            )?;
            let rat_div = matches!(op, BinOp::Div)
                && (is_rat_expr(left, ontology, rats, rat_ufs)
                    || is_rat_expr(right, ontology, rats, rat_ufs));
            let smt_op = match op {
                BinOp::Implies => "=>",
                BinOp::Iff | BinOp::Eq => "=",
                BinOp::Neq => "distinct",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div if rat_div => "/",
                BinOp::Div => "div",
                BinOp::Mod => "mod",
                _ => return None,
            };
            Some(format!("({} {} {})", smt_op, l, r))
        }
        Expr::FieldAccess { base, field } => {
            let b = expr_to_smt_with_ufs_and_rats(
                base, ontology, entity_var, uf_names, rats, rat_ufs,
            )?;
            let fid = format!("field_{}", sanitize_smt_ident(field));
            Some(format!("({} {})", fid, b))
        }
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let vname = sanitize_smt_ident(var);
            let smt_q = match kind {
                QuantifierKind::Forall => "forall",
                QuantifierKind::Exists | QuantifierKind::Choose => "exists",
            };
            let mut shadowed_rats;
            let body_rats = if rats.contains(var) {
                shadowed_rats = rats.clone();
                shadowed_rats.remove(var);
                &shadowed_rats
            } else {
                rats
            };

            // Case 1: Concept domain `forall x in Concept : Body(x)` -> guarded relativization (`clif2OntoLogic/verify/smt.py`)
            if let Expr::Var(cname) = &**domain {
                if ontology.concepts.contains_key(cname) {
                    let cid = sanitize_smt_ident(cname);
                    let inner = expr_to_smt_with_ufs_and_rats(
                        body,
                        ontology,
                        Some(&vname),
                        uf_names,
                        body_rats,
                        rat_ufs,
                    )?;
                    let relativized = if matches!(kind, QuantifierKind::Forall) {
                        format!("(=> (is_{} {}) {})", cid, vname, inner)
                    } else {
                        format!("(and (is_{} {}) {})", cid, vname, inner)
                    };
                    return Some(format!("({} (({} Entity)) {})", smt_q, vname, relativized));
                }
            }

            // Case 2: Bounded integer range `forall x in lo..=hi : Body(x)`
            if let Expr::Binary {
                op: BinOp::RangeInc,
                left,
                right,
            } = &**domain
            {
                let lo = expr_to_smt_with_ufs_and_rats(
                    left, ontology, entity_var, uf_names, rats, rat_ufs,
                )?;
                let hi = expr_to_smt_with_ufs_and_rats(
                    right, ontology, entity_var, uf_names, rats, rat_ufs,
                )?;
                let inner = expr_to_smt_with_ufs_and_rats(
                    body, ontology, entity_var, uf_names, body_rats, rat_ufs,
                )?;
                let guard = format!("(and (>= {} {}) (<= {} {}))", vname, lo, vname, hi);
                let relativized = if matches!(kind, QuantifierKind::Forall) {
                    format!("(=> {} {})", guard, inner)
                } else {
                    format!("(and {} {})", guard, inner)
                };
                return Some(format!("({} (({} Int)) {})", smt_q, vname, relativized));
            }

            None
        }
        // `if g -> a [] !g -> b fi` is deterministic, so it is an `ite`. Any other `if..fi`
        // is nondeterministic or can abort and has no single SMT value, so it is not encoded.
        Expr::IfFi { branches } => {
            let [then_b, else_b] = branches.as_slice() else {
                return None;
            };
            let (GclBody::Expr(a), GclBody::Expr(b)) = (&then_b.body, &else_b.body) else {
                return None;
            };
            let complementary = matches!(
                &else_b.guard,
                Expr::Unary { op: UnaryOp::Not, expr } if **expr == then_b.guard
            );
            if !complementary {
                return None;
            }
            Some(format!(
                "(ite {} {} {})",
                expr_to_smt_with_ufs_and_rats(
                    &then_b.guard,
                    ontology,
                    entity_var,
                    uf_names,
                    rats,
                    rat_ufs,
                )?,
                expr_to_smt_with_ufs_and_rats(a, ontology, entity_var, uf_names, rats, rat_ufs)?,
                expr_to_smt_with_ufs_and_rats(b, ontology, entity_var, uf_names, rats, rat_ufs)?
            ))
        }
        Expr::Call { func, args } => {
            if let Some(b) = crate::builtins::BuiltinFn::from_name(func) {
                let mut smt_args = Vec::with_capacity(args.len());
                for a in args {
                    smt_args.push(expr_to_smt_with_ufs_and_rats(
                        a, ontology, entity_var, uf_names, rats, rat_ufs,
                    )?);
                }
                return b.to_smt(&smt_args, args);
            }
            if uf_names.contains(func) {
                let mut smt_args = Vec::with_capacity(args.len());
                for a in args {
                    smt_args.push(expr_to_smt_with_ufs_and_rats(
                        a, ontology, entity_var, uf_names, rats, rat_ufs,
                    )?);
                }
                let fname = format!("fn_{}", sanitize_smt_ident(func));
                if smt_args.is_empty() {
                    return Some(fname);
                }
                return Some(format!("({} {})", fname, smt_args.join(" ")));
            }
            None
        }
        Expr::LetIn { name, value, body } => {
            let v = expr_to_smt_with_ufs_and_rats(
                value, ontology, entity_var, uf_names, rats, rat_ufs,
            )?;
            let mut inner = rats.clone();
            if is_rat_expr(value, ontology, rats, rat_ufs) {
                inner.insert(name.clone());
            } else {
                inner.remove(name);
            }
            let b = expr_to_smt_with_ufs_and_rats(
                body, ontology, entity_var, uf_names, &inner, rat_ufs,
            )?;
            Some(format!("(let (({} {})) {})", sanitize_smt_ident(name), v, b))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_smt_string_escaping_and_mock_solver_and_batch() {
        let ont = OntologyRegistry::default();
        let s = expr_to_smt(&Expr::Str("a\"b".into()), &ont, None).unwrap();
        assert_eq!(s, "\"a\"\"b\"");

        let mock = MockSolver {
            solver_name: "mock-z3".into(),
            handler: |script| {
                if script.contains("(assert false)") {
                    Verdict::Inconsistent
                } else {
                    Verdict::Consistent
                }
            },
        };
        assert_eq!(mock.name(), "mock-z3");
        assert_eq!(mock.check("(assert false)").verdict, Verdict::Inconsistent);

        if find_solver_binary("z3").is_some() {
            let verdicts = run_smt_incremental_batch(
                Prover::Z3,
                "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n",
                &["(<= x 0)".to_string(), "(> x 10)".to_string()],
            )
            .expect("incremental batch should succeed");
            assert_eq!(verdicts, vec![Verdict::Inconsistent, Verdict::Consistent]);
        }
    }

    #[test]
    fn rat_returning_uf_uses_real_division_and_let_shadowing() {
        let src = r#"
            fn half_rec(n: Int, x: Rat) -> Rat
              requires n >= 0
              ensures  result >= rat(0, 1) || x < rat(0, 1)
              variant  n
            =
              if n == 0 -> x
              [] n > 0 -> half_rec(n - 1, x / rat(2, 1))
              fi
        "#;
        let prog = crate::parse_source(src).expect("parse");
        let ont = OntologyRegistry::default();
        let ufs: BTreeSet<String> = ["half_rec".to_string()].into_iter().collect();
        let ctx = crate::unfold::UnfoldContext {
            enclosing_fn: None,
            recursive_ufs: &ufs,
        };
        let params = vec![
            Param {
                name: "n".into(),
                ty: TypeExpr::Named("Int".into()),
            },
            Param {
                name: "x".into(),
                ty: TypeExpr::Named("Rat".into()),
            },
        ];

        // Direct division of a Rat-returning UF call and `let`-bound alias must emit `/`, while
        // shadowing a `Rat` variable `x` with an `Int` `let` must revert `x / 2` to integer `div`.
        let uf_call = Expr::Call {
            func: "half_rec".into(),
            args: vec![Expr::Var("n".into()), Expr::Var("x".into())],
        };
        let rat_ufs: BTreeSet<String> = ["half_rec".to_string()].into_iter().collect();
        let empty = BTreeSet::new();
        assert!(is_rat_expr(&uf_call, &ont, &empty, &rat_ufs));

        let vc = Expr::Binary {
            op: BinOp::And,
            left: Box::new(Expr::LetIn {
                name: "z".into(),
                value: Box::new(uf_call.clone()),
                body: Box::new(Expr::Binary {
                    op: BinOp::Ge,
                    left: Box::new(Expr::Binary {
                        op: BinOp::Div,
                        left: Box::new(Expr::Var("z".into())),
                        right: Box::new(uf_call),
                    }),
                    right: Box::new(Expr::Call {
                        func: "rat".into(),
                        args: vec![Expr::Int(0), Expr::Int(1)],
                    }),
                }),
            }),
            right: Box::new(Expr::LetIn {
                name: "x".into(),
                value: Box::new(Expr::Int(4)),
                body: Box::new(Expr::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr::Binary {
                        op: BinOp::Div,
                        left: Box::new(Expr::Var("x".into())),
                        right: Box::new(Expr::Int(2)),
                    }),
                    right: Box::new(Expr::Int(2)),
                }),
            }),
        };

        let (smt_term, decls) =
            vc_to_smt_with_context(&prog, &ont, &params, &vc, &ctx).expect("encode vc");
        assert!(
            decls.iter().any(|d| d.name == "half_rec" && d.ret_ty == TypeExpr::Named("Rat".into())),
            "{decls:?}"
        );
        assert!(
            smt_term.contains("(/ z (fn_half_rec n x))"),
            "expected Real division on Rat UF and let-bound Rat var:\n{smt_term}"
        );
        assert!(
            smt_term.contains("(div x 2)"),
            "expected integer div when `let x = 4` shadows Rat param `x`:\n{smt_term}"
        );
    }
}


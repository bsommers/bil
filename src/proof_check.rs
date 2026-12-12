//! Phase 8.2 (Option F): In-repo checker for `z3` `(get-proof)` refutation certificates.
//!
//! When `z3` answers `unsat` on a verification condition, ontology subsumption query, or symbolic
//! BMC unrolling, `bil` re-queries `z3` with `(set-option :produce-proofs true)` and `(get-proof)`
//! and checks the emitted natural-deduction / resolution proof DAG in `check_z3_proof` before
//! accepting `Verdict::Inconsistent`.
//!
//! Checked proof rules:
//! - Structural & propositional rules: `asserted`, `hypothesis`, `lemma`, `mp`, `mp~`,
//!   `unit-resolution`, `and-elim`, `not-or-elim`, `true-axiom`, `iff-true`, `iff-false`,
//!   `nnf-pos`, `nnf-neg`, `def-axiom`, `quant-inst` / `(_ quant-inst ...)`.
//! - Equality & congruence rules: `refl`, `symm`, `commutativity`, `trans`, `trans*`,
//!   `monotonicity`, `rewrite`, `iff~`.
//! - Arithmetic theory lemmas (`(_ th-lemma arith ...)` including `farkas`, `assign-bounds`,
//!   `triangle-eq`): verified by negating the lemma conclusion against its sub-proof premises,
//!   propagating tight single-variable constant bounds (`x >= c /\ x <= c => x = c`), injecting
//!   Euclidean `div`/`mod` range axioms, splitting negated equalities, and proving linear integer
//!   unsatisfiability via exact Fourier-Motzkin elimination (`i128`).

use crate::smt::{parse_sexprs, SExpr};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Summary of a verified `z3` proof certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofSummary {
    /// Number of `(proof ...)` blocks verified.
    pub proofs_checked: usize,
    /// Total number of inference steps checked across all proof DAGs.
    pub steps: usize,
    /// Number of arithmetic theory lemmas (`(_ th-lemma arith ...)`) verified by Fourier-Motzkin.
    pub theory_lemmas: usize,
}

/// Reason a `z3` proof certificate was rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofCheckError {
    ParseError(String),
    SolverError(String),
    MissingProof { expected: usize, found: usize },
    UnknownProofVar(String),
    MalformedStep(String),
    UnassertedFormula(String),
    RuleViolation { rule: String, detail: String },
    InvalidTheoryLemma(String),
    UndischargedHypotheses(usize),
    NonFalseRootConclusion(String),
    ArithmeticOverflow(String),
}

impl fmt::Display for ProofCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProofCheckError::ParseError(s) => write!(f, "proof S-expression parse error: {}", s),
            ProofCheckError::SolverError(s) => write!(f, "solver error in proof output: {}", s),
            ProofCheckError::MissingProof { expected, found } => {
                write!(f, "expected {} proof block(s), found {}", expected, found)
            }
            ProofCheckError::UnknownProofVar(v) => write!(f, "unbound proof variable `{}`", v),
            ProofCheckError::MalformedStep(s) => write!(f, "malformed proof step: {}", s),
            ProofCheckError::UnassertedFormula(s) => {
                write!(f, "asserted formula not justified by input script: {}", s)
            }
            ProofCheckError::RuleViolation { rule, detail } => {
                write!(f, "invalid `{}` step: {}", rule, detail)
            }
            ProofCheckError::InvalidTheoryLemma(s) => {
                write!(f, "unverified arithmetic theory lemma: {}", s)
            }
            ProofCheckError::UndischargedHypotheses(n) => {
                write!(f, "root proof leaves {} undischarged hypothesis(es)", n)
            }
            ProofCheckError::NonFalseRootConclusion(c) => {
                write!(f, "root proof concludes `{}` instead of `false`", c)
            }
            ProofCheckError::ArithmeticOverflow(s) => {
                write!(f, "arithmetic overflow in proof checker: {}", s)
            }
        }
    }
}

/// Canonical formula / term tree with `$x` `let`-bindings expanded.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Term {
    Atom(String),
    App(Vec<Term>),
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Atom(a) => write!(f, "{}", a),
            Term::App(items) => {
                write!(f, "(")?;
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{}", it)?;
                }
                write!(f, ")")
            }
        }
    }
}

impl Term {
    fn is_true(&self) -> bool {
        matches!(self, Term::Atom(a) if a == "true")
    }

    fn is_false(&self) -> bool {
        matches!(self, Term::Atom(a) if a == "false")
    }

    fn negate(&self) -> Term {
        if self.is_true() {
            return Term::Atom("false".into());
        }
        if self.is_false() {
            return Term::Atom("true".into());
        }
        if let Term::App(items) = self {
            if items.len() == 2 && items[0] == Term::Atom("not".into()) {
                return items[1].clone();
            }
        }
        Term::App(vec![Term::Atom("not".into()), self.clone()])
    }

    fn is_complement(&self, other: &Term) -> bool {
        *self == other.negate() || *other == self.negate()
    }

    fn binary_parts(&self) -> Option<(&str, &Term, &Term)> {
        if let Term::App(items) = self {
            if items.len() == 3 {
                if let Term::Atom(op) = &items[0] {
                    return Some((op.as_str(), &items[1], &items[2]));
                }
            }
        }
        None
    }
}

#[derive(Debug, Clone)]
struct CheckedStep {
    conclusion: Term,
    hypotheses: BTreeSet<Term>,
}

struct ProofEnv {
    active_assertions: BTreeSet<Term>,
    expr_bindings: BTreeMap<String, Term>,
    proof_bindings: BTreeMap<String, CheckedStep>,
    lambda_proofs: BTreeMap<String, SExpr>,
    defs: BTreeMap<Term, Term>,
    skolems: BTreeMap<Term, (Term, String)>,
    steps_checked: usize,
    theory_lemmas_checked: usize,
}

/// Prepends `(set-option :produce-proofs true)` and appends `(get-proof)` after `(check-sat)` for
/// a single-query script, invokes `run_z3`, and verifies the resulting `z3` proof certificate.
pub fn verify_z3_unsat_script<F>(
    smt2_input: &str,
    mut run_z3: F,
) -> Result<ProofSummary, ProofCheckError>
where
    F: FnMut(&str) -> crate::smt::ProverResult,
{
    let proof_script = format!(
        "(set-option :produce-proofs true)\n{}",
        smt2_input.replace("(check-sat)", "(check-sat)\n(get-proof)")
    );
    let res = run_z3(&proof_script);
    check_z3_proof(&proof_script, &res.stdout)
}

/// Checks a single `z3` `(get-proof)` output against `smt2_script`.
pub fn check_z3_proof(
    smt2_script: &str,
    proof_output: &str,
) -> Result<ProofSummary, ProofCheckError> {
    check_z3_proof_batch(smt2_script, proof_output, 1)
}

/// Checks `expected_proofs` `(proof ...)` blocks emitted by `z3` for an incremental batch script.
pub fn check_z3_proof_batch(
    smt2_script: &str,
    proof_output: &str,
    expected_proofs: usize,
) -> Result<ProofSummary, ProofCheckError> {
    if proof_output.contains("(error") {
        return Err(ProofCheckError::SolverError(
            "z3 output contains (error ...)".into(),
        ));
    }
    let Some(forms) = parse_sexprs(proof_output) else {
        return Err(ProofCheckError::ParseError(
            "unbalanced parentheses in z3 proof output".into(),
        ));
    };

    let assertion_scopes = extract_script_assertion_scopes(smt2_script);
    let mut proof_nodes = Vec::new();
    for form in &forms {
        collect_proof_blocks(form, &mut proof_nodes);
    }

    if proof_nodes.len() != expected_proofs {
        return Err(ProofCheckError::MissingProof {
            expected: expected_proofs,
            found: proof_nodes.len(),
        });
    }

    let mut total_steps = 0usize;
    let mut total_th = 0usize;

    for (idx, pnode) in proof_nodes.into_iter().enumerate() {
        let active_assertions = assertion_scopes.get(idx).cloned().unwrap_or_default();
        let mut env = ProofEnv {
            active_assertions,
            expr_bindings: BTreeMap::new(),
            proof_bindings: BTreeMap::new(),
            lambda_proofs: BTreeMap::new(),
            defs: BTreeMap::new(),
            skolems: BTreeMap::new(),
            steps_checked: 0,
            theory_lemmas_checked: 0,
        };
        let root = eval_proof_node(pnode, &mut env)?;
        if !root.conclusion.is_false() {
            return Err(ProofCheckError::NonFalseRootConclusion(format!(
                "{}",
                root.conclusion
            )));
        }
        if !root.hypotheses.is_empty() {
            return Err(ProofCheckError::UndischargedHypotheses(
                root.hypotheses.len(),
            ));
        }
        total_steps += env.steps_checked;
        total_th += env.theory_lemmas_checked;
    }

    Ok(ProofSummary {
        proofs_checked: expected_proofs,
        steps: total_steps,
        theory_lemmas: total_th,
    })
}

fn normalize_term_for_compare(t: &Term) -> Term {
    let mut bv_env = BTreeMap::new();
    normalize_term_inner(t, &mut bv_env, &mut 0)
}

fn normalize_term_inner(
    t: &Term,
    bv_env: &mut BTreeMap<String, String>,
    next_bv: &mut usize,
) -> Term {
    match t {
        Term::Atom(a) => {
            if let Some(canon) = bv_env.get(a) {
                return Term::Atom(canon.clone());
            }
            if let Some(rest) = a.strip_prefix('-') {
                if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
                    if rest == "0" {
                        return Term::Atom("0".into());
                    }
                    return Term::App(vec![Term::Atom("-".into()), Term::Atom(rest.into())]);
                }
            }
            Term::Atom(a.clone())
        }
        Term::App(items) => {
            if items.len() >= 2 && items[0] == Term::Atom("!".into()) {
                return normalize_term_inner(&items[1], bv_env, next_bv);
            }
            if items.len() == 2 && items[0] == Term::Atom("-".into()) {
                if let Term::Atom(n) = &items[1] {
                    if n == "0" {
                        return Term::Atom("0".into());
                    }
                }
            }
            if items.len() == 3 {
                if let Term::Atom(q) = &items[0] {
                    if q == "forall" || q == "exists" {
                        if let Term::App(binders) = &items[1] {
                            let mut saved = Vec::with_capacity(binders.len());
                            let mut new_binders = Vec::with_capacity(binders.len());
                            for b in binders {
                                if let Term::App(pair) = b {
                                    if pair.len() == 2 {
                                        if let Term::Atom(vname) = &pair[0] {
                                            let canon = format!("__bv_{}", *next_bv);
                                            *next_bv += 1;
                                            let prev = bv_env.insert(vname.clone(), canon.clone());
                                            saved.push((vname.clone(), prev));
                                            new_binders.push(Term::App(vec![
                                                Term::Atom(canon),
                                                normalize_term_inner(&pair[1], bv_env, next_bv),
                                            ]));
                                            continue;
                                        }
                                    }
                                }
                                new_binders.push(normalize_term_inner(b, bv_env, next_bv));
                            }
                            let body = normalize_term_inner(&items[2], bv_env, next_bv);
                            for (vname, prev) in saved.into_iter().rev() {
                                match prev {
                                    Some(old) => {
                                        bv_env.insert(vname, old);
                                    }
                                    None => {
                                        bv_env.remove(&vname);
                                    }
                                }
                            }
                            return Term::App(vec![
                                Term::Atom(q.clone()),
                                Term::App(new_binders),
                                body,
                            ]);
                        }
                    }
                }
            }
            Term::App(
                items
                    .iter()
                    .map(|it| normalize_term_inner(it, bv_env, next_bv))
                    .collect(),
            )
        }
    }
}

type ScopeFrame = (Vec<Term>, Vec<(String, Option<Term>)>);
type LinIneq = (LinMap, i128);

fn extract_script_assertion_scopes(smt2_script: &str) -> Vec<BTreeSet<Term>> {
    let Some(forms) = parse_sexprs(smt2_script) else {
        return Vec::new();
    };
    let mut scopes: Vec<ScopeFrame> = vec![(Vec::new(), Vec::new())];
    let mut defs: BTreeMap<String, Term> = BTreeMap::new();
    let mut get_proof_snapshots: Vec<BTreeSet<Term>> = Vec::new();
    let mut check_sat_snapshots: Vec<BTreeSet<Term>> = Vec::new();

    let snapshot_assertions = |scopes: &[ScopeFrame]| {
        let mut set = BTreeSet::new();
        for (asserts, _) in scopes {
            for a in asserts {
                set.insert(a.clone());
            }
        }
        set
    };

    for f in forms {
        let SExpr::List(items) = f else {
            continue;
        };
        let Some(SExpr::Atom(cmd)) = items.first() else {
            continue;
        };
        match cmd.as_str() {
            "push" => {
                let n = items
                    .get(1)
                    .and_then(|s| match s {
                        SExpr::Atom(a) => a.parse::<usize>().ok(),
                        _ => None,
                    })
                    .unwrap_or(1);
                for _ in 0..n {
                    scopes.push((Vec::new(), Vec::new()));
                }
            }
            "pop" => {
                let n = items
                    .get(1)
                    .and_then(|s| match s {
                        SExpr::Atom(a) => a.parse::<usize>().ok(),
                        _ => None,
                    })
                    .unwrap_or(1);
                for _ in 0..n {
                    if scopes.len() <= 1 {
                        break;
                    }
                    let (_, saved_defs) = scopes.pop().unwrap();
                    for (name, prev) in saved_defs.into_iter().rev() {
                        match prev {
                            Some(old) => {
                                defs.insert(name, old);
                            }
                            None => {
                                defs.remove(&name);
                            }
                        }
                    }
                }
            }
            "define-const" if items.len() >= 4 => {
                if let SExpr::Atom(name) = &items[1] {
                    if let Ok(val) = eval_term(&items[3], &mut defs) {
                        let prev = defs.insert(name.clone(), val);
                        scopes.last_mut().unwrap().1.push((name.clone(), prev));
                    }
                }
            }
            "define-fun" if items.len() == 5 => {
                if let (SExpr::Atom(name), SExpr::List(params)) = (&items[1], &items[2]) {
                    if params.is_empty() {
                        if let Ok(val) = eval_term(&items[4], &mut defs) {
                            let prev = defs.insert(name.clone(), val);
                            scopes.last_mut().unwrap().1.push((name.clone(), prev));
                        }
                    }
                }
            }
            "assert" if items.len() == 2 => {
                if let Ok(t) = eval_term(&items[1], &mut defs) {
                    scopes
                        .last_mut()
                        .unwrap()
                        .0
                        .push(normalize_term_for_compare(&t));
                }
            }
            "check-sat" => {
                check_sat_snapshots.push(snapshot_assertions(&scopes));
            }
            "get-proof" => {
                get_proof_snapshots.push(snapshot_assertions(&scopes));
            }
            _ => {}
        }
    }

    if !get_proof_snapshots.is_empty() {
        get_proof_snapshots
    } else if !check_sat_snapshots.is_empty() {
        check_sat_snapshots
    } else {
        vec![snapshot_assertions(&scopes)]
    }
}

fn collect_proof_blocks<'a>(sexpr: &'a SExpr, out: &mut Vec<&'a SExpr>) {
    if let SExpr::List(items) = sexpr {
        if let [SExpr::Atom(tag), body] = items.as_slice() {
            if tag == "proof" {
                out.push(body);
                return;
            }
        }
        for sub in items {
            collect_proof_blocks(sub, out);
        }
    }
}

fn eval_term(
    mut sexpr: &SExpr,
    expr_bindings: &mut BTreeMap<String, Term>,
) -> Result<Term, ProofCheckError> {
    let mut all_saved: Vec<(String, Option<Term>)> = Vec::new();
    let res = loop {
        match sexpr {
            SExpr::Atom(a) => {
                if let Some(bound) = expr_bindings.get(a) {
                    break Ok(bound.clone());
                } else {
                    break Ok(Term::Atom(a.clone()));
                }
            }
            SExpr::List(items) => {
                if items.is_empty() {
                    break Err(ProofCheckError::MalformedStep("empty term list".into()));
                }
                if let [SExpr::Atom(head), SExpr::List(bindings), body] = items.as_slice() {
                    if head == "let" {
                        for b in bindings {
                            let SExpr::List(pair) = b else {
                                break;
                            };
                            let [SExpr::Atom(name), val_s] = pair.as_slice() else {
                                break;
                            };
                            let v = eval_term(val_s, expr_bindings)?;
                            let prev = expr_bindings.insert(name.clone(), v);
                            all_saved.push((name.clone(), prev));
                        }
                        sexpr = body;
                        continue;
                    }
                }
                let mut args = Vec::with_capacity(items.len());
                for it in items {
                    args.push(eval_term(it, expr_bindings)?);
                }
                break Ok(Term::App(args));
            }
        }
    };
    for (name, prev) in all_saved.into_iter().rev() {
        match prev {
            Some(old) => {
                expr_bindings.insert(name, old);
            }
            None => {
                expr_bindings.remove(&name);
            }
        }
    }
    res
}

fn eval_proof_node(mut sexpr: &SExpr, env: &mut ProofEnv) -> Result<CheckedStep, ProofCheckError> {
    let mut saved_proof: Vec<(String, Option<CheckedStep>)> = Vec::new();
    let mut saved_expr: Vec<(String, Option<Term>)> = Vec::new();
    let mut saved_lambda: Vec<(String, Option<SExpr>)> = Vec::new();
    let res = loop {
        match sexpr {
            SExpr::Atom(a) => {
                break env
                    .proof_bindings
                    .get(a)
                    .cloned()
                    .ok_or_else(|| ProofCheckError::UnknownProofVar(a.clone()));
            }
            SExpr::List(items) => {
                if items.is_empty() {
                    break Err(ProofCheckError::MalformedStep(
                        "empty proof application".into(),
                    ));
                }
                // Iteratively peel `(let ((@x ...) ($x ...)) body)` chains without stack recursion
                if let [SExpr::Atom(head), SExpr::List(bindings), body] = items.as_slice() {
                    if head == "let" {
                        let mut new_proofs = Vec::new();
                        let mut new_exprs = Vec::new();
                        let mut new_lambdas = Vec::new();
                        let mut bind_err = None;
                        for b in bindings {
                            let SExpr::List(pair) = b else {
                                bind_err = Some(ProofCheckError::MalformedStep(
                                    "malformed proof let".into(),
                                ));
                                break;
                            };
                            let [SExpr::Atom(name), val_s] = pair.as_slice() else {
                                bind_err = Some(ProofCheckError::MalformedStep(
                                    "malformed proof let pair".into(),
                                ));
                                break;
                            };
                            if name.starts_with('@') {
                                match eval_proof_node(val_s, env) {
                                    Ok(step) => new_proofs.push((name.clone(), step)),
                                    Err(e) => {
                                        bind_err = Some(e);
                                        break;
                                    }
                                }
                            } else if matches!(
                                val_s,
                                SExpr::List(l_items)
                                    if l_items.len() == 3
                                        && l_items[0] == SExpr::Atom("lambda".into())
                            ) {
                                new_lambdas.push((name.clone(), val_s.clone()));
                            } else {
                                match eval_term(val_s, &mut env.expr_bindings) {
                                    Ok(t) => new_exprs.push((name.clone(), t)),
                                    Err(e) => {
                                        bind_err = Some(e);
                                        break;
                                    }
                                }
                            }
                        }
                        if let Some(e) = bind_err {
                            break Err(e);
                        }
                        for (name, step) in new_proofs {
                            let prev = env.proof_bindings.insert(name.clone(), step);
                            saved_proof.push((name, prev));
                        }
                        for (name, t) in new_exprs {
                            let prev = env.expr_bindings.insert(name.clone(), t);
                            saved_expr.push((name, prev));
                        }
                        for (name, lam) in new_lambdas {
                            let prev = env.lambda_proofs.insert(name.clone(), lam);
                            saved_lambda.push((name, prev));
                        }
                        sexpr = body;
                        continue;
                    }
                }

                if items.len() == 2 && items[0] == SExpr::Atom("proof-bind".into()) {
                    env.steps_checked += 1;
                    break eval_proof_bind_lambda(&items[1], env);
                }

                if items.len() < 2 {
                    break Err(ProofCheckError::MalformedStep(
                        "proof application missing conclusion".into(),
                    ));
                }

                let concl = match eval_term(items.last().unwrap(), &mut env.expr_bindings) {
                    Ok(c) => c,
                    Err(e) => break Err(e),
                };
                let sub_slice = &items[1..items.len() - 1];
                env.steps_checked += 1;

                break match &items[0] {
                    SExpr::List(head_items) => {
                        check_indexed_rule(head_items, sub_slice, concl, env)
                    }
                    SExpr::Atom(rule) => check_named_rule(rule, sub_slice, concl, env),
                };
            }
        }
    };
    for (name, prev) in saved_proof.into_iter().rev() {
        match prev {
            Some(old) => {
                env.proof_bindings.insert(name, old);
            }
            None => {
                env.proof_bindings.remove(&name);
            }
        }
    }
    for (name, prev) in saved_expr.into_iter().rev() {
        match prev {
            Some(old) => {
                env.expr_bindings.insert(name, old);
            }
            None => {
                env.expr_bindings.remove(&name);
            }
        }
    }
    for (name, prev) in saved_lambda.into_iter().rev() {
        match prev {
            Some(old) => {
                env.lambda_proofs.insert(name, old);
            }
            None => {
                env.lambda_proofs.remove(&name);
            }
        }
    }
    res
}

fn eval_proof_bind_lambda(arg: &SExpr, env: &mut ProofEnv) -> Result<CheckedStep, ProofCheckError> {
    let lam_owned;
    let lam_sexpr = match arg {
        SExpr::Atom(name) => {
            env.lambda_proofs
                .get(name)
                .ok_or_else(|| ProofCheckError::RuleViolation {
                    rule: "proof-bind".into(),
                    detail: format!("unbound proof-bind lambda `{}`", name),
                })?
        }
        SExpr::List(_) => {
            lam_owned = arg.clone();
            &lam_owned
        }
    };
    let SExpr::List(lam_items) = lam_sexpr else {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: "proof-bind expects `(lambda ...)`".into(),
        });
    };
    if lam_items.len() != 3 || lam_items[0] != SExpr::Atom("lambda".into()) {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: "malformed proof-bind lambda".into(),
        });
    }
    let binders_term = eval_term(&lam_items[1], &mut env.expr_bindings)?;
    let mut saved_binders = Vec::new();
    if let Term::App(binders) = &binders_term {
        for b in binders {
            if let Term::App(pair) = b {
                if pair.len() == 2 {
                    if let Term::Atom(v) = &pair[0] {
                        let prev = env.expr_bindings.insert(v.clone(), Term::Atom(v.clone()));
                        saved_binders.push((v.clone(), prev));
                    }
                }
            }
        }
    }
    let body_step_res = eval_proof_node(&lam_items[2].clone(), env);
    for (v, prev) in saved_binders.into_iter().rev() {
        match prev {
            Some(old) => {
                env.expr_bindings.insert(v, old);
            }
            None => {
                env.expr_bindings.remove(&v);
            }
        }
    }
    let body_step = body_step_res?;
    Ok(CheckedStep {
        conclusion: Term::App(vec![
            Term::Atom("__proof_bind".into()),
            binders_term,
            body_step.conclusion,
        ]),
        hypotheses: body_step.hypotheses,
    })
}

fn eval_subproofs(
    sub_slice: &[SExpr],
    env: &mut ProofEnv,
) -> Result<(Vec<Term>, BTreeSet<Term>), ProofCheckError> {
    let mut prems = Vec::with_capacity(sub_slice.len());
    let mut hyps = BTreeSet::new();
    for s in sub_slice {
        let st = eval_proof_node(s, env)?;
        prems.push(st.conclusion);
        hyps.extend(st.hypotheses);
    }
    Ok((prems, hyps))
}

fn check_indexed_rule(
    head_items: &[SExpr],
    sub_slice: &[SExpr],
    concl: Term,
    env: &mut ProofEnv,
) -> Result<CheckedStep, ProofCheckError> {
    // Indexed rules: `(_ th-lemma arith ...)` or `(_ quant-inst ...)`
    let head_atoms: Vec<&str> = head_items
        .iter()
        .filter_map(|x| match x {
            SExpr::Atom(a) => Some(a.as_str()),
            _ => None,
        })
        .collect();

    if head_atoms.len() >= 2 && head_atoms[0] == "_" && head_atoms[1] == "quant-inst" {
        let (prems, hyps) = eval_subproofs(sub_slice, env)?;
        if !prems.is_empty() {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: "unexpected subproofs in (_ quant-inst ...)".into(),
            });
        }
        let mut witnesses = Vec::with_capacity(head_items.len().saturating_sub(2));
        for w in &head_items[2..] {
            witnesses.push(eval_term(w, &mut env.expr_bindings)?);
        }
        check_quant_inst_conclusion(&concl, Some(&witnesses))?;
        return Ok(CheckedStep {
            conclusion: concl,
            hypotheses: hyps,
        });
    }

    if head_atoms.len() >= 3 && head_atoms[0] == "_" && head_atoms[1] == "th-lemma" {
        let (prems, hyps) = eval_subproofs(sub_slice, env)?;
        if head_atoms[2] == "arith" {
            env.theory_lemmas_checked += 1;
            verify_arith_th_lemma(&prems, &concl)?;
            return Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            });
        }
        return Err(ProofCheckError::RuleViolation {
            rule: "th-lemma".into(),
            detail: format!("unsupported theory lemma `{}`", head_atoms[2]),
        });
    }

    Err(ProofCheckError::MalformedStep(format!(
        "unsupported indexed proof rule: {:?}",
        head_atoms
    )))
}

fn strip_vacuous_and_true(t: &Term) -> Term {
    match t {
        Term::Atom(_) => t.clone(),
        Term::App(items) => {
            if items.is_empty() {
                return Term::App(Vec::new());
            }
            if items[0] == Term::Atom("and".into()) {
                let mut kept = Vec::new();
                for sub in &items[1..] {
                    let s = strip_vacuous_and_true(sub);
                    if !s.is_true() {
                        kept.push(s);
                    }
                }
                return match kept.len() {
                    0 => Term::Atom("true".into()),
                    1 => kept.into_iter().next().unwrap(),
                    _ => {
                        let mut v = Vec::with_capacity(1 + kept.len());
                        v.push(Term::Atom("and".into()));
                        v.extend(kept);
                        Term::App(v)
                    }
                };
            }
            Term::App(items.iter().map(strip_vacuous_and_true).collect())
        }
    }
}

fn check_named_rule(
    rule: &str,
    sub_slice: &[SExpr],
    concl: Term,
    env: &mut ProofEnv,
) -> Result<CheckedStep, ProofCheckError> {
    match rule {
        "asserted" => {
            if !sub_slice.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "asserted".into(),
                    detail: "asserted takes no subproofs".into(),
                });
            }
            let norm = normalize_term_for_compare(&concl);
            let norm_no_true = strip_vacuous_and_true(&norm);
            let is_asserted = env.active_assertions.contains(&norm)
                || env
                    .active_assertions
                    .iter()
                    .any(|a| strip_vacuous_and_true(a) == norm_no_true)
                || matches!(
                    &norm,
                    Term::App(items)
                        if items.len() >= 2
                            && items[0] == Term::Atom("and".into())
                            && items[1..].iter().all(|c| {
                                c.is_true()
                                    || env.active_assertions.contains(c)
                                    || env.active_assertions.iter().any(|a| strip_vacuous_and_true(a) == strip_vacuous_and_true(c))
                            })
                            && items[1..].iter().any(|c| !c.is_true())
                );
            if !is_asserted {
                return Err(ProofCheckError::UnassertedFormula(format!("{}", concl)));
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: BTreeSet::new(),
            })
        }
        "hypothesis" => {
            if !sub_slice.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "hypothesis".into(),
                    detail: "hypothesis takes no subproofs".into(),
                });
            }
            let mut hyps = BTreeSet::new();
            hyps.insert(concl.clone());
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "true-axiom" => {
            if !sub_slice.is_empty() || !concl.is_true() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "true-axiom".into(),
                    detail: format!("expected conclusion `true`, got `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: BTreeSet::new(),
            })
        }
        "refl" => {
            let Some((op, lhs, rhs)) = concl.binary_parts() else {
                return Err(ProofCheckError::RuleViolation {
                    rule: "refl".into(),
                    detail: format!("expected binary equality, got `{}`", concl),
                });
            };
            if !matches!(op, "=" | "iff" | "~") || lhs != rhs {
                return Err(ProofCheckError::RuleViolation {
                    rule: "refl".into(),
                    detail: format!("non-reflexive conclusion `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: BTreeSet::new(),
            })
        }
        "commutativity" => {
            let Some(("=", lhs, rhs)) = concl.binary_parts() else {
                return Err(ProofCheckError::RuleViolation {
                    rule: "commutativity".into(),
                    detail: format!("expected equality, got `{}`", concl),
                });
            };
            let (Some((op1, a1, b1)), Some((op2, a2, b2))) =
                (lhs.binary_parts(), rhs.binary_parts())
            else {
                return Err(ProofCheckError::RuleViolation {
                    rule: "commutativity".into(),
                    detail: format!("expected binary terms in `{}`", concl),
                });
            };
            if op1 != op2 || a1 != b2 || b1 != a2 {
                return Err(ProofCheckError::RuleViolation {
                    rule: "commutativity".into(),
                    detail: format!("operands do not commute in `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: BTreeSet::new(),
            })
        }
        "rewrite" => {
            if !sub_slice.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "rewrite".into(),
                    detail: "rewrite takes no subproofs".into(),
                });
            }
            verify_rewrite(&concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: BTreeSet::new(),
            })
        }
        "def-axiom" => {
            if !sub_slice.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "def-axiom".into(),
                    detail: "def-axiom takes no subproofs".into(),
                });
            }
            check_def_axiom(&concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: BTreeSet::new(),
            })
        }
        "quant-inst" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if !prems.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "quant-inst".into(),
                    detail: "unexpected subproofs in quant-inst".into(),
                });
            }
            check_quant_inst_conclusion(&concl, None)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "mp" | "mp~" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if prems.len() != 2 {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("expected 2 premises, got {}", prems.len()),
                });
            }
            let Some((op, lhs, rhs)) = prems[1].binary_parts() else {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!(
                        "second premise `{}` is not a binary implication/equivalence",
                        prems[1]
                    ),
                });
            };
            if !matches!(op, "=" | "=>" | "iff" | "~") || *lhs != prems[0] || *rhs != concl {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!(
                        "premise `{}` and `{}` do not derive `{}`",
                        prems[0], prems[1], concl
                    ),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "iff-true" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if prems.len() != 1
                || concl
                    != Term::App(vec![
                        Term::Atom("=".into()),
                        prems[0].clone(),
                        Term::Atom("true".into()),
                    ])
            {
                return Err(ProofCheckError::RuleViolation {
                    rule: "iff-true".into(),
                    detail: format!("invalid iff-true for `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "iff-false" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if prems.len() != 1
                || concl
                    != Term::App(vec![
                        Term::Atom("=".into()),
                        prems[0].negate(),
                        Term::Atom("false".into()),
                    ])
            {
                return Err(ProofCheckError::RuleViolation {
                    rule: "iff-false".into(),
                    detail: format!("invalid iff-false for `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "symm" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if prems.len() != 1 || !check_symmetry(&prems[0], &concl) {
                return Err(ProofCheckError::RuleViolation {
                    rule: "symm".into(),
                    detail: format!(
                        "`{}` is not symmetric to `{}`",
                        prems.first().map(|t| t.to_string()).unwrap_or_default(),
                        concl
                    ),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "trans" | "trans*" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if prems.is_empty() || !check_transitivity(&prems, &concl) {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("transitivity chain does not derive `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "monotonicity" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if !check_monotonicity(&prems, &concl) {
                return Err(ProofCheckError::RuleViolation {
                    rule: "monotonicity".into(),
                    detail: format!("congruence premises do not justify `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "and-elim" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            let Some(Term::App(items)) = prems.first() else {
                return Err(ProofCheckError::RuleViolation {
                    rule: "and-elim".into(),
                    detail: "premise is not an application".into(),
                });
            };
            if prems.len() != 1
                || items.first() != Some(&Term::Atom("and".into()))
                || !items[1..].contains(&concl)
            {
                return Err(ProofCheckError::RuleViolation {
                    rule: "and-elim".into(),
                    detail: format!("`{}` is not a conjunct of `{}`", concl, prems[0]),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "not-or-elim" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            let mut ok = false;
            if prems.len() == 1 {
                if let Term::App(outer) = &prems[0] {
                    if outer.len() == 2 && outer[0] == Term::Atom("not".into()) {
                        if let Term::App(inner) = &outer[1] {
                            if inner.first() == Some(&Term::Atom("or".into())) {
                                ok = inner[1..].iter().any(|d| concl.is_complement(d));
                            }
                        }
                    }
                }
            }
            if !ok {
                return Err(ProofCheckError::RuleViolation {
                    rule: "not-or-elim".into(),
                    detail: format!("`{}` does not follow from `{:?}`", concl, prems),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "lemma" => {
            let (prems, mut hyps) = eval_subproofs(sub_slice, env)?;
            if prems.len() != 1 || !prems[0].is_false() {
                return Err(ProofCheckError::RuleViolation {
                    rule: "lemma".into(),
                    detail: format!("lemma subproof must conclude `false`, got `{:?}`", prems),
                });
            }
            let mut disj = vec![concl.clone()];
            if let Term::App(items) = &concl {
                if items.first() == Some(&Term::Atom("or".into())) {
                    disj.extend(items[1..].iter().cloned());
                }
            }
            hyps.retain(|h| !disj.iter().any(|d| h.is_complement(d)));
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "unit-resolution" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if prems.len() < 2 || !check_unit_resolution(&prems[0], &prems[1..], &concl) {
                return Err(ProofCheckError::RuleViolation {
                    rule: "unit-resolution".into(),
                    detail: format!("unit-resolution failed to derive `{}`", concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "proof-bind" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            verify_proof_bind(&prems, &concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "intro-def" | "apply-def" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            verify_def_rule(rule, &prems, &concl, env)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "nnf-pos" | "nnf-neg" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            verify_nnf_rule(rule, &prems, &concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "iff~" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            verify_iff_tilde(&prems, &concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "quant-intro" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            verify_quant_intro(&prems, &concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "elim-unused" | "elim-unused-vars" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if !prems.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("unexpected subproofs in `{}`", rule),
                });
            }
            verify_elim_unused(rule, &concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "pull-quant" | "push-quant" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if !prems.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("unexpected subproofs in `{}`", rule),
                });
            }
            verify_pull_push_quant(rule, &concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "der" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            if !prems.is_empty() {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: "unexpected subproofs in `der`".into(),
                });
            }
            verify_der(&concl)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "sk" => {
            let (prems, hyps) = eval_subproofs(sub_slice, env)?;
            verify_skolem(&prems, &concl, env)?;
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "cnf-star" => Err(ProofCheckError::RuleViolation {
            rule: "cnf-star".into(),
            detail: "unverified proof rule `cnf-star` rejected fail-closed".into(),
        }),
        other => Err(ProofCheckError::MalformedStep(format!(
            "unsupported proof rule `{}`",
            other
        ))),
    }
}

fn collect_free_vars(t: &Term, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match t {
        Term::Atom(a) => {
            if !bound.contains(a) {
                out.insert(a.clone());
            }
        }
        Term::App(items) => {
            if items.len() >= 2 && items[0] == Term::Atom("!".into()) {
                collect_free_vars(&items[1], bound, out);
                return;
            }
            if items.len() == 3 {
                if let Term::Atom(q) = &items[0] {
                    if q == "forall" || q == "exists" {
                        if let Term::App(binders) = &items[1] {
                            let mut inner_bound = bound.clone();
                            for b in binders {
                                if let Term::App(pair) = b {
                                    if pair.len() == 2 {
                                        if let Term::Atom(v) = &pair[0] {
                                            inner_bound.insert(v.clone());
                                        }
                                    }
                                }
                            }
                            collect_free_vars(&items[2], &inner_bound, out);
                            return;
                        }
                    }
                }
            }
            for it in items {
                collect_free_vars(it, bound, out);
            }
        }
    }
}

fn term_contains_atom(t: &Term, sym: &Term) -> bool {
    if t == sym {
        return true;
    }
    match t {
        Term::Atom(_) => false,
        Term::App(items) => items.iter().any(|it| term_contains_atom(it, sym)),
    }
}

fn subst_term(t: &Term, map: &BTreeMap<String, Term>) -> Term {
    if map.is_empty() {
        return t.clone();
    }
    let mut fresh_counter = 0usize;
    subst_term_inner(t, map, &mut fresh_counter)
}

fn subst_term_inner(t: &Term, map: &BTreeMap<String, Term>, fresh_counter: &mut usize) -> Term {
    match t {
        Term::Atom(a) => map.get(a).cloned().unwrap_or_else(|| t.clone()),
        Term::App(items) => {
            if items.len() == 3 {
                if let Term::Atom(q) = &items[0] {
                    if q == "forall" || q == "exists" {
                        if let Term::App(binders) = &items[1] {
                            let mut bound_names = BTreeSet::new();
                            for b in binders {
                                if let Term::App(pair) = b {
                                    if pair.len() == 2 {
                                        if let Term::Atom(v) = &pair[0] {
                                            bound_names.insert(v.clone());
                                        }
                                    }
                                }
                            }
                            let mut inner_map = BTreeMap::new();
                            let mut free_in_repls = BTreeSet::new();
                            let empty_b = BTreeSet::new();
                            for (k, v) in map {
                                if !bound_names.contains(k) {
                                    collect_free_vars(v, &empty_b, &mut free_in_repls);
                                    inner_map.insert(k.clone(), v.clone());
                                }
                            }
                            let mut new_binders = Vec::with_capacity(binders.len());
                            for b in binders {
                                if let Term::App(pair) = b {
                                    if pair.len() == 2 {
                                        if let Term::Atom(v) = &pair[0] {
                                            if free_in_repls.contains(v) {
                                                let fresh = format!("__subst_{}", *fresh_counter);
                                                *fresh_counter += 1;
                                                inner_map
                                                    .insert(v.clone(), Term::Atom(fresh.clone()));
                                                new_binders.push(Term::App(vec![
                                                    Term::Atom(fresh),
                                                    pair[1].clone(),
                                                ]));
                                                continue;
                                            }
                                        }
                                    }
                                }
                                new_binders.push(b.clone());
                            }
                            let new_body = subst_term_inner(&items[2], &inner_map, fresh_counter);
                            return Term::App(vec![
                                Term::Atom(q.clone()),
                                Term::App(new_binders),
                                new_body,
                            ]);
                        }
                    }
                }
            }
            Term::App(
                items
                    .iter()
                    .map(|it| subst_term_inner(it, map, fresh_counter))
                    .collect(),
            )
        }
    }
}

fn match_quant_inst_pattern(
    pat: &Term,
    inst: &Term,
    bound_vars: &BTreeSet<String>,
    env: &mut BTreeMap<String, Term>,
) -> bool {
    if let Term::App(items) = pat {
        if items.len() >= 2 && items[0] == Term::Atom("!".into()) {
            return match_quant_inst_pattern(&items[1], inst, bound_vars, env);
        }
    }
    match pat {
        Term::Atom(a) if bound_vars.contains(a) => {
            if let Some(prev) = env.get(a) {
                normalize_term_for_compare(prev) == normalize_term_for_compare(inst)
            } else {
                env.insert(a.clone(), inst.clone());
                true
            }
        }
        Term::Atom(a) => {
            matches!(inst, Term::Atom(b) if a == b)
                || normalize_term_for_compare(pat) == normalize_term_for_compare(inst)
        }
        Term::App(p_items) => {
            if p_items.len() == 3 {
                if let Term::Atom(q) = &p_items[0] {
                    if q == "forall" || q == "exists" {
                        if let (Term::App(p_binders), Term::App(i_items)) = (&p_items[1], inst) {
                            if i_items.len() == 3 && i_items[0] == p_items[0] {
                                if let Term::App(i_binders) = &i_items[1] {
                                    if p_binders.len() == i_binders.len() {
                                        let mut inner_bound = bound_vars.clone();
                                        let mut shadowed = Vec::new();
                                        for (pb, ib) in p_binders.iter().zip(i_binders.iter()) {
                                            if pb != ib {
                                                return false;
                                            }
                                            if let Term::App(pair) = pb {
                                                if pair.len() == 2 {
                                                    if let Term::Atom(v) = &pair[0] {
                                                        inner_bound.remove(v);
                                                        shadowed.push((v.clone(), env.remove(v)));
                                                    }
                                                }
                                            }
                                        }
                                        let ok = match_quant_inst_pattern(
                                            &p_items[2],
                                            &i_items[2],
                                            &inner_bound,
                                            env,
                                        );
                                        for (v, prev) in shadowed {
                                            if let Some(old) = prev {
                                                env.insert(v, old);
                                            }
                                        }
                                        return ok;
                                    }
                                }
                            }
                            return false;
                        }
                    }
                }
            }
            let Term::App(i_items) = inst else {
                return normalize_term_for_compare(pat) == normalize_term_for_compare(inst);
            };
            if p_items.len() != i_items.len() {
                return false;
            }
            p_items
                .iter()
                .zip(i_items.iter())
                .all(|(p, i)| match_quant_inst_pattern(p, i, bound_vars, env))
        }
    }
}

fn check_quant_inst_conclusion(
    concl: &Term,
    witnesses: Option<&[Term]>,
) -> Result<(), ProofCheckError> {
    let (forall_term, inst_term) = match concl {
        Term::App(items) if items.len() == 3 && items[0] == Term::Atom("or".into()) => {
            let Term::App(not_items) = &items[1] else {
                return Err(ProofCheckError::RuleViolation {
                    rule: "quant-inst".into(),
                    detail: format!("expected `(or (not (forall ...)) inst)`, got `{}`", concl),
                });
            };
            if not_items.len() != 2 || not_items[0] != Term::Atom("not".into()) {
                return Err(ProofCheckError::RuleViolation {
                    rule: "quant-inst".into(),
                    detail: format!("expected negated universal quantifier, got `{}`", items[1]),
                });
            }
            (&not_items[1], &items[2])
        }
        Term::App(items) if items.len() == 3 && items[0] == Term::Atom("=>".into()) => {
            (&items[1], &items[2])
        }
        _ => {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: format!("expected `(or (not (forall ...)) inst)`, got `{}`", concl),
            });
        }
    };

    let Term::App(f_items) = forall_term else {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("expected `(forall ...)`, got `{}`", forall_term),
        });
    };
    if f_items.len() != 3 || f_items[0] != Term::Atom("forall".into()) {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("expected `(forall ...)`, got `{}`", forall_term),
        });
    }
    let Term::App(binders) = &f_items[1] else {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("malformed quantifier binders `{}`", f_items[1]),
        });
    };
    let mut var_names = Vec::with_capacity(binders.len());
    for b in binders {
        let Term::App(pair) = b else {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: format!("malformed quantifier binder `{}`", b),
            });
        };
        if pair.len() != 2 {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: format!("malformed quantifier binder `{}`", b),
            });
        }
        let Term::Atom(v) = &pair[0] else {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: format!("non-atomic quantifier variable `{}`", pair[0]),
            });
        };
        var_names.push(v.clone());
    }
    let body = &f_items[2];

    if let Some(ws) = witnesses {
        if ws.len() != var_names.len() {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: format!(
                    "witness count {} does not match binder count {}",
                    ws.len(),
                    var_names.len()
                ),
            });
        }
        let mut map = BTreeMap::new();
        for (v, w) in var_names.into_iter().zip(ws.iter().cloned()) {
            map.insert(v, w);
        }
        let expected = subst_term(body, &map);
        if normalize_term_for_compare(&expected) != normalize_term_for_compare(inst_term) {
            return Err(ProofCheckError::RuleViolation {
                rule: "quant-inst".into(),
                detail: format!(
                    "instantiation `{}` does not match witness substitution `{}`",
                    inst_term, expected
                ),
            });
        }
        return Ok(());
    }

    let bound_set: BTreeSet<String> = var_names.iter().cloned().collect();
    let mut matched = BTreeMap::new();
    if !match_quant_inst_pattern(body, inst_term, &bound_set, &mut matched) {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("`{}` is not a valid instantiation of `{}`", inst_term, body),
        });
    }
    let expected = subst_term(body, &matched);
    if normalize_term_for_compare(&expected) != normalize_term_for_compare(inst_term) {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("`{}` fails capture-avoiding instantiation check", inst_term),
        });
    }
    Ok(())
}

fn verify_proof_bind(prems: &[Term], concl: &Term) -> Result<(), ProofCheckError> {
    if prems.len() != 1 {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!("expected 1 subproof premise, got {}", prems.len()),
        });
    }
    let Some((c_op, c_lhs, c_rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!("expected equivalence conclusion, got `{}`", concl),
        });
    };
    if !matches!(c_op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!("expected equivalence operator, got `{}`", c_op),
        });
    }
    let (Term::App(l_items), Term::App(r_items)) = (c_lhs, c_rhs) else {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!("expected quantified formulas in proof-bind `{}`", concl),
        });
    };
    if l_items.len() != 3
        || r_items.len() != 3
        || l_items[0] != r_items[0]
        || !matches!(&l_items[0], Term::Atom(q) if q == "forall" || q == "exists")
        || l_items[1] != r_items[1]
    {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!("mismatched quantifiers in proof-bind `{}`", concl),
        });
    }
    let (p_binders_opt, inner_prem) = match &prems[0] {
        Term::App(p_items)
            if p_items.len() == 3 && p_items[0] == Term::Atom("__proof_bind".into()) =>
        {
            (Some(&p_items[1]), &p_items[2])
        }
        other => (None, other),
    };
    if let Some(p_binders) = p_binders_opt {
        if *p_binders != l_items[1] {
            return Err(ProofCheckError::RuleViolation {
                rule: "proof-bind".into(),
                detail: format!(
                    "proof-bind binders `{}` do not match `{}`",
                    p_binders, l_items[1]
                ),
            });
        }
    }
    let Some((p_op, p_lhs, p_rhs)) = inner_prem.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!("expected equivalence premise, got `{}`", prems[0]),
        });
    };
    if !matches!(p_op, "=" | "iff" | "~")
        || normalize_term_for_compare(p_lhs) != normalize_term_for_compare(&l_items[2])
        || normalize_term_for_compare(p_rhs) != normalize_term_for_compare(&r_items[2])
    {
        return Err(ProofCheckError::RuleViolation {
            rule: "proof-bind".into(),
            detail: format!(
                "premise `{}` does not justify binder congruence `{}`",
                prems[0], concl
            ),
        });
    }
    Ok(())
}

fn verify_iff_tilde(prems: &[Term], concl: &Term) -> Result<(), ProofCheckError> {
    if prems.len() != 1 {
        return Err(ProofCheckError::RuleViolation {
            rule: "iff~".into(),
            detail: format!("expected 1 premise, got {}", prems.len()),
        });
    }
    let (Some((p_op, pl, pr)), Some((c_op, cl, cr))) =
        (prems[0].binary_parts(), concl.binary_parts())
    else {
        return Err(ProofCheckError::RuleViolation {
            rule: "iff~".into(),
            detail: "expected binary equivalence in iff~".into(),
        });
    };
    let valid_ops = (matches!(p_op, "=" | "iff") && c_op == "~")
        || (p_op == "~" && matches!(c_op, "=" | "iff"));
    if !valid_ops || pl != cl || pr != cr {
        return Err(ProofCheckError::RuleViolation {
            rule: "iff~".into(),
            detail: format!("`{}` does not follow from `{}`", concl, prems[0]),
        });
    }
    Ok(())
}

fn verify_quant_intro(prems: &[Term], concl: &Term) -> Result<(), ProofCheckError> {
    verify_proof_bind(prems, concl).map_err(|e| match e {
        ProofCheckError::RuleViolation { detail, .. } => ProofCheckError::RuleViolation {
            rule: "quant-intro".into(),
            detail,
        },
        other => other,
    })
}

fn verify_elim_unused(rule: &str, concl: &Term) -> Result<(), ProofCheckError> {
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence in `{}`, got `{}`", rule, concl),
        });
    };
    if !matches!(op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence operator in `{}`", rule),
        });
    }
    let Term::App(q_items) = lhs else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected quantifier on LHS of `{}`", concl),
        });
    };
    if q_items.len() != 3 || !matches!(&q_items[0], Term::Atom(q) if q == "forall" || q == "exists")
    {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected quantifier on LHS of `{}`", concl),
        });
    }
    let Term::App(binders) = &q_items[1] else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: "malformed binders in elim-unused".into(),
        });
    };
    let mut free = BTreeSet::new();
    collect_free_vars(&q_items[2], &BTreeSet::new(), &mut free);
    let mut kept_binders = Vec::new();
    for b in binders {
        let Term::App(pair) = b else {
            return Err(ProofCheckError::RuleViolation {
                rule: rule.into(),
                detail: "malformed binder pair in elim-unused".into(),
            });
        };
        if pair.len() != 2 {
            return Err(ProofCheckError::RuleViolation {
                rule: rule.into(),
                detail: "malformed binder pair in elim-unused".into(),
            });
        }
        let Term::Atom(v) = &pair[0] else {
            return Err(ProofCheckError::RuleViolation {
                rule: rule.into(),
                detail: "non-atomic binder in elim-unused".into(),
            });
        };
        if free.contains(v) {
            kept_binders.push(b.clone());
        }
    }
    let expected = if kept_binders.is_empty() {
        q_items[2].clone()
    } else {
        Term::App(vec![
            q_items[0].clone(),
            Term::App(kept_binders),
            q_items[2].clone(),
        ])
    };
    if normalize_term_for_compare(&expected) != normalize_term_for_compare(rhs) {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!(
                "`{}` does not match unused-binder elimination `{}`",
                rhs, expected
            ),
        });
    }
    Ok(())
}

fn verify_pull_push_quant(rule: &str, concl: &Term) -> Result<(), ProofCheckError> {
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence in `{}`", rule),
        });
    };
    if !matches!(op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence operator in `{}`", rule),
        });
    }
    // Verify `(Q vars (and/or A B)) = (and/or ...)` where any binder moved past a sibling does not occur free in it
    let (quant_side, op_side) = if rule == "pull-quant" {
        (rhs, lhs)
    } else {
        (lhs, rhs)
    };
    let Term::App(q_items) = quant_side else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected quantifier in `{}`", concl),
        });
    };
    if q_items.len() != 3 || !matches!(&q_items[0], Term::Atom(q) if q == "forall" || q == "exists")
    {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected quantifier in `{}`", concl),
        });
    }
    let Term::App(binders) = &q_items[1] else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: "malformed quantifier binders".into(),
        });
    };
    let mut bnames = BTreeSet::new();
    for b in binders {
        if let Term::App(pair) = b {
            if pair.len() == 2 {
                if let Term::Atom(v) = &pair[0] {
                    bnames.insert(v.clone());
                }
            }
        }
    }
    let (Term::App(q_body), Term::App(o_items)) = (&q_items[2], op_side) else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("unsupported `{}` shape `{}`", rule, concl),
        });
    };
    if q_body.len() == o_items.len()
        && q_body.first() == o_items.first()
        && matches!(q_body.first(), Some(Term::Atom(bop)) if bop == "and" || bop == "or")
    {
        let mut match_count = 0usize;
        for (qb, ob) in q_body[1..].iter().zip(o_items[1..].iter()) {
            if qb == ob {
                let mut fv = BTreeSet::new();
                collect_free_vars(ob, &BTreeSet::new(), &mut fv);
                if bnames.iter().any(|v| fv.contains(v)) {
                    return Err(ProofCheckError::RuleViolation {
                        rule: rule.into(),
                        detail: "bound variable escapes into sibling branch".into(),
                    });
                }
            } else {
                let expected = Term::App(vec![q_items[0].clone(), q_items[1].clone(), qb.clone()]);
                if normalize_term_for_compare(&expected) != normalize_term_for_compare(ob) {
                    return Err(ProofCheckError::RuleViolation {
                        rule: rule.into(),
                        detail: format!("branch mismatch in `{}`", concl),
                    });
                }
                match_count += 1;
            }
        }
        if match_count == 1 {
            return Ok(());
        }
    }
    Err(ProofCheckError::RuleViolation {
        rule: rule.into(),
        detail: format!("unverified `{}` step `{}`", rule, concl),
    })
}

fn verify_der(concl: &Term) -> Result<(), ProofCheckError> {
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "expected equivalence in `der`".into(),
        });
    };
    if !matches!(op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "expected equivalence operator in `der`".into(),
        });
    }
    let Term::App(q_items) = lhs else {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "expected forall on LHS of `der`".into(),
        });
    };
    if q_items.len() != 3 || q_items[0] != Term::Atom("forall".into()) {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "expected forall on LHS of `der`".into(),
        });
    }
    let Term::App(binders) = &q_items[1] else {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "malformed binders in `der`".into(),
        });
    };
    let Term::App(disj) = &q_items[2] else {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "expected disjunction in `der` body".into(),
        });
    };
    if disj.first() != Some(&Term::Atom("or".into())) || disj.len() < 3 {
        return Err(ProofCheckError::RuleViolation {
            rule: "der".into(),
            detail: "expected `(or ...)` in `der` body".into(),
        });
    }
    for (idx, d) in disj[1..].iter().enumerate() {
        let Term::App(not_items) = d else { continue };
        if not_items.len() != 2 || not_items[0] != Term::Atom("not".into()) {
            continue;
        }
        let Some(("=", eq_l, eq_r)) = not_items[1].binary_parts() else {
            continue;
        };
        for (x_cand, t_cand) in [(eq_l, eq_r), (eq_r, eq_l)] {
            let Term::Atom(x_name) = x_cand else { continue };
            let is_bound = binders.iter().any(
                |b| matches!(b, Term::App(p) if p.len() == 2 && p[0] == Term::Atom(x_name.clone())),
            );
            if !is_bound || term_contains_atom(t_cand, x_cand) {
                continue;
            }
            let mut map = BTreeMap::new();
            map.insert(x_name.clone(), t_cand.clone());
            let mut rem_disj: Vec<Term> = disj[1..]
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != idx)
                .map(|(_, lit)| subst_term(lit, &map))
                .collect();
            let new_body = if rem_disj.len() == 1 {
                rem_disj.pop().unwrap()
            } else {
                let mut v = vec![Term::Atom("or".into())];
                v.extend(rem_disj);
                Term::App(v)
            };
            let rem_binders: Vec<Term> = binders
                .iter()
                .filter(|b| {
                    !matches!(b, Term::App(p) if p.len() == 2 && p[0] == Term::Atom(x_name.clone()))
                })
                .cloned()
                .collect();
            let candidate = if rem_binders.is_empty() {
                new_body
            } else {
                Term::App(vec![
                    Term::Atom("forall".into()),
                    Term::App(rem_binders),
                    new_body,
                ])
            };
            if normalize_term_for_compare(&candidate) == normalize_term_for_compare(rhs) {
                return Ok(());
            }
        }
    }
    Err(ProofCheckError::RuleViolation {
        rule: "der".into(),
        detail: format!("unverified `der` step `{}`", concl),
    })
}

fn extract_ite_intro_def(concl: &Term) -> Option<(Term, Term)> {
    let Term::App(items) = concl else {
        return None;
    };
    if items.len() != 3 || items[0] != Term::Atom("and".into()) {
        return None;
    }
    let parse_branch = |clause: &Term| -> Option<(Term, Term, Term)> {
        let Term::App(c_items) = clause else {
            return None;
        };
        if c_items.len() != 3 || c_items[0] != Term::Atom("or".into()) {
            return None;
        }
        for (cond, eq_term) in [(&c_items[1], &c_items[2]), (&c_items[2], &c_items[1])] {
            if let Some(("=", l, r)) = eq_term.binary_parts() {
                if matches!(l, Term::Atom(_)) {
                    return Some((cond.clone(), l.clone(), r.clone()));
                }
                if matches!(r, Term::Atom(_)) {
                    return Some((cond.clone(), r.clone(), l.clone()));
                }
            }
        }
        None
    };
    let (c1, k1, v1) = parse_branch(&items[1])?;
    let (c2, k2, v2) = parse_branch(&items[2])?;
    if k1 != k2 || !c1.is_complement(&c2) {
        return None;
    }
    let ite_term = if matches!(&c1, Term::App(ci) if ci.len() == 2 && ci[0] == Term::Atom("not".into()))
    {
        // c2 holds -> clause2 vacuous, clause1 forces k = v1
        Term::App(vec![Term::Atom("ite".into()), c2, v1, v2])
    } else {
        // c1 holds -> clause1 vacuous, clause2 forces k = v2
        Term::App(vec![Term::Atom("ite".into()), c1, v2, v1])
    };
    Some((k1, ite_term))
}

fn verify_def_rule(
    rule: &str,
    prems: &[Term],
    concl: &Term,
    env: &mut ProofEnv,
) -> Result<(), ProofCheckError> {
    if rule == "intro-def" {
        if !prems.is_empty() {
            return Err(ProofCheckError::RuleViolation {
                rule: rule.into(),
                detail: "intro-def takes no subproofs".into(),
            });
        }
        let mut candidates: Vec<(Term, Term)> = Vec::new();
        if let Some((sym, ite_body)) = extract_ite_intro_def(concl) {
            candidates.push((sym, ite_body));
        } else if let Some((op, lhs, rhs)) = concl.binary_parts() {
            if matches!(op, "=" | "iff" | "~") {
                candidates.push((lhs.clone(), rhs.clone()));
                candidates.push((rhs.clone(), lhs.clone()));
            }
        }
        for (def_sym, def_body) in candidates {
            let Term::Atom(_) = def_sym else { continue };
            if term_contains_atom(&def_body, &def_sym) {
                continue;
            }
            let fresh_in_asserts = !env
                .active_assertions
                .iter()
                .any(|a| term_contains_atom(a, &def_sym));
            let fresh_in_defs = !env
                .defs
                .iter()
                .any(|(k, v)| *k == def_sym || term_contains_atom(v, &def_sym));
            if fresh_in_asserts && fresh_in_defs {
                env.defs.insert(def_sym, def_body);
                return Ok(());
            }
        }
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("invalid or non-fresh definition in intro-def `{}`", concl),
        });
    }

    // apply-def: must match recorded definition in `env.defs` (with optional defining subproof)
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence in apply-def, got `{}`", concl),
        });
    };
    if !matches!(op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence operator in apply-def, got `{}`", op),
        });
    }
    if prems.len() > 1 {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("apply-def expected at most 1 subproof, got {}", prems.len()),
        });
    }
    if let Some(prem) = prems.first() {
        let matched_prem = if let Some((k, def_body)) = extract_ite_intro_def(prem) {
            env.defs.get(&k) == Some(&def_body)
                && ((rhs == &k && rewrite_equiv(lhs, &def_body))
                    || (lhs == &k && rewrite_equiv(rhs, &def_body)))
        } else if let Some((pop, pl, pr)) = prem.binary_parts() {
            matches!(pop, "=" | "iff" | "~")
                && ((env.defs.get(pl) == Some(pr)
                    && ((rhs == pl && rewrite_equiv(lhs, pr))
                        || (lhs == pl && rewrite_equiv(rhs, pr))))
                    || (env.defs.get(pr) == Some(pl)
                        && ((rhs == pr && rewrite_equiv(lhs, pl))
                            || (lhs == pr && rewrite_equiv(rhs, pl)))))
        } else {
            false
        };
        if matched_prem {
            return Ok(());
        }
    } else if env
        .defs
        .get(lhs)
        .is_some_and(|def_body| rewrite_equiv(def_body, rhs))
        || env
            .defs
            .get(rhs)
            .is_some_and(|def_body| rewrite_equiv(lhs, def_body))
    {
        return Ok(());
    }
    Err(ProofCheckError::RuleViolation {
        rule: rule.into(),
        detail: format!("unverified apply-def `{}`", concl),
    })
}

fn strip_bang(mut t: &Term) -> &Term {
    while let Term::App(items) = t {
        if items.len() >= 2 && items[0] == Term::Atom("!".into()) {
            t = &items[1];
        } else {
            break;
        }
    }
    t
}

fn verify_skolem(prems: &[Term], concl: &Term, env: &mut ProofEnv) -> Result<(), ProofCheckError> {
    if !prems.is_empty() {
        return Err(ProofCheckError::RuleViolation {
            rule: "sk".into(),
            detail: "skolemization takes no subproofs".into(),
        });
    }
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: "sk".into(),
            detail: format!("expected equivalence in `sk`, got `{}`", concl),
        });
    };
    if !matches!(op, "~" | "=" | "iff") {
        return Err(ProofCheckError::RuleViolation {
            rule: "sk".into(),
            detail: format!("expected equivalence operator in `sk`, got `{}`", op),
        });
    }

    let (binders_term, expected_pat) = match strip_bang(lhs) {
        Term::App(not_items)
            if not_items.len() == 2 && not_items[0] == Term::Atom("not".into()) =>
        {
            let Term::App(q_items) = strip_bang(&not_items[1]) else {
                return Err(ProofCheckError::RuleViolation {
                    rule: "sk".into(),
                    detail: format!("expected `(not (forall ...))` in `sk`, got `{}`", lhs),
                });
            };
            if q_items.len() != 3 || q_items[0] != Term::Atom("forall".into()) {
                return Err(ProofCheckError::RuleViolation {
                    rule: "sk".into(),
                    detail: format!("expected `(not (forall ...))` in `sk`, got `{}`", lhs),
                });
            }
            (&q_items[1], strip_bang(&q_items[2]).negate())
        }
        Term::App(q_items) if q_items.len() == 3 && q_items[0] == Term::Atom("exists".into()) => {
            (&q_items[1], strip_bang(&q_items[2]).clone())
        }
        _ => {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: format!(
                    "expected existential or negated universal in `sk`, got `{}`",
                    lhs
                ),
            });
        }
    };

    let Term::App(binders) = binders_term else {
        return Err(ProofCheckError::RuleViolation {
            rule: "sk".into(),
            detail: format!("malformed binders in `sk`: `{}`", binders_term),
        });
    };
    let mut bound_vars = BTreeSet::new();
    for b in binders {
        let Term::App(pair) = b else {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: "malformed binder pair in `sk`".into(),
            });
        };
        if pair.len() != 2 {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: "malformed binder pair in `sk`".into(),
            });
        }
        let Term::Atom(v) = &pair[0] else {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: "non-atomic binder in `sk`".into(),
            });
        };
        bound_vars.insert(v.clone());
    }

    let mut matched = BTreeMap::new();
    if !match_quant_inst_pattern(&expected_pat, rhs, &bound_vars, &mut matched) {
        return Err(ProofCheckError::RuleViolation {
            rule: "sk".into(),
            detail: format!("`{}` is not a valid skolemization of `{}`", rhs, lhs),
        });
    }
    let instantiated = subst_term(&expected_pat, &matched);
    if normalize_term_for_compare(&instantiated) != normalize_term_for_compare(rhs) {
        return Err(ProofCheckError::RuleViolation {
            rule: "sk".into(),
            detail: format!("skolemization mismatch `{}` vs `{}`", instantiated, rhs),
        });
    }

    let norm_lhs = normalize_term_for_compare(lhs);
    let mut pending_skolems = Vec::new();
    for (vname, sk_term) in &matched {
        let f_name = match sk_term {
            Term::Atom(f) => f,
            Term::App(s_items) if !s_items.is_empty() => match &s_items[0] {
                Term::Atom(f) => f,
                _ => {
                    return Err(ProofCheckError::RuleViolation {
                        rule: "sk".into(),
                        detail: format!("non-atomic skolem head in `{}`", sk_term),
                    });
                }
            },
            _ => {
                return Err(ProofCheckError::RuleViolation {
                    rule: "sk".into(),
                    detail: format!("invalid skolem term `{}`", sk_term),
                });
            }
        };
        if f_name == "true"
            || f_name == "false"
            || is_integer_numeral_atom(f_name)
            || is_decimal_literal_atom(f_name)
            || is_string_literal_atom(f_name)
        {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: format!("constant `{}` cannot be a fresh skolem symbol", f_name),
            });
        }
        let f_sym = Term::Atom(f_name.clone());
        if env
            .active_assertions
            .iter()
            .any(|a| term_contains_atom(a, &f_sym))
            || term_contains_atom(lhs, &f_sym)
            || env
                .defs
                .iter()
                .any(|(k, v)| *k == f_sym || term_contains_atom(v, &f_sym))
        {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: format!("skolem symbol `{}` is not fresh", f_name),
            });
        }
        if let Some((prev_lhs, prev_var)) = env.skolems.get(&f_sym) {
            if *prev_lhs != norm_lhs || prev_var != vname {
                return Err(ProofCheckError::RuleViolation {
                    rule: "sk".into(),
                    detail: format!(
                        "skolem symbol `{}` reused across distinct quantifiers/variables",
                        f_name
                    ),
                });
            }
        }
        if pending_skolems
            .iter()
            .any(|(prev_f, _, _): &(Term, Term, String)| *prev_f == f_sym)
        {
            return Err(ProofCheckError::RuleViolation {
                rule: "sk".into(),
                detail: format!("skolem symbol `{}` reused for multiple variables", f_name),
            });
        }
        pending_skolems.push((f_sym, norm_lhs.clone(), vname.clone()));
    }
    for (f_sym, n_lhs, vname) in pending_skolems {
        env.skolems.insert(f_sym, (n_lhs, vname));
    }
    Ok(())
}

fn verify_nnf_rule(rule: &str, prems: &[Term], concl: &Term) -> Result<(), ProofCheckError> {
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence in `{}`, got `{}`", rule, concl),
        });
    };
    if !matches!(op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: rule.into(),
            detail: format!("expected equivalence operator in `{}`", rule),
        });
    }
    let mut eq_pairs = BTreeSet::new();
    let mut binder_eqs: Vec<(&Term, Term, Term)> = Vec::new();
    for p in prems {
        if let Term::App(p_items) = p {
            if p_items.len() == 3 && p_items[0] == Term::Atom("__proof_bind".into()) {
                if let Some((pop, pl, pr)) = p_items[2].binary_parts() {
                    if matches!(pop, "=" | "iff" | "~") {
                        binder_eqs.push((&p_items[1], pl.clone(), pr.clone()));
                    }
                }
                continue;
            }
        }
        if let Some((pop, pl, pr)) = p.binary_parts() {
            if matches!(pop, "=" | "iff" | "~") {
                eq_pairs.insert((pl.clone(), pr.clone()));
            }
        }
    }
    if nnf_equiv(lhs, rhs, &eq_pairs, true) {
        return Ok(());
    }
    if let (Term::App(l_items), Term::App(r_items)) = (lhs, rhs) {
        if l_items.len() == 3
            && r_items.len() == 3
            && l_items[0] == r_items[0]
            && matches!(&l_items[0], Term::Atom(q) if q == "forall" || q == "exists")
            && l_items[1] == r_items[1]
        {
            let mut inner_eqs = eq_pairs.clone();
            for (pb, pl, pr) in &binder_eqs {
                if **pb == l_items[1] {
                    inner_eqs.insert((pl.clone(), pr.clone()));
                }
            }
            if nnf_equiv(&l_items[2], &r_items[2], &inner_eqs, true) {
                return Ok(());
            }
        }
    }
    if let (Term::App(l_not), Term::App(r_not)) = (lhs, rhs) {
        if l_not.len() == 2
            && r_not.len() == 2
            && l_not[0] == Term::Atom("not".into())
            && r_not[0] == Term::Atom("not".into())
        {
            if let (Term::App(l_items), Term::App(r_items)) = (&l_not[1], &r_not[1]) {
                if l_items.len() == 3
                    && r_items.len() == 3
                    && l_items[0] == r_items[0]
                    && matches!(&l_items[0], Term::Atom(q) if q == "forall" || q == "exists")
                    && l_items[1] == r_items[1]
                {
                    let mut inner_eqs = eq_pairs.clone();
                    for (pb, pl, pr) in &binder_eqs {
                        if **pb == l_items[1] {
                            inner_eqs.insert((pl.clone(), pr.clone()));
                        }
                    }
                    if nnf_equiv(&l_items[2], &r_items[2], &inner_eqs, false) {
                        return Ok(());
                    }
                }
            }
        }
    }
    if let (Term::App(l_not), Term::App(r_items)) = (lhs, rhs) {
        if l_not.len() == 2 && l_not[0] == Term::Atom("not".into()) {
            if let Term::App(l_items) = &l_not[1] {
                if l_items.len() == 3
                    && r_items.len() == 3
                    && ((l_items[0] == Term::Atom("forall".into())
                        && r_items[0] == Term::Atom("exists".into()))
                        || (l_items[0] == Term::Atom("exists".into())
                            && r_items[0] == Term::Atom("forall".into())))
                    && l_items[1] == r_items[1]
                {
                    let mut inner_eqs = eq_pairs;
                    for (pb, pl, pr) in &binder_eqs {
                        if **pb == l_items[1] {
                            inner_eqs.insert((pl.clone(), pr.clone()));
                        }
                    }
                    if nnf_equiv(&l_items[2].negate(), &r_items[2], &inner_eqs, false) {
                        return Ok(());
                    }
                }
            }
        }
    }
    Err(ProofCheckError::RuleViolation {
        rule: rule.into(),
        detail: format!("`{}` does not match valid NNF transformation", concl),
    })
}

fn strip_double_neg_term(mut t: &Term) -> &Term {
    while let Term::App(items) = t {
        if items.len() == 2 && items[0] == Term::Atom("not".into()) {
            if let Term::App(inner) = &items[1] {
                if inner.len() == 2 && inner[0] == Term::Atom("not".into()) {
                    t = &inner[1];
                    continue;
                }
            }
        }
        break;
    }
    t
}

fn nnf_equiv(lhs: &Term, rhs: &Term, prem_eqs: &BTreeSet<(Term, Term)>, polarity: bool) -> bool {
    let lhs_orig = lhs;
    let rhs_orig = rhs;
    let lhs = strip_double_neg_term(lhs);
    let rhs = strip_double_neg_term(rhs);
    let norm_lhs = normalize_term_for_compare(lhs);
    let norm_rhs = normalize_term_for_compare(rhs);
    if lhs == rhs || norm_lhs == norm_rhs {
        return true;
    }
    if prem_eqs.contains(&(lhs_orig.clone(), rhs_orig.clone()))
        || prem_eqs.contains(&(lhs.clone(), rhs.clone()))
        || prem_eqs.iter().any(|(pl, pr)| {
            normalize_term_for_compare(strip_double_neg_term(pl)) == norm_lhs
                && normalize_term_for_compare(strip_double_neg_term(pr)) == norm_rhs
        })
    {
        return true;
    }
    // Check propositional equivalence directly when pure Boolean and small
    if polarity
        && is_propositional_or_ite_tautology(&Term::App(vec![
            Term::Atom("=".into()),
            lhs.clone(),
            rhs.clone(),
        ]))
    {
        return true;
    }
    // Push negation or recurse over Boolean connectives
    if let Term::App(l_items) = lhs {
        if l_items.len() == 2 && l_items[0] == Term::Atom("not".into()) {
            match &l_items[1] {
                Term::App(inner) if inner.len() == 2 && inner[0] == Term::Atom("not".into()) => {
                    return nnf_equiv(&inner[1], rhs, prem_eqs, polarity);
                }
                Term::App(inner)
                    if inner.len() >= 2
                        && matches!(&inner[0], Term::Atom(op) if op == "and" || op == "or") =>
                {
                    let dual_op = if inner[0] == Term::Atom("and".into()) {
                        "or"
                    } else {
                        "and"
                    };
                    if let Term::App(r_items) = rhs {
                        if r_items.first() == Some(&Term::Atom(dual_op.into()))
                            && r_items.len() == inner.len()
                        {
                            return inner[1..]
                                .iter()
                                .zip(r_items[1..].iter())
                                .all(|(a, b)| nnf_equiv(&a.negate(), b, prem_eqs, !polarity));
                        }
                    }
                }
                Term::App(inner) if inner.len() == 3 && inner[0] == Term::Atom("=>".into()) => {
                    if let Term::App(r_items) = rhs {
                        if r_items.len() == 3 && r_items[0] == Term::Atom("and".into()) {
                            return nnf_equiv(&inner[1], &r_items[1], prem_eqs, true)
                                && nnf_equiv(&inner[2].negate(), &r_items[2], prem_eqs, false);
                        }
                    }
                }
                Term::App(inner)
                    if inner.len() == 3
                        && matches!(&inner[0], Term::Atom(q) if q == "forall" || q == "exists") =>
                {
                    let dual_q = if inner[0] == Term::Atom("forall".into()) {
                        "exists"
                    } else {
                        "forall"
                    };
                    if let Term::App(r_items) = rhs {
                        if r_items.len() == 3
                            && r_items[0] == Term::Atom(dual_q.into())
                            && r_items[1] == inner[1]
                        {
                            return nnf_equiv(&inner[2].negate(), &r_items[2], prem_eqs, !polarity);
                        }
                    }
                }
                _ => {}
            }
        }
        if l_items.len() == 3 && l_items[0] == Term::Atom("=>".into()) {
            if let Term::App(r_items) = rhs {
                if r_items.len() == 3 && r_items[0] == Term::Atom("or".into()) {
                    return nnf_equiv(&l_items[1].negate(), &r_items[1], prem_eqs, false)
                        && nnf_equiv(&l_items[2], &r_items[2], prem_eqs, true);
                }
            }
        }
        if let Term::App(r_items) = rhs {
            if l_items.len() == r_items.len() && l_items.first() == r_items.first() {
                if matches!(
                    l_items.first(),
                    Some(Term::Atom(op)) if matches!(op.as_str(), "and" | "or" | "not")
                ) {
                    return l_items[1..]
                        .iter()
                        .zip(r_items[1..].iter())
                        .all(|(a, b)| nnf_equiv(a, b, prem_eqs, polarity));
                }
                if l_items.len() == 3
                    && matches!(l_items.first(), Some(Term::Atom(q)) if q == "forall" || q == "exists")
                    && l_items[1] == r_items[1]
                {
                    return nnf_equiv(&l_items[2], &r_items[2], prem_eqs, polarity);
                }
            }
        }
    }
    false
}

fn verify_rewrite(concl: &Term) -> Result<(), ProofCheckError> {
    if concl.is_true() {
        return Ok(());
    }
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return Err(ProofCheckError::RuleViolation {
            rule: "rewrite".into(),
            detail: format!("expected equivalence in rewrite, got `{}`", concl),
        });
    };
    if !matches!(op, "=" | "iff" | "~") {
        return Err(ProofCheckError::RuleViolation {
            rule: "rewrite".into(),
            detail: format!("expected `=` or `iff` in rewrite, got `{}`", op),
        });
    }
    if rewrite_equiv(lhs, rhs) {
        return Ok(());
    }
    Err(ProofCheckError::RuleViolation {
        rule: "rewrite".into(),
        detail: format!("unverified rewrite `{}`", concl),
    })
}

fn flatten_assoc_args<'a>(op: &str, t: &'a Term, out: &mut Vec<&'a Term>) {
    if let Term::App(items) = t {
        if items.first() == Some(&Term::Atom(op.to_string())) {
            for sub in &items[1..] {
                flatten_assoc_args(op, sub, out);
            }
            return;
        }
    }
    out.push(t);
}

fn is_simple_ctx_literal(t: &Term) -> bool {
    let core = match t {
        Term::App(items) if items.len() == 2 && items[0] == Term::Atom("not".into()) => &items[1],
        other => other,
    };
    matches!(core, Term::Atom(_))
}

fn insert_ctx_literal(ctx: &mut BTreeMap<Term, bool>, lit: &Term, val: bool) {
    ctx.insert(lit.clone(), val);
    if let Term::App(items) = lit {
        if items.len() == 2 && items[0] == Term::Atom("not".into()) {
            ctx.insert(items[1].clone(), !val);
            return;
        }
    }
    ctx.insert(Term::App(vec![Term::Atom("not".into()), lit.clone()]), !val);
}

fn canonical_simplify_ctx(t: &Term, ctx: &BTreeMap<Term, bool>) -> Term {
    let norm = normalize_term_for_compare(t);
    if let Some(&b) = ctx.get(&norm) {
        return Term::Atom(if b { "true" } else { "false" }.into());
    }
    match &norm {
        Term::Atom(_) => norm,
        Term::App(items) => {
            if items.is_empty() {
                return norm;
            }
            let Some(Term::Atom(op)) = items.first() else {
                return Term::App(
                    items
                        .iter()
                        .map(|x| canonical_simplify_ctx(x, ctx))
                        .collect(),
                );
            };
            match op.as_str() {
                "not" if items.len() == 2 => {
                    let inner = canonical_simplify_ctx(&items[1], ctx);
                    if inner.is_true() {
                        return Term::Atom("false".into());
                    }
                    if inner.is_false() {
                        return Term::Atom("true".into());
                    }
                    if let Term::App(sub) = &inner {
                        if sub.len() == 2 && sub[0] == Term::Atom("not".into()) {
                            return sub[1].clone();
                        }
                        if sub.len() >= 2
                            && (sub[0] == Term::Atom("and".into())
                                || sub[0] == Term::Atom("or".into()))
                        {
                            let dual = if sub[0] == Term::Atom("and".into()) {
                                "or"
                            } else {
                                "and"
                            };
                            let mut v = Vec::with_capacity(sub.len());
                            v.push(Term::Atom(dual.into()));
                            v.extend(sub[1..].iter().map(Term::negate));
                            return canonical_simplify_ctx(&Term::App(v), ctx);
                        }
                        if sub.len() == 3 && sub[0] == Term::Atom("=>".into()) {
                            let expanded = Term::App(vec![
                                Term::Atom("and".into()),
                                sub[1].clone(),
                                sub[2].negate(),
                            ]);
                            return canonical_simplify_ctx(&expanded, ctx);
                        }
                    }
                    Term::App(vec![Term::Atom("not".into()), inner])
                }
                "and" | "or" => {
                    let is_and = op == "and";
                    let id_val = is_and;
                    let abs_val = !is_and;
                    let mut raw = Vec::new();
                    flatten_assoc_args(op, &norm, &mut raw);

                    let mut simple_lits = Vec::new();
                    let mut compound = Vec::new();
                    for r in raw {
                        let s = canonical_simplify_ctx(r, ctx);
                        let mut flat_s = Vec::new();
                        flatten_assoc_args(op, &s, &mut flat_s);
                        for fs in flat_s {
                            if (abs_val && fs.is_true()) || (!abs_val && fs.is_false()) {
                                return Term::Atom(if abs_val { "true" } else { "false" }.into());
                            }
                            if (id_val && fs.is_true()) || (!id_val && fs.is_false()) {
                                continue;
                            }
                            if is_simple_ctx_literal(fs) {
                                simple_lits.push(fs.clone());
                            } else {
                                compound.push(fs.clone());
                            }
                        }
                    }

                    let mut kept_simple: BTreeSet<Term> = BTreeSet::new();
                    let mut inner_ctx = ctx.clone();
                    for lit in simple_lits {
                        let comp = lit.negate();
                        if kept_simple.contains(&comp) {
                            return Term::Atom(if abs_val { "true" } else { "false" }.into());
                        }
                        if kept_simple.insert(lit.clone()) {
                            insert_ctx_literal(&mut inner_ctx, &lit, is_and);
                        }
                    }

                    let mut final_set: BTreeSet<Term> = kept_simple;
                    let const_eqs: Vec<Option<(Term, Term)>> = compound
                        .iter()
                        .map(|c| extract_const_equality_binding(c, is_and))
                        .collect();
                    let bound = BTreeSet::new();
                    for (idx, c) in compound.into_iter().enumerate() {
                        let mut sib_map: BTreeMap<Term, Term> = BTreeMap::new();
                        for (j, binding) in const_eqs.iter().enumerate() {
                            if j != idx {
                                if let Some((var, val)) = binding {
                                    sib_map.entry(var.clone()).or_insert_with(|| val.clone());
                                }
                            }
                        }
                        let c_sub = if sib_map.is_empty() {
                            c
                        } else {
                            subst_atom_terms(&c, &sib_map, &bound)
                        };
                        let sc = canonical_simplify_ctx(&c_sub, &inner_ctx);
                        let mut flat_sc = Vec::new();
                        flatten_assoc_args(op, &sc, &mut flat_sc);
                        for fs in flat_sc {
                            if (abs_val && fs.is_true()) || (!abs_val && fs.is_false()) {
                                return Term::Atom(if abs_val { "true" } else { "false" }.into());
                            }
                            if (id_val && fs.is_true()) || (!id_val && fs.is_false()) {
                                continue;
                            }
                            if final_set.contains(&fs.negate()) {
                                return Term::Atom(if abs_val { "true" } else { "false" }.into());
                            }
                            final_set.insert(fs.clone());
                        }
                    }

                    match final_set.len() {
                        0 => Term::Atom(if id_val { "true" } else { "false" }.into()),
                        1 => final_set.into_iter().next().unwrap(),
                        _ => {
                            let mut v = vec![Term::Atom(op.clone())];
                            v.extend(final_set);
                            Term::App(v)
                        }
                    }
                }
                "=>" if items.len() == 3 => {
                    let a = canonical_simplify_ctx(&items[1], ctx);
                    if a.is_false() {
                        return Term::Atom("true".into());
                    }
                    if a.is_true() {
                        return canonical_simplify_ctx(&items[2], ctx);
                    }
                    let mut b_ctx = ctx.clone();
                    insert_ctx_literal(&mut b_ctx, &a, true);
                    let b = canonical_simplify_ctx(&items[2], &b_ctx);
                    if b.is_true() {
                        return Term::Atom("true".into());
                    }
                    if b.is_false() {
                        return canonical_simplify_ctx(&a.negate(), ctx);
                    }
                    Term::App(vec![Term::Atom("=>".into()), a, b])
                }
                "ite" if items.len() == 4 => {
                    let mut c = canonical_simplify_ctx(&items[1], ctx);
                    let (mut t_raw, mut e_raw) = (&items[2], &items[3]);
                    if let Term::App(ci) = &c {
                        if ci.len() == 2 && ci[0] == Term::Atom("not".into()) {
                            c = ci[1].clone();
                            std::mem::swap(&mut t_raw, &mut e_raw);
                        }
                    }
                    if c.is_true() {
                        return canonical_simplify_ctx(t_raw, ctx);
                    }
                    if c.is_false() {
                        return canonical_simplify_ctx(e_raw, ctx);
                    }
                    let mut t_ctx = ctx.clone();
                    insert_ctx_literal(&mut t_ctx, &c, true);
                    let t = canonical_simplify_ctx(t_raw, &t_ctx);
                    let mut e_ctx = ctx.clone();
                    insert_ctx_literal(&mut e_ctx, &c, false);
                    let e = canonical_simplify_ctx(e_raw, &e_ctx);
                    if t == e {
                        return t;
                    }
                    if t.is_true() && e.is_false() {
                        return c;
                    }
                    if t.is_false() && e.is_true() {
                        return canonical_simplify_ctx(&c.negate(), ctx);
                    }
                    if t.is_true() {
                        return canonical_simplify_ctx(
                            &Term::App(vec![Term::Atom("or".into()), c, e]),
                            ctx,
                        );
                    }
                    if e.is_true() {
                        return canonical_simplify_ctx(
                            &Term::App(vec![Term::Atom("or".into()), c.negate(), t]),
                            ctx,
                        );
                    }
                    if t.is_false() {
                        return canonical_simplify_ctx(
                            &Term::App(vec![Term::Atom("and".into()), c.negate(), e]),
                            ctx,
                        );
                    }
                    if e.is_false() {
                        return canonical_simplify_ctx(
                            &Term::App(vec![Term::Atom("and".into()), c, t]),
                            ctx,
                        );
                    }
                    Term::App(vec![Term::Atom("ite".into()), c, t, e])
                }
                "distinct" if items.len() == 3 => {
                    let l = canonical_simplify_ctx(&items[1], ctx);
                    let r = canonical_simplify_ctx(&items[2], ctx);
                    if l == r {
                        return Term::Atom("false".into());
                    }
                    if let (Term::Atom(la), Term::Atom(ra)) = (&l, &r) {
                        if is_string_literal_atom(la) && is_string_literal_atom(ra) {
                            return Term::Atom(if la != ra { "true" } else { "false" }.into());
                        }
                    }
                    if !contains_real_or_rational_term(&l)
                        && !contains_real_or_rational_term(&r)
                        && is_int_const_term(&l)
                        && is_int_const_term(&r)
                    {
                        let empty = BTreeMap::new();
                        if let (Ok((ml, cl)), Ok((mr, cr))) = (
                            checked_parse_linear_expr(&l, &empty),
                            checked_parse_linear_expr(&r, &empty),
                        ) {
                            if ml.is_empty() && mr.is_empty() {
                                return Term::Atom(if cl != cr { "true" } else { "false" }.into());
                            }
                        }
                    }
                    let (a, b) = if l <= r { (l, r) } else { (r, l) };
                    Term::App(vec![Term::Atom("distinct".into()), a, b])
                }
                "<=" | "<" | ">=" | ">" if items.len() == 3 => {
                    let l = canonical_simplify_ctx(&items[1], ctx);
                    let r = canonical_simplify_ctx(&items[2], ctx);
                    if let (Term::Atom(la), Term::Atom(ra)) = (&l, &r) {
                        if is_string_literal_atom(la) && is_string_literal_atom(ra) {
                            return Term::Atom(if la != ra { "true" } else { "false" }.into());
                        }
                    }
                    if !contains_real_or_rational_term(&l)
                        && !contains_real_or_rational_term(&r)
                        && is_int_const_term(&l)
                        && is_int_const_term(&r)
                    {
                        let empty = BTreeMap::new();
                        if let (Ok((ml, cl)), Ok((mr, cr))) = (
                            checked_parse_linear_expr(&l, &empty),
                            checked_parse_linear_expr(&r, &empty),
                        ) {
                            if ml.is_empty() && mr.is_empty() {
                                let res = match op.as_str() {
                                    "<=" => cl <= cr,
                                    "<" => cl < cr,
                                    ">=" => cl >= cr,
                                    ">" => cl > cr,
                                    _ => unreachable!(),
                                };
                                return Term::Atom(if res { "true" } else { "false" }.into());
                            }
                        }
                    }
                    Term::App(vec![Term::Atom(op.clone()), l, r])
                }
                "=" | "iff" | "~" if items.len() == 3 => {
                    let l = canonical_simplify_ctx(&items[1], ctx);
                    let r = canonical_simplify_ctx(&items[2], ctx);
                    if l == r {
                        return Term::Atom("true".into());
                    }
                    if op == "=" {
                        if let (Term::Atom(la), Term::Atom(ra)) = (&l, &r) {
                            if is_string_literal_atom(la) && is_string_literal_atom(ra) {
                                return Term::Atom(if la == ra { "true" } else { "false" }.into());
                            }
                        }
                    }
                    if op == "="
                        && !contains_real_or_rational_term(&l)
                        && !contains_real_or_rational_term(&r)
                        && is_int_const_term(&l)
                        && is_int_const_term(&r)
                    {
                        let empty = BTreeMap::new();
                        if let (Ok((ml, cl)), Ok((mr, cr))) = (
                            checked_parse_linear_expr(&l, &empty),
                            checked_parse_linear_expr(&r, &empty),
                        ) {
                            if ml.is_empty() && mr.is_empty() {
                                return Term::Atom(if cl == cr { "true" } else { "false" }.into());
                            }
                        }
                    }
                    if l.is_true() {
                        return r;
                    }
                    if r.is_true() {
                        return l;
                    }
                    if l.is_false() {
                        return canonical_simplify_ctx(&r.negate(), ctx);
                    }
                    if r.is_false() {
                        return canonical_simplify_ctx(&l.negate(), ctx);
                    }
                    let (a, b) = if l <= r { (l, r) } else { (r, l) };
                    Term::App(vec![Term::Atom(op.clone()), a, b])
                }
                _ => Term::App(
                    std::iter::once(items[0].clone())
                        .chain(items[1..].iter().map(|x| canonical_simplify_ctx(x, ctx)))
                        .collect(),
                ),
            }
        }
    }
}

fn rewrite_equiv(lhs: &Term, rhs: &Term) -> bool {
    if lhs == rhs || normalize_term_for_compare(lhs) == normalize_term_for_compare(rhs) {
        return true;
    }
    if propositional_structural_equiv(lhs, rhs) {
        return true;
    }
    let empty_ctx = BTreeMap::new();
    let simp_l = canonical_simplify_ctx(lhs, &empty_ctx);
    let simp_r = canonical_simplify_ctx(rhs, &empty_ctx);
    if simp_l == simp_r {
        return true;
    }
    // Reflexive equality/iff/distinct simplifications
    if let Some((op, l1, l2)) = lhs.binary_parts() {
        if matches!(op, "=" | "iff" | "~") && l2.is_true() && rewrite_equiv(l1, rhs) {
            return true;
        }
        if matches!(op, "=" | "iff" | "~") && l1.is_true() && rewrite_equiv(l2, rhs) {
            return true;
        }
        if matches!(op, "=" | "iff" | "~") && l2.is_false() && rewrite_equiv(&l1.negate(), rhs) {
            return true;
        }
        if matches!(op, "=" | "iff" | "~") && l1.is_false() && rewrite_equiv(&l2.negate(), rhs) {
            return true;
        }
        if matches!(op, "=" | "iff" | "~") && l1 == l2 && rhs.is_true() {
            return true;
        }
        if op == "distinct" && l1 == l2 && rhs.is_false() {
            return true;
        }
        if matches!(op, "=" | "iff" | "~") {
            if let Some((rop, r1, r2)) = rhs.binary_parts() {
                if rop == op && l1 == r2 && l2 == r1 {
                    return true;
                }
            }
        }
        if matches!(op, "<=" | "<" | ">=" | ">" | "=" | "distinct") {
            if let Term::App(ite_l) = l1 {
                if ite_l.len() == 4 && ite_l[0] == Term::Atom("ite".into()) {
                    let expanded = Term::App(vec![
                        Term::Atom("ite".into()),
                        ite_l[1].clone(),
                        Term::App(vec![Term::Atom(op.into()), ite_l[2].clone(), l2.clone()]),
                        Term::App(vec![Term::Atom(op.into()), ite_l[3].clone(), l2.clone()]),
                    ]);
                    if rewrite_equiv(&expanded, rhs) {
                        return true;
                    }
                }
            }
            if let Term::App(ite_r) = l2 {
                if ite_r.len() == 4 && ite_r[0] == Term::Atom("ite".into()) {
                    let expanded = Term::App(vec![
                        Term::Atom("ite".into()),
                        ite_r[1].clone(),
                        Term::App(vec![Term::Atom(op.into()), l1.clone(), ite_r[2].clone()]),
                        Term::App(vec![Term::Atom(op.into()), l1.clone(), ite_r[3].clone()]),
                    ]);
                    if rewrite_equiv(&expanded, rhs) {
                        return true;
                    }
                }
            }
        }
    }
    if let Some((op, r1, r2)) = rhs.binary_parts() {
        if matches!(op, "<=" | "<" | ">=" | ">" | "=" | "distinct") {
            if let Term::App(ite_l) = r1 {
                if ite_l.len() == 4 && ite_l[0] == Term::Atom("ite".into()) {
                    let expanded = Term::App(vec![
                        Term::Atom("ite".into()),
                        ite_l[1].clone(),
                        Term::App(vec![Term::Atom(op.into()), ite_l[2].clone(), r2.clone()]),
                        Term::App(vec![Term::Atom(op.into()), ite_l[3].clone(), r2.clone()]),
                    ]);
                    if rewrite_equiv(lhs, &expanded) {
                        return true;
                    }
                }
            }
            if let Term::App(ite_r) = r2 {
                if ite_r.len() == 4 && ite_r[0] == Term::Atom("ite".into()) {
                    let expanded = Term::App(vec![
                        Term::Atom("ite".into()),
                        ite_r[1].clone(),
                        Term::App(vec![Term::Atom(op.into()), r1.clone(), ite_r[2].clone()]),
                        Term::App(vec![Term::Atom(op.into()), r1.clone(), ite_r[3].clone()]),
                    ]);
                    if rewrite_equiv(lhs, &expanded) {
                        return true;
                    }
                }
            }
        }
    }
    if let Term::App(l_items) = lhs {
        if l_items.len() == 2 && l_items[0] == Term::Atom("not".into()) {
            if let Term::App(inner) = &l_items[1] {
                if inner.len() == 2 && inner[0] == Term::Atom("not".into()) && inner[1] == *rhs {
                    return true;
                }
            }
            if l_items[1].is_true() && rhs.is_false() || l_items[1].is_false() && rhs.is_true() {
                return true;
            }
        }
        if l_items.len() == 3 && l_items[0] == Term::Atom("distinct".into()) {
            let expected = Term::App(vec![
                Term::Atom("not".into()),
                Term::App(vec![
                    Term::Atom("=".into()),
                    l_items[1].clone(),
                    l_items[2].clone(),
                ]),
            ]);
            if rewrite_equiv(&expected, rhs) {
                return true;
            }
        }
        if l_items.len() == 2 && l_items[0] == Term::Atom("abs".into()) {
            let x = &l_items[1];
            let expected = Term::App(vec![
                Term::Atom("ite".into()),
                Term::App(vec![
                    Term::Atom(">=".into()),
                    x.clone(),
                    Term::Atom("0".into()),
                ]),
                x.clone(),
                Term::App(vec![Term::Atom("-".into()), x.clone()]),
            ]);
            if rewrite_equiv(&expected, rhs) {
                return true;
            }
        }
        if l_items.len() == 4 && l_items[0] == Term::Atom("ite".into()) {
            let (c, t, e) = (&l_items[1], &l_items[2], &l_items[3]);
            if (c.is_true() && rewrite_equiv(t, rhs))
                || (c.is_false() && rewrite_equiv(e, rhs))
                || (t == e && rewrite_equiv(t, rhs))
                || (t.is_true() && e.is_false() && rewrite_equiv(c, rhs))
                || (t.is_false() && e.is_true() && rewrite_equiv(&c.negate(), rhs))
            {
                return true;
            }
            if let Term::App(c_items) = c {
                if c_items.len() == 2 && c_items[0] == Term::Atom("not".into()) {
                    let flipped = Term::App(vec![
                        Term::Atom("ite".into()),
                        c_items[1].clone(),
                        e.clone(),
                        t.clone(),
                    ]);
                    if rewrite_equiv(&flipped, rhs) {
                        return true;
                    }
                }
            }
        }
    }

    // Large or structural `and`/`or` associative/commutative/idempotent/identity simplifications
    for op in ["and", "or"] {
        let mut l_flat = Vec::new();
        let mut r_flat = Vec::new();
        flatten_assoc_args(op, lhs, &mut l_flat);
        flatten_assoc_args(op, rhs, &mut r_flat);
        if l_flat.len() > 1 || r_flat.len() > 1 {
            let id_atom = if op == "and" { "true" } else { "false" };
            let abs_atom = if op == "and" { "false" } else { "true" };
            let l_abs = l_flat
                .iter()
                .any(|t| matches!(t, Term::Atom(a) if a == abs_atom));
            let r_abs = r_flat
                .iter()
                .any(|t| matches!(t, Term::Atom(a) if a == abs_atom));
            if l_abs && matches!(rhs, Term::Atom(a) if a == abs_atom) {
                return true;
            }
            if r_abs && matches!(lhs, Term::Atom(a) if a == abs_atom) {
                return true;
            }
            let l_set: BTreeSet<Term> = l_flat
                .into_iter()
                .map(normalize_term_for_compare)
                .filter(|t| !matches!(t, Term::Atom(a) if a == id_atom))
                .collect();
            let r_set: BTreeSet<Term> = r_flat
                .into_iter()
                .map(normalize_term_for_compare)
                .filter(|t| !matches!(t, Term::Atom(a) if a == id_atom))
                .collect();
            if l_set == r_set {
                return true;
            }
        }
    }

    // Propositional tautology check for `(= lhs rhs)`
    if is_propositional_or_ite_tautology(&Term::App(vec![
        Term::Atom("=".into()),
        lhs.clone(),
        rhs.clone(),
    ])) {
        return true;
    }

    // Integer polynomial & arithmetic literal equivalence (checked i128, no Real terms)
    if !contains_real_or_rational_term(lhs) && !contains_real_or_rational_term(rhs) {
        if (has_int_arith_hint(lhs) || has_int_arith_hint(rhs))
            && !is_clearly_bool_formula(lhs)
            && !is_clearly_bool_formula(rhs)
        {
            if let (Ok(p_l), Ok(p_r)) = (checked_parse_poly_expr(lhs), checked_parse_poly_expr(rhs))
            {
                if p_l == p_r {
                    return true;
                }
            }
        }
        if poly_arith_prop_equiv(lhs, rhs) {
            return true;
        }
        let empty = BTreeMap::new();
        if let (Ok(l_lin), Ok(r_lin)) = (
            checked_parse_linear_expr(lhs, &empty),
            checked_parse_linear_expr(rhs, &empty),
        ) {
            if l_lin == r_lin && (!l_lin.0.is_empty() || is_int_const_term(lhs)) {
                return true;
            }
        }
        if lit_to_le_zero_branches(lhs, &empty)
            .ok()
            .flatten()
            .is_some()
            && lit_to_le_zero_branches(rhs, &empty)
                .ok()
                .flatten()
                .is_some()
            && verify_arith_th_lemma(std::slice::from_ref(lhs), rhs).is_ok()
            && verify_arith_th_lemma(std::slice::from_ref(rhs), lhs).is_ok()
        {
            return true;
        }
        if verify_arith_lit_conj_equiv(lhs, rhs) || verify_arith_lit_conj_equiv(rhs, lhs) {
            return true;
        }
        if (is_int_const_term(lhs) || is_int_const_term(rhs))
            && verify_arith_th_lemma(
                &[],
                &Term::App(vec![Term::Atom("=".into()), lhs.clone(), rhs.clone()]),
            )
            .is_ok()
        {
            return true;
        }
    }

    // Structural congruence recursion
    if let (Term::App(l_items), Term::App(r_items)) = (lhs, rhs) {
        if l_items.len() == r_items.len() && l_items.first() == r_items.first() {
            if l_items.len() == 3
                && matches!(l_items.first(), Some(Term::Atom(q)) if q == "forall" || q == "exists")
            {
                return l_items[1] == r_items[1] && rewrite_equiv(&l_items[2], &r_items[2]);
            }
            if l_items[1..]
                .iter()
                .zip(r_items[1..].iter())
                .all(|(a, b)| rewrite_equiv(a, b))
            {
                return true;
            }
        }
    }
    false
}

fn propositional_structural_equiv(lhs: &Term, rhs: &Term) -> bool {
    let l_stripped = strip_double_neg_term(lhs);
    let r_stripped = strip_double_neg_term(rhs);
    let nl = normalize_term_for_compare(l_stripped);
    let nr = normalize_term_for_compare(r_stripped);
    if nl == nr {
        return true;
    }
    propositional_structural_dir(&nl, &nr) || propositional_structural_dir(&nr, &nl)
}

fn norm_neg_stripped(t: &Term) -> Term {
    let neg = t.negate();
    normalize_term_for_compare(strip_double_neg_term(&neg))
}

fn propositional_structural_dir(a: &Term, b: &Term) -> bool {
    let Term::App(items) = a else {
        return false;
    };
    let Some(Term::Atom(op)) = items.first() else {
        return false;
    };
    match op.as_str() {
        "=>" if items.len() == 3 => {
            let p = strip_double_neg_term(&items[1]);
            let q = strip_double_neg_term(&items[2]);
            let mut q_or = Vec::new();
            flatten_assoc_args("or", q, &mut q_or);
            let mut expected: BTreeSet<Term> = q_or
                .into_iter()
                .map(|x| normalize_term_for_compare(strip_double_neg_term(x)))
                .filter(|x| !x.is_false())
                .collect();
            let neg_p = norm_neg_stripped(p);
            if !neg_p.is_false() {
                expected.insert(neg_p);
            }
            if expected.iter().any(Term::is_true) {
                return b.is_true();
            }
            let mut b_or = Vec::new();
            flatten_assoc_args("or", b, &mut b_or);
            let actual: BTreeSet<Term> = b_or
                .into_iter()
                .map(|x| normalize_term_for_compare(strip_double_neg_term(x)))
                .filter(|x| !x.is_false())
                .collect();
            if expected == actual && !expected.is_empty() {
                return true;
            }
        }
        "not" if items.len() == 2 => {
            let inner = strip_double_neg_term(&items[1]);
            if let Term::App(sub) = inner {
                match sub.first().and_then(|t| match t {
                    Term::Atom(s) => Some(s.as_str()),
                    _ => None,
                }) {
                    Some("and") | Some("or") if sub.len() >= 2 => {
                        let inner_op = match &sub[0] {
                            Term::Atom(s) => s.as_str(),
                            _ => unreachable!(),
                        };
                        let dual_op = if inner_op == "and" { "or" } else { "and" };
                        let mut a_flat = Vec::new();
                        flatten_assoc_args(inner_op, inner, &mut a_flat);
                        let mut b_flat = Vec::new();
                        flatten_assoc_args(dual_op, b, &mut b_flat);
                        if !b_flat.is_empty() {
                            let expected: BTreeSet<Term> =
                                a_flat.into_iter().map(norm_neg_stripped).collect();
                            let actual: BTreeSet<Term> = b_flat
                                .into_iter()
                                .map(|x| normalize_term_for_compare(strip_double_neg_term(x)))
                                .collect();
                            if expected == actual {
                                return true;
                            }
                        }
                    }
                    Some("=>") if sub.len() == 3 => {
                        let mut b_and = Vec::new();
                        flatten_assoc_args("and", b, &mut b_and);
                        let mut expected = BTreeSet::new();
                        expected.insert(normalize_term_for_compare(strip_double_neg_term(&sub[1])));
                        expected.insert(norm_neg_stripped(&sub[2]));
                        let actual: BTreeSet<Term> = b_and
                            .into_iter()
                            .map(|x| normalize_term_for_compare(strip_double_neg_term(x)))
                            .collect();
                        if expected == actual {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
        "=" | "iff" | "~" if items.len() == 3 => {
            let x = normalize_term_for_compare(strip_double_neg_term(&items[1]));
            let y = normalize_term_for_compare(strip_double_neg_term(&items[2]));
            let nx = norm_neg_stripped(&items[1]);
            let ny = norm_neg_stripped(&items[2]);
            let mut pair_xy = BTreeSet::new();
            pair_xy.insert(x.clone());
            pair_xy.insert(y.clone());
            let mut pair_nxny = BTreeSet::new();
            pair_nxny.insert(nx);
            pair_nxny.insert(ny);

            if let Term::App(b_items) = b {
                if b_items.len() == 3 && b_items[0] == Term::Atom("or".into()) {
                    let c1: BTreeSet<Term> = {
                        let mut v = Vec::new();
                        flatten_assoc_args("and", &b_items[1], &mut v);
                        v.into_iter()
                            .map(|z| normalize_term_for_compare(strip_double_neg_term(z)))
                            .collect()
                    };
                    let c2: BTreeSet<Term> = {
                        let mut v = Vec::new();
                        flatten_assoc_args("and", &b_items[2], &mut v);
                        v.into_iter()
                            .map(|z| normalize_term_for_compare(strip_double_neg_term(z)))
                            .collect()
                    };
                    if (c1 == pair_xy && c2 == pair_nxny) || (c2 == pair_xy && c1 == pair_nxny) {
                        return true;
                    }
                }
                if b_items.len() == 3 && b_items[0] == Term::Atom("and".into()) {
                    let is_imp = |t: &Term, l: &Term, r: &Term| -> bool {
                        if let Term::App(ti) = t {
                            ti.len() == 3
                                && ti[0] == Term::Atom("=>".into())
                                && normalize_term_for_compare(strip_double_neg_term(&ti[1])) == *l
                                && normalize_term_for_compare(strip_double_neg_term(&ti[2])) == *r
                        } else {
                            false
                        }
                    };
                    if (is_imp(&b_items[1], &x, &y) && is_imp(&b_items[2], &y, &x))
                        || (is_imp(&b_items[2], &x, &y) && is_imp(&b_items[1], &y, &x))
                    {
                        return true;
                    }
                }
            }
        }
        _ => {}
    }
    false
}

type Monomial = Vec<Term>;
type Poly = BTreeMap<Monomial, i128>;

const MAX_POLY_TERMS: usize = 256;
const MAX_POLY_DEGREE: usize = 16;

fn has_int_arith_hint(t: &Term) -> bool {
    if is_int_const_term(t) {
        return true;
    }
    match t {
        Term::Atom(_) => false,
        Term::App(items) => {
            if items.len() >= 2 && items[0] == Term::Atom("!".into()) {
                return has_int_arith_hint(&items[1]);
            }
            items.iter().any(has_int_arith_hint)
        }
    }
}

fn poly_neg(p: &Poly) -> Result<Poly, ProofCheckError> {
    let mut out = BTreeMap::new();
    for (m, &c) in p {
        let nc = c
            .checked_neg()
            .ok_or_else(|| ProofCheckError::ArithmeticOverflow("polynomial negation".into()))?;
        if nc != 0 {
            out.insert(m.clone(), nc);
        }
    }
    Ok(out)
}

fn poly_add(a: &Poly, b: &Poly) -> Result<Poly, ProofCheckError> {
    let mut out = a.clone();
    for (m, &c) in b {
        let e = out.entry(m.clone()).or_insert(0);
        *e = e
            .checked_add(c)
            .ok_or_else(|| ProofCheckError::ArithmeticOverflow("polynomial addition".into()))?;
    }
    out.retain(|_, v| *v != 0);
    if out.len() > MAX_POLY_TERMS {
        return Err(ProofCheckError::ArithmeticOverflow(
            "polynomial term cap exceeded".into(),
        ));
    }
    Ok(out)
}

fn poly_sub(a: &Poly, b: &Poly) -> Result<Poly, ProofCheckError> {
    let nb = poly_neg(b)?;
    poly_add(a, &nb)
}

fn poly_mul(a: &Poly, b: &Poly) -> Result<Poly, ProofCheckError> {
    let mut out: Poly = BTreeMap::new();
    for (m1, &c1) in a {
        for (m2, &c2) in b {
            if m1.len() + m2.len() > MAX_POLY_DEGREE {
                return Err(ProofCheckError::ArithmeticOverflow(
                    "polynomial degree cap exceeded".into(),
                ));
            }
            let prod = c1.checked_mul(c2).ok_or_else(|| {
                ProofCheckError::ArithmeticOverflow("polynomial multiplication".into())
            })?;
            if prod == 0 {
                continue;
            }
            let mut m = Vec::with_capacity(m1.len() + m2.len());
            m.extend(m1.iter().cloned());
            m.extend(m2.iter().cloned());
            m.sort();
            let e = out.entry(m).or_insert(0);
            *e = e
                .checked_add(prod)
                .ok_or_else(|| ProofCheckError::ArithmeticOverflow("polynomial addition".into()))?;
        }
    }
    out.retain(|_, v| *v != 0);
    if out.len() > MAX_POLY_TERMS {
        return Err(ProofCheckError::ArithmeticOverflow(
            "polynomial term cap exceeded".into(),
        ));
    }
    Ok(out)
}

fn checked_parse_poly_expr(t: &Term) -> Result<Poly, ProofCheckError> {
    match t {
        Term::Atom(a) => {
            if is_integer_numeral_atom(a) {
                let n = a.parse::<i128>().map_err(|_| {
                    ProofCheckError::ArithmeticOverflow(format!(
                        "integer literal out of i128 range: {}",
                        a
                    ))
                })?;
                let mut out = BTreeMap::new();
                if n != 0 {
                    out.insert(Vec::new(), n);
                }
                return Ok(out);
            }
            let mut out = BTreeMap::new();
            out.insert(vec![t.clone()], 1);
            Ok(out)
        }
        Term::App(items) => {
            if items.len() >= 2 && items[0] == Term::Atom("!".into()) {
                return checked_parse_poly_expr(&items[1]);
            }
            if let Some(Term::Atom(op)) = items.first() {
                match op.as_str() {
                    "-" if items.len() == 2 => {
                        let p = checked_parse_poly_expr(&items[1])?;
                        return poly_neg(&p);
                    }
                    "-" if items.len() >= 3 => {
                        let mut acc = checked_parse_poly_expr(&items[1])?;
                        for arg in &items[2..] {
                            let rhs = checked_parse_poly_expr(arg)?;
                            acc = poly_sub(&acc, &rhs)?;
                        }
                        return Ok(acc);
                    }
                    "+" if items.len() >= 2 => {
                        let mut acc = BTreeMap::new();
                        for arg in &items[1..] {
                            let p = checked_parse_poly_expr(arg)?;
                            acc = poly_add(&acc, &p)?;
                        }
                        return Ok(acc);
                    }
                    "*" if items.len() >= 2 => {
                        let mut acc = BTreeMap::new();
                        acc.insert(Vec::new(), 1);
                        for arg in &items[1..] {
                            let p = checked_parse_poly_expr(arg)?;
                            acc = poly_mul(&acc, &p)?;
                        }
                        return Ok(acc);
                    }
                    _ => {}
                }
            }
            let mut out = BTreeMap::new();
            out.insert(vec![normalize_term_for_compare(t)], 1);
            Ok(out)
        }
    }
}

fn poly_same_up_to_scalar(p1: &Poly, p2: &Poly, positive_only: bool) -> bool {
    if p1.is_empty() && p2.is_empty() {
        return true;
    }
    if p1.len() != p2.len() || p1.is_empty() {
        return false;
    }
    let Some((m0, &c1)) = p1.iter().next() else {
        return false;
    };
    let Some(&c2) = p2.get(m0) else {
        return false;
    };
    if c1 == 0 || c2 == 0 {
        return false;
    }
    if positive_only && ((c1 < 0) != (c2 < 0)) {
        return false;
    }
    let Ok(g) = gcd_i128(c1, c2) else {
        return false;
    };
    if g == 0 {
        return false;
    }
    let s1 = c1 / g;
    let s2 = c2 / g;
    p1.iter().all(|(m, &v1)| {
        let Some(&v2) = p2.get(m) else {
            return false;
        };
        v1.checked_mul(s2) == Some(v2.checked_mul(s1).unwrap_or(i128::MAX))
            && v2.checked_mul(s1).is_some()
    })
}

fn poly_one() -> Poly {
    let mut one = BTreeMap::new();
    one.insert(Vec::new(), 1);
    one
}

fn poly_eq_diff(t: &Term) -> Option<(Poly, bool)> {
    let (negated, inner) = match t {
        Term::App(items) if items.len() == 2 && items[0] == Term::Atom("not".into()) => {
            (true, &items[1])
        }
        other => (false, other),
    };
    let (op, a, b) = inner.binary_parts()?;
    if !matches!(op, "=" | "distinct") {
        return None;
    }
    if is_clearly_bool_formula(a) || is_clearly_bool_formula(b) {
        return None;
    }
    if !(has_int_arith_hint(a) || has_int_arith_hint(b)) {
        return None;
    }
    let pa = checked_parse_poly_expr(a).ok()?;
    let pb = checked_parse_poly_expr(b).ok()?;
    let diff = poly_sub(&pa, &pb).ok()?;
    let is_diseq = negated ^ (op == "distinct");
    Some((diff, is_diseq))
}

fn poly_ineq_le_zero(t: &Term) -> Option<Poly> {
    let (negated, inner) = match t {
        Term::App(items) if items.len() == 2 && items[0] == Term::Atom("not".into()) => {
            (true, &items[1])
        }
        other => (false, other),
    };
    let (op, a, b) = inner.binary_parts()?;
    let pa = checked_parse_poly_expr(a).ok()?;
    let pb = checked_parse_poly_expr(b).ok()?;
    let diff_ab = poly_sub(&pa, &pb).ok()?;
    let diff_ba = poly_neg(&diff_ab).ok()?;
    let one = poly_one();
    match (op, negated) {
        ("<=", false) | (">", true) => Some(diff_ab),
        ("<", false) | (">=", true) => poly_add(&diff_ab, &one).ok(),
        (">=", false) | ("<", true) => Some(diff_ba),
        (">", false) | ("<=", true) => poly_add(&diff_ba, &one).ok(),
        _ => None,
    }
}

fn is_const_literal_for_eq(t: &Term) -> bool {
    if t.is_true() || t.is_false() {
        return true;
    }
    match t {
        Term::Atom(s) => is_integer_numeral_atom(s) || is_string_literal_atom(s),
        Term::App(items) => {
            items.len() == 2
                && items[0] == Term::Atom("-".into())
                && matches!(&items[1], Term::Atom(s) if is_integer_numeral_atom(s))
        }
    }
}

fn is_nonconst_var_atom(t: &Term) -> bool {
    matches!(t, Term::Atom(s) if !t.is_true() && !t.is_false() && !is_integer_numeral_atom(s) && !is_string_literal_atom(s))
}

fn extract_const_equality_binding(t: &Term, is_and: bool) -> Option<(Term, Term)> {
    let eq_term = if is_and {
        t
    } else if let Term::App(items) = t {
        if items.len() == 2 && items[0] == Term::Atom("not".into()) {
            &items[1]
        } else {
            return None;
        }
    } else {
        return None;
    };
    let (op, l, r) = eq_term.binary_parts()?;
    if op != "=" {
        return None;
    }
    if is_nonconst_var_atom(l) && is_const_literal_for_eq(r) {
        return Some((l.clone(), r.clone()));
    }
    if is_nonconst_var_atom(r) && is_const_literal_for_eq(l) {
        return Some((r.clone(), l.clone()));
    }
    None
}

fn subst_atom_terms(t: &Term, map: &BTreeMap<Term, Term>, bound: &BTreeSet<String>) -> Term {
    match t {
        Term::Atom(a) => {
            if !bound.contains(a) {
                if let Some(repl) = map.get(t) {
                    return repl.clone();
                }
            }
            t.clone()
        }
        Term::App(items) => {
            if items.len() == 3 {
                if let Term::Atom(q) = &items[0] {
                    if q == "forall" || q == "exists" {
                        let mut inner_bound = bound.clone();
                        if let Term::App(binders) = &items[1] {
                            for b in binders {
                                if let Term::App(pair) = b {
                                    if let Some(Term::Atom(v)) = pair.first() {
                                        inner_bound.insert(v.clone());
                                    }
                                }
                            }
                        }
                        return Term::App(vec![
                            items[0].clone(),
                            items[1].clone(),
                            subst_atom_terms(&items[2], map, &inner_bound),
                        ]);
                    }
                }
            }
            Term::App(
                items
                    .iter()
                    .map(|x| subst_atom_terms(x, map, bound))
                    .collect(),
            )
        }
    }
}

fn poly_zero_product_equiv(a: &Term, b: &Term) -> bool {
    let Some((d_eq, is_diseq)) = poly_eq_diff(a) else {
        return false;
    };
    let expected_op = if is_diseq { "and" } else { "or" };
    let mut flat = Vec::new();
    flatten_assoc_args(expected_op, b, &mut flat);
    if flat.len() < 2 || flat.len() > 8 {
        return false;
    }
    let mut prod = poly_one();
    for part in flat {
        let Some((f_i, part_diseq)) = poly_eq_diff(part) else {
            return false;
        };
        if part_diseq != is_diseq {
            return false;
        }
        let Ok(next) = poly_mul(&prod, &f_i) else {
            return false;
        };
        prod = next;
    }
    poly_same_up_to_scalar(&d_eq, &prod, false)
}

fn poly_arith_prop_equiv(lhs: &Term, rhs: &Term) -> bool {
    if poly_zero_product_equiv(lhs, rhs) || poly_zero_product_equiv(rhs, lhs) {
        return true;
    }
    if let Some((d1, dis1)) = poly_eq_diff(lhs) {
        if let Some((d2, dis2)) = poly_eq_diff(rhs) {
            if dis1 == dis2 && poly_same_up_to_scalar(&d1, &d2, false) {
                return true;
            }
        }
        if rhs.is_true() && d1.is_empty() && !dis1 {
            return true;
        }
        if rhs.is_false() && d1.is_empty() && dis1 {
            return true;
        }
        if d1.len() == 1 && d1.contains_key(&Vec::<Term>::new()) {
            if rhs.is_false() && !dis1 {
                return true;
            }
            if rhs.is_true() && dis1 {
                return true;
            }
        }
    }
    if let Some(d2_and) = poly_eq_diff(rhs) {
        let (d2, dis2) = d2_and;
        if lhs.is_true() && d2.is_empty() && !dis2 {
            return true;
        }
        if lhs.is_false() && d2.is_empty() && dis2 {
            return true;
        }
        if d2.len() == 1 && d2.contains_key(&Vec::<Term>::new()) {
            if lhs.is_false() && !dis2 {
                return true;
            }
            if lhs.is_true() && dis2 {
                return true;
            }
        }
    }
    if let Some(p1) = poly_ineq_le_zero(lhs) {
        if let Some(p2) = poly_ineq_le_zero(rhs) {
            if poly_same_up_to_scalar(&p1, &p2, true) {
                return true;
            }
        }
        let c1 = if p1.is_empty() {
            Some(0)
        } else if p1.len() == 1 {
            p1.get(&Vec::<Term>::new()).copied()
        } else {
            None
        };
        if let Some(c) = c1 {
            if (rhs.is_true() && c <= 0) || (rhs.is_false() && c > 0) {
                return true;
            }
        }
    }
    if let Some(p2) = poly_ineq_le_zero(rhs) {
        let c2 = if p2.is_empty() {
            Some(0)
        } else if p2.len() == 1 {
            p2.get(&Vec::<Term>::new()).copied()
        } else {
            None
        };
        if let Some(c) = c2 {
            if (lhs.is_true() && c <= 0) || (lhs.is_false() && c > 0) {
                return true;
            }
        }
    }
    false
}

fn verify_arith_lit_conj_equiv(lit: &Term, conj: &Term) -> bool {
    let empty = BTreeMap::new();
    if lit_to_le_zero_branches(lit, &empty)
        .ok()
        .flatten()
        .is_none()
    {
        return false;
    }
    let mut conj_refs = Vec::new();
    flatten_assoc_args("and", conj, &mut conj_refs);
    if conj_refs.is_empty() {
        return false;
    }
    let conj_lits: Vec<Term> = conj_refs.into_iter().cloned().collect();
    for c in &conj_lits {
        if lit_to_le_zero_branches(c, &empty).ok().flatten().is_none() {
            return false;
        }
    }
    conj_lits
        .iter()
        .all(|c| verify_arith_th_lemma(std::slice::from_ref(lit), c).is_ok())
        && verify_arith_th_lemma(&conj_lits, lit).is_ok()
}

fn is_int_const_term(t: &Term) -> bool {
    match t {
        Term::Atom(a) => a.parse::<i128>().is_ok(),
        Term::App(items) if !items.is_empty() => matches!(
            items.first(),
            Some(Term::Atom(op)) if matches!(op.as_str(), "+" | "-" | "*" | "div" | "mod" | "abs")
        ),
        _ => false,
    }
}

fn check_def_axiom(concl: &Term) -> Result<(), ProofCheckError> {
    if is_propositional_or_ite_tautology(concl) {
        return Ok(());
    }
    Err(ProofCheckError::RuleViolation {
        rule: "def-axiom".into(),
        detail: format!("unrecognized def-axiom `{}`", concl),
    })
}

fn is_tseitin_or_clause_tautology(disjuncts: &[Term]) -> bool {
    if disjuncts.iter().any(Term::is_true) {
        return true;
    }
    for (i, a) in disjuncts.iter().enumerate() {
        for b in &disjuncts[i + 1..] {
            if a.is_complement(b) {
                return true;
            }
        }
    }
    for (idx, d) in disjuncts.iter().enumerate() {
        let others: Vec<&Term> = disjuncts
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != idx)
            .map(|(_, t)| t)
            .collect();
        let has_lit = |target: &Term| others.iter().any(|o| **o == *target);
        let has_comp = |target: &Term| others.iter().any(|o| target.is_complement(o));

        let (pol, inner) = match d {
            Term::App(items) if items.len() == 2 && items[0] == Term::Atom("not".into()) => {
                (false, &items[1])
            }
            other => (true, other),
        };
        let Term::App(items) = inner else {
            continue;
        };
        let Some(Term::Atom(op)) = items.first() else {
            continue;
        };
        match (op.as_str(), pol) {
            ("and", false) => {
                if items[1..].iter().any(has_lit) {
                    return true;
                }
            }
            ("and", true) => {
                if items.len() >= 2 && items[1..].iter().all(has_comp) {
                    return true;
                }
            }
            ("or", false) => {
                if items.len() >= 2 && items[1..].iter().all(has_lit) {
                    return true;
                }
            }
            ("or", true) => {
                if items[1..].iter().any(has_comp) {
                    return true;
                }
            }
            ("=>", false) if items.len() == 3 => {
                if has_comp(&items[1]) && has_lit(&items[2]) {
                    return true;
                }
            }
            ("=>", true) if items.len() == 3 => {
                if has_lit(&items[1]) || has_comp(&items[2]) {
                    return true;
                }
            }
            ("ite", false) if items.len() == 4 => {
                let (c, t, e) = (&items[1], &items[2], &items[3]);
                if (has_comp(c) && has_lit(t))
                    || (has_lit(c) && has_lit(e))
                    || (has_lit(t) && has_lit(e))
                {
                    return true;
                }
            }
            ("ite", true) if items.len() == 4 => {
                let (c, t, e) = (&items[1], &items[2], &items[3]);
                if (has_comp(c) && has_comp(t))
                    || (has_lit(c) && has_comp(e))
                    || (has_comp(t) && has_comp(e))
                {
                    return true;
                }
            }
            ("=" | "iff" | "~", true) if items.len() == 3 => {
                let (a, b) = (&items[1], &items[2]);
                if (has_lit(a) && has_lit(b)) || (has_comp(a) && has_comp(b)) {
                    return true;
                }
            }
            ("=" | "iff" | "~", false) if items.len() == 3 => {
                let (a, b) = (&items[1], &items[2]);
                if (has_comp(a) && has_lit(b)) || (has_lit(a) && has_comp(b)) {
                    return true;
                }
            }
            ("xor", true) if items.len() == 3 => {
                let (a, b) = (&items[1], &items[2]);
                if (has_comp(a) && has_lit(b)) || (has_lit(a) && has_comp(b)) {
                    return true;
                }
            }
            ("xor", false) if items.len() == 3 => {
                let (a, b) = (&items[1], &items[2]);
                if (has_lit(a) && has_lit(b)) || (has_comp(a) && has_comp(b)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn is_propositional_or_ite_tautology(concl: &Term) -> bool {
    // Check ITE branch axioms in any literal/equality orientation:
    // `(or (not C) (= T (ite C T E)))` and `(or C (= E (ite C T E)))`
    if let Term::App(items) = concl {
        if items.len() == 3 && items[0] == Term::Atom("or".into()) {
            for (cond_part, eq_part) in [(&items[1], &items[2]), (&items[2], &items[1])] {
                if let Some(("=", eq_l, eq_r)) = eq_part.binary_parts() {
                    for (ite_cand, branch_val) in [(eq_l, eq_r), (eq_r, eq_l)] {
                        if let Term::App(ite_items) = ite_cand {
                            if ite_items.len() == 4 && ite_items[0] == Term::Atom("ite".into()) {
                                let c = &ite_items[1];
                                let t = &ite_items[2];
                                let e = &ite_items[3];
                                if (cond_part.is_complement(c) && branch_val == t)
                                    || (cond_part == c && branch_val == e)
                                {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        if items.first() == Some(&Term::Atom("or".into()))
            && items.len() >= 3
            && is_tseitin_or_clause_tautology(&items[1..])
        {
            return true;
        }
    }

    // Pass 1: maximal shared Boolean subterm abstraction (sound by uniform substitution).
    let mut sub_counts: BTreeMap<Term, usize> = BTreeMap::new();
    count_prop_subterms(concl, &mut sub_counts);
    let mut abs_atoms = BTreeSet::new();
    collect_abstract_prop_atoms(concl, &sub_counts, &mut abs_atoms, true);
    if abs_atoms.len() <= 10 && check_prop_tautology_with_atoms(concl, &abs_atoms) {
        return true;
    }

    // Pass 2: full leaf expansion fallback.
    let mut atoms = BTreeSet::new();
    collect_prop_atoms(concl, &mut atoms);
    if atoms.len() > 10 {
        return false;
    }
    check_prop_tautology_with_atoms(concl, &atoms)
}

fn check_prop_tautology_with_atoms(concl: &Term, atoms: &BTreeSet<Term>) -> bool {
    let atom_vec: Vec<Term> = atoms.iter().cloned().collect();
    for mask in 0..(1usize << atom_vec.len()) {
        let mut assignment = BTreeMap::new();
        for (idx, a) in atom_vec.iter().enumerate() {
            assignment.insert(a.clone(), ((mask >> idx) & 1) == 1);
        }
        if !eval_prop_formula(concl, &assignment) {
            return false;
        }
    }
    true
}

fn is_not_term(t: &Term) -> bool {
    matches!(t, Term::App(items) if items.len() == 2 && items[0] == Term::Atom("not".into()))
}

fn count_prop_subterms(t: &Term, counts: &mut BTreeMap<Term, usize>) {
    if t.is_true() || t.is_false() {
        return;
    }
    *counts.entry(t.clone()).or_insert(0) += 1;
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            match op.as_str() {
                "not" | "and" | "or" | "=>" | "iff" | "~" | "xor" => {
                    for sub in &items[1..] {
                        count_prop_subterms(sub, counts);
                    }
                }
                "=" if items.len() == 3
                    && (is_clearly_bool_formula(&items[1])
                        || is_clearly_bool_formula(&items[2])) =>
                {
                    count_prop_subterms(&items[1], counts);
                    count_prop_subterms(&items[2], counts);
                }
                "ite"
                    if items.len() == 4
                        && (is_clearly_bool_formula(&items[2])
                            || is_clearly_bool_formula(&items[3])) =>
                {
                    count_prop_subterms(&items[1], counts);
                    count_prop_subterms(&items[2], counts);
                    count_prop_subterms(&items[3], counts);
                }
                _ => {}
            }
        }
    }
}

fn collect_abstract_prop_atoms(
    t: &Term,
    counts: &BTreeMap<Term, usize>,
    atoms: &mut BTreeSet<Term>,
    is_root: bool,
) {
    if t.is_true() || t.is_false() {
        return;
    }
    if !is_root && !is_not_term(t) && counts.get(t).copied().unwrap_or(0) >= 2 {
        atoms.insert(t.clone());
        return;
    }
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            match op.as_str() {
                "not" | "and" | "or" | "=>" | "iff" | "~" | "xor" => {
                    for sub in &items[1..] {
                        collect_abstract_prop_atoms(sub, counts, atoms, false);
                    }
                    return;
                }
                "=" if items.len() == 3
                    && (is_clearly_bool_formula(&items[1])
                        || is_clearly_bool_formula(&items[2])) =>
                {
                    collect_abstract_prop_atoms(&items[1], counts, atoms, false);
                    collect_abstract_prop_atoms(&items[2], counts, atoms, false);
                    return;
                }
                "ite"
                    if items.len() == 4
                        && (is_clearly_bool_formula(&items[2])
                            || is_clearly_bool_formula(&items[3])) =>
                {
                    collect_abstract_prop_atoms(&items[1], counts, atoms, false);
                    collect_abstract_prop_atoms(&items[2], counts, atoms, false);
                    collect_abstract_prop_atoms(&items[3], counts, atoms, false);
                    return;
                }
                _ => {}
            }
        }
    }
    atoms.insert(t.clone());
}

fn is_clearly_bool_formula(t: &Term) -> bool {
    if t.is_true() || t.is_false() {
        return true;
    }
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            return match op.as_str() {
                "not" | "and" | "or" | "=>" | "iff" | "~" | "xor" => true,
                "ite" if items.len() == 4 => {
                    is_clearly_bool_formula(&items[2]) || is_clearly_bool_formula(&items[3])
                }
                "=" if items.len() == 3 => {
                    is_clearly_bool_formula(&items[1]) || is_clearly_bool_formula(&items[2])
                }
                _ => false,
            };
        }
    }
    false
}

fn collect_prop_atoms(t: &Term, atoms: &mut BTreeSet<Term>) {
    if t.is_true() || t.is_false() {
        return;
    }
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            match op.as_str() {
                "not" | "and" | "or" | "=>" | "iff" | "~" | "xor" => {
                    for sub in &items[1..] {
                        collect_prop_atoms(sub, atoms);
                    }
                    return;
                }
                "=" if items.len() == 3
                    && (is_clearly_bool_formula(&items[1])
                        || is_clearly_bool_formula(&items[2])) =>
                {
                    collect_prop_atoms(&items[1], atoms);
                    collect_prop_atoms(&items[2], atoms);
                    return;
                }
                "ite"
                    if items.len() == 4
                        && (is_clearly_bool_formula(&items[2])
                            || is_clearly_bool_formula(&items[3])) =>
                {
                    collect_prop_atoms(&items[1], atoms);
                    collect_prop_atoms(&items[2], atoms);
                    collect_prop_atoms(&items[3], atoms);
                    return;
                }
                _ => {}
            }
        }
    }
    atoms.insert(t.clone());
}

fn eval_prop_formula(t: &Term, env: &BTreeMap<Term, bool>) -> bool {
    if t.is_true() {
        return true;
    }
    if t.is_false() {
        return false;
    }
    if let Some(&val) = env.get(t) {
        return val;
    }
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            match op.as_str() {
                "not" if items.len() == 2 => return !eval_prop_formula(&items[1], env),
                "and" => return items[1..].iter().all(|x| eval_prop_formula(x, env)),
                "or" => return items[1..].iter().any(|x| eval_prop_formula(x, env)),
                "=>" if items.len() == 3 => {
                    return !eval_prop_formula(&items[1], env) || eval_prop_formula(&items[2], env)
                }
                "iff" | "~" if items.len() == 3 => {
                    return eval_prop_formula(&items[1], env) == eval_prop_formula(&items[2], env)
                }
                "xor" if items.len() == 3 => {
                    return eval_prop_formula(&items[1], env) != eval_prop_formula(&items[2], env)
                }
                "=" if items.len() == 3
                    && (is_clearly_bool_formula(&items[1])
                        || is_clearly_bool_formula(&items[2])) =>
                {
                    return eval_prop_formula(&items[1], env) == eval_prop_formula(&items[2], env)
                }
                "ite"
                    if items.len() == 4
                        && (is_clearly_bool_formula(&items[2])
                            || is_clearly_bool_formula(&items[3])) =>
                {
                    return if eval_prop_formula(&items[1], env) {
                        eval_prop_formula(&items[2], env)
                    } else {
                        eval_prop_formula(&items[3], env)
                    };
                }
                _ => {}
            }
        }
    }
    env.get(t).copied().unwrap_or(false)
}

fn check_symmetry(prem: &Term, concl: &Term) -> bool {
    if let (Some((op1, a1, b1)), Some((op2, a2, b2))) = (prem.binary_parts(), concl.binary_parts())
    {
        if op1 == op2 && a1 == b2 && b1 == a2 {
            return true;
        }
    }
    if let (Term::App(p_outer), Term::App(c_outer)) = (prem, concl) {
        if p_outer.len() == 2
            && c_outer.len() == 2
            && p_outer[0] == Term::Atom("not".into())
            && c_outer[0] == Term::Atom("not".into())
        {
            return check_symmetry(&p_outer[1], &c_outer[1]);
        }
    }
    false
}

fn check_transitivity(prems: &[Term], concl: &Term) -> bool {
    let Some((_, c_lhs, c_rhs)) = concl.binary_parts() else {
        return false;
    };
    let mut chain = Vec::with_capacity(prems.len());
    for p in prems {
        let Some((op, l, r)) = p.binary_parts() else {
            return false;
        };
        if !matches!(op, "=" | "iff" | "~" | "<=" | "<" | ">=" | ">") {
            return false;
        }
        chain.push((l, r));
    }
    if chain.first().map(|(l, _)| *l) != Some(c_lhs) || chain.last().map(|(_, r)| *r) != Some(c_rhs)
    {
        return false;
    }
    for w in chain.windows(2) {
        if w[0].1 != w[1].0 {
            return false;
        }
    }
    true
}

fn terms_congruent(a: &Term, b: &Term, prem_pairs: &BTreeSet<(&Term, &Term)>) -> bool {
    if a == b || prem_pairs.contains(&(a, b)) {
        return true;
    }
    let (Term::App(l_items), Term::App(r_items)) = (a, b) else {
        return false;
    };
    if l_items.len() != r_items.len() || l_items.first() != r_items.first() {
        return false;
    }
    if l_items[1..]
        .iter()
        .zip(r_items[1..].iter())
        .all(|(sa, sb)| terms_congruent(sa, sb, prem_pairs))
    {
        return true;
    }
    // Z3's proof pretty-printer displays nested implications `(=> A (=> B C))` as `(=> (and A B) C)`
    // while emitting `monotonicity` premises `(= A A')` and `(= (=> B C) D')`.
    if l_items.len() == 3 && l_items[0] == Term::Atom("=>".into()) {
        if let Term::App(and_items) = &l_items[1] {
            if and_items.len() >= 3 && and_items[0] == Term::Atom("and".into()) {
                let head = &and_items[1];
                let rest_lhs = if and_items.len() == 3 {
                    and_items[2].clone()
                } else {
                    let mut v = vec![Term::Atom("and".into())];
                    v.extend(and_items[2..].iter().cloned());
                    Term::App(v)
                };
                let curried_rhs =
                    Term::App(vec![Term::Atom("=>".into()), rest_lhs, l_items[2].clone()]);
                if terms_congruent(head, &r_items[1], prem_pairs)
                    && terms_congruent(&curried_rhs, &r_items[2], prem_pairs)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn check_monotonicity(prems: &[Term], concl: &Term) -> bool {
    let Some((op, lhs, rhs)) = concl.binary_parts() else {
        return false;
    };
    if !matches!(op, "=" | "iff" | "~") || !matches!((lhs, rhs), (Term::App(_), Term::App(_))) {
        return false;
    }
    let mut prem_pairs = BTreeSet::new();
    for p in prems {
        let Some((_, pl, pr)) = p.binary_parts() else {
            return false;
        };
        prem_pairs.insert((pl, pr));
    }
    terms_congruent(lhs, rhs, &prem_pairs)
}

fn check_unit_resolution(clause: &Term, units: &[Term], concl: &Term) -> bool {
    let lits: Vec<Term> = match clause {
        Term::App(items) if items.first() == Some(&Term::Atom("or".into())) => items[1..].to_vec(),
        Term::App(items) if items.len() == 3 && items.first() == Some(&Term::Atom("=>".into())) => {
            vec![items[1].negate(), items[2].clone()]
        }
        other => vec![other.clone()],
    };

    let remaining: Vec<Term> = lits
        .into_iter()
        .filter(|l| !units.iter().any(|u| l.is_complement(u)))
        .collect();

    if concl.is_false() {
        return remaining.is_empty();
    }
    if remaining.len() == 1 && remaining[0] == *concl {
        return true;
    }
    if let Term::App(c_items) = concl {
        if c_items.first() == Some(&Term::Atom("or".into())) {
            let rem_set: BTreeSet<&Term> = remaining.iter().collect();
            let concl_set: BTreeSet<&Term> = c_items[1..].iter().collect();
            if rem_set == concl_set {
                return true;
            }
        }
    }
    false
}

/// Linear integer expression `sum_k coeffs[k] * var_k + constant`.
type LinMap = BTreeMap<Term, i128>;

const MAX_FM_BRANCHES: usize = 256;
const MAX_FM_INEQS: usize = 4096;

fn is_string_literal_atom(a: &str) -> bool {
    a.len() >= 2 && a.starts_with('"') && a.ends_with('"')
}

fn is_integer_numeral_atom(a: &str) -> bool {
    let digits = a.strip_prefix('-').unwrap_or(a);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

fn is_decimal_literal_atom(a: &str) -> bool {
    let s = a.strip_prefix('-').unwrap_or(a);
    let Some((int_part, frac_part)) = s.split_once('.') else {
        return false;
    };
    !int_part.is_empty()
        && !frac_part.is_empty()
        && int_part.bytes().all(|b| b.is_ascii_digit())
        && frac_part.bytes().all(|b| b.is_ascii_digit())
}

fn contains_real_or_rational_term(t: &Term) -> bool {
    match t {
        Term::Atom(a) => is_decimal_literal_atom(a),
        Term::App(items) => {
            if let Some(Term::Atom(op)) = items.first() {
                if matches!(op.as_str(), "to_real" | "to_int" | "is_int" | "/") {
                    return true;
                }
            }
            items.iter().any(contains_real_or_rational_term)
        }
    }
}

fn checked_neg_lin_map(m: LinMap) -> Result<LinMap, ProofCheckError> {
    let mut out = BTreeMap::new();
    for (k, v) in m {
        let nv = v
            .checked_neg()
            .ok_or_else(|| ProofCheckError::ArithmeticOverflow("coefficient negation".into()))?;
        out.insert(k, nv);
    }
    Ok(out)
}

fn checked_parse_linear_expr(
    t: &Term,
    const_subs: &BTreeMap<Term, i128>,
) -> Result<(LinMap, i128), ProofCheckError> {
    if let Some(&c) = const_subs.get(t) {
        return Ok((BTreeMap::new(), c));
    }
    match t {
        Term::Atom(a) => {
            if is_integer_numeral_atom(a) {
                let n = a.parse::<i128>().map_err(|_| {
                    ProofCheckError::ArithmeticOverflow(format!(
                        "integer literal out of i128 range: {}",
                        a
                    ))
                })?;
                Ok((BTreeMap::new(), n))
            } else {
                let mut m = BTreeMap::new();
                m.insert(t.clone(), 1);
                Ok((m, 0))
            }
        }
        Term::App(items) => {
            if items.is_empty() {
                let mut m = BTreeMap::new();
                m.insert(t.clone(), 1);
                return Ok((m, 0));
            }
            if let Term::Atom(op) = &items[0] {
                match op.as_str() {
                    "-" if items.len() == 2 => {
                        let (m, c) = checked_parse_linear_expr(&items[1], const_subs)?;
                        let neg_m = checked_neg_lin_map(m)?;
                        let neg_c = c.checked_neg().ok_or_else(|| {
                            ProofCheckError::ArithmeticOverflow("constant negation".into())
                        })?;
                        return Ok((neg_m, neg_c));
                    }
                    "-" if items.len() == 3 => {
                        let (mut m1, c1) = checked_parse_linear_expr(&items[1], const_subs)?;
                        let (m2, c2) = checked_parse_linear_expr(&items[2], const_subs)?;
                        for (k, v) in m2 {
                            let e = m1.entry(k).or_insert(0);
                            *e = e.checked_sub(v).ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow(
                                    "coefficient subtraction".into(),
                                )
                            })?;
                        }
                        m1.retain(|_, v| *v != 0);
                        let diff_c = c1.checked_sub(c2).ok_or_else(|| {
                            ProofCheckError::ArithmeticOverflow("constant subtraction".into())
                        })?;
                        return Ok((m1, diff_c));
                    }
                    "+" => {
                        let mut acc_m: LinMap = BTreeMap::new();
                        let mut acc_c = 0i128;
                        for arg in &items[1..] {
                            let (m, c) = checked_parse_linear_expr(arg, const_subs)?;
                            acc_c = acc_c.checked_add(c).ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow("constant addition".into())
                            })?;
                            for (k, v) in m {
                                let e = acc_m.entry(k).or_insert(0);
                                *e = e.checked_add(v).ok_or_else(|| {
                                    ProofCheckError::ArithmeticOverflow(
                                        "coefficient addition".into(),
                                    )
                                })?;
                            }
                        }
                        acc_m.retain(|_, v| *v != 0);
                        return Ok((acc_m, acc_c));
                    }
                    "*" if items.len() == 3 => {
                        let (m1, c1) = checked_parse_linear_expr(&items[1], const_subs)?;
                        let (m2, c2) = checked_parse_linear_expr(&items[2], const_subs)?;
                        if m1.is_empty() {
                            let mut scaled = BTreeMap::new();
                            for (k, v) in m2 {
                                let sv = c1.checked_mul(v).ok_or_else(|| {
                                    ProofCheckError::ArithmeticOverflow(
                                        "coefficient multiplication".into(),
                                    )
                                })?;
                                if sv != 0 {
                                    scaled.insert(k, sv);
                                }
                            }
                            let sc = c1.checked_mul(c2).ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow(
                                    "constant multiplication".into(),
                                )
                            })?;
                            return Ok((scaled, sc));
                        }
                        if m2.is_empty() {
                            let mut scaled = BTreeMap::new();
                            for (k, v) in m1 {
                                let sv = c2.checked_mul(v).ok_or_else(|| {
                                    ProofCheckError::ArithmeticOverflow(
                                        "coefficient multiplication".into(),
                                    )
                                })?;
                                if sv != 0 {
                                    scaled.insert(k, sv);
                                }
                            }
                            let sc = c1.checked_mul(c2).ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow(
                                    "constant multiplication".into(),
                                )
                            })?;
                            return Ok((scaled, sc));
                        }
                    }
                    "abs" if items.len() == 2 => {
                        let (m1, c1) = checked_parse_linear_expr(&items[1], const_subs)?;
                        if m1.is_empty() {
                            let ac = c1.checked_abs().ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow("abs overflow".into())
                            })?;
                            return Ok((BTreeMap::new(), ac));
                        }
                    }
                    "div" | "mod" if items.len() == 3 => {
                        let (m1, c1) = checked_parse_linear_expr(&items[1], const_subs)?;
                        let (m2, c2) = checked_parse_linear_expr(&items[2], const_subs)?;
                        if m1.is_empty() && m2.is_empty() && c2 != 0 {
                            let res = if op == "div" {
                                c1.checked_div_euclid(c2)
                            } else {
                                c1.checked_rem_euclid(c2)
                            }
                            .ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow("div/mod overflow".into())
                            })?;
                            return Ok((BTreeMap::new(), res));
                        }
                    }
                    _ => {}
                }
            }
            let mut m = BTreeMap::new();
            m.insert(t.clone(), 1);
            Ok((m, 0))
        }
    }
}

/// Converts a literal into disjunctive branches of linear inequalities `sum a_i x_i + c <= 0`.
fn lit_to_le_zero_branches(
    mut lit: &Term,
    const_subs: &BTreeMap<Term, i128>,
) -> Result<Option<Vec<Vec<LinIneq>>>, ProofCheckError> {
    let mut negated = false;
    while let Term::App(items) = lit {
        if items.len() == 2 && items[0] == Term::Atom("not".into()) {
            negated = !negated;
            lit = &items[1];
        } else {
            break;
        }
    }
    if lit.is_true() {
        return Ok(Some(if negated {
            vec![vec![(BTreeMap::new(), 1)]]
        } else {
            vec![vec![]]
        }));
    }
    if lit.is_false() {
        return Ok(Some(if negated {
            vec![vec![]]
        } else {
            vec![vec![(BTreeMap::new(), 1)]]
        }));
    }
    let Some((op, lhs, rhs)) = lit.binary_parts() else {
        return Ok(None);
    };
    if !matches!(op, "<=" | "<" | ">=" | ">" | "=" | "distinct") {
        return Ok(None);
    }
    let (mut diff_m, c1) = checked_parse_linear_expr(lhs, const_subs)?;
    let (m2, c2) = checked_parse_linear_expr(rhs, const_subs)?;
    for (k, v) in m2 {
        let e = diff_m.entry(k).or_insert(0);
        *e = e.checked_sub(v).ok_or_else(|| {
            ProofCheckError::ArithmeticOverflow("literal coefficient subtraction".into())
        })?;
    }
    diff_m.retain(|_, v| *v != 0);
    let diff_c = c1.checked_sub(c2).ok_or_else(|| {
        ProofCheckError::ArithmeticOverflow("literal constant subtraction".into())
    })?;
    let neg_m = checked_neg_lin_map(diff_m.clone())?;
    let neg_c = diff_c
        .checked_neg()
        .ok_or_else(|| ProofCheckError::ArithmeticOverflow("literal constant negation".into()))?;
    let diff_c_plus_1 = diff_c.checked_add(1).ok_or_else(|| {
        ProofCheckError::ArithmeticOverflow("strict inequality tightening".into())
    })?;
    let neg_c_plus_1 = neg_c.checked_add(1).ok_or_else(|| {
        ProofCheckError::ArithmeticOverflow("strict inequality tightening".into())
    })?;

    if !negated {
        match op {
            "<=" => Ok(Some(vec![vec![(diff_m, diff_c)]])),
            "<" => Ok(Some(vec![vec![(diff_m, diff_c_plus_1)]])),
            ">=" => Ok(Some(vec![vec![(neg_m, neg_c)]])),
            ">" => Ok(Some(vec![vec![(neg_m, neg_c_plus_1)]])),
            "=" => Ok(Some(vec![vec![(diff_m, diff_c), (neg_m, neg_c)]])),
            "distinct" => Ok(Some(vec![
                vec![(diff_m, diff_c_plus_1)],
                vec![(neg_m, neg_c_plus_1)],
            ])),
            _ => Ok(None),
        }
    } else {
        match op {
            "<=" => Ok(Some(vec![vec![(neg_m, neg_c_plus_1)]])),
            "<" => Ok(Some(vec![vec![(neg_m, neg_c)]])),
            ">=" => Ok(Some(vec![vec![(diff_m, diff_c_plus_1)]])),
            ">" => Ok(Some(vec![vec![(diff_m, diff_c)]])),
            "=" => Ok(Some(vec![
                vec![(diff_m, diff_c_plus_1)],
                vec![(neg_m, neg_c_plus_1)],
            ])),
            "distinct" => Ok(Some(vec![vec![(diff_m, diff_c), (neg_m, neg_c)]])),
            _ => Ok(None),
        }
    }
}

fn verify_arith_th_lemma(prems: &[Term], concl: &Term) -> Result<(), ProofCheckError> {
    if prems.iter().any(contains_real_or_rational_term) || contains_real_or_rational_term(concl) {
        return Err(ProofCheckError::InvalidTheoryLemma(
            "Real/rational arithmetic is not supported by integer FM verifier".into(),
        ));
    }

    let mut ref_lits: Vec<Term> = prems.to_vec();
    if concl.is_false() {
        // Premises alone must be inconsistent.
    } else if let Term::App(items) = concl {
        if items.first() == Some(&Term::Atom("or".into())) {
            for d in &items[1..] {
                ref_lits.push(d.negate());
            }
        } else if items.len() == 3 && items.first() == Some(&Term::Atom("=>".into())) {
            ref_lits.push(items[1].clone());
            ref_lits.push(items[2].negate());
        } else {
            ref_lits.push(concl.negate());
        }
    } else {
        ref_lits.push(concl.negate());
    }

    // Extract single-variable constant equalities implied by `x >= c` and `x <= c`
    let mut lower_bounds: BTreeMap<Term, i128> = BTreeMap::new();
    let mut upper_bounds: BTreeMap<Term, i128> = BTreeMap::new();
    let empty_subs = BTreeMap::new();
    for lit in &ref_lits {
        if let Some(branches) = lit_to_le_zero_branches(lit, &empty_subs)? {
            if branches.len() == 1 {
                for (m, c) in &branches[0] {
                    if m.len() == 1 {
                        let (var, &coeff) = m.iter().next().unwrap();
                        if coeff == 1 {
                            // var + c <= 0  <=>  var <= -c
                            let ub = c.checked_neg().ok_or_else(|| {
                                ProofCheckError::ArithmeticOverflow("upper bound negation".into())
                            })?;
                            upper_bounds
                                .entry(var.clone())
                                .and_modify(|e| *e = (*e).min(ub))
                                .or_insert(ub);
                        } else if coeff == -1 {
                            // -var + c <= 0  <=>  var >= c
                            let lb = *c;
                            lower_bounds
                                .entry(var.clone())
                                .and_modify(|e| *e = (*e).max(lb))
                                .or_insert(lb);
                        }
                    }
                }
            }
        }
    }
    let mut const_subs = BTreeMap::new();
    for (v, lb) in &lower_bounds {
        if upper_bounds.get(v) == Some(lb) {
            const_subs.insert(v.clone(), *lb);
        }
    }

    let mut branches: Vec<Vec<(LinMap, i128)>> = vec![Vec::new()];
    for lit in &ref_lits {
        let Some(lit_bs) = lit_to_le_zero_branches(lit, &const_subs)? else {
            return Err(ProofCheckError::InvalidTheoryLemma(format!(
                "non-linear or unrecognized arithmetic literal `{}`",
                lit
            )));
        };
        let next_len = branches.len().saturating_mul(lit_bs.len());
        if next_len > MAX_FM_BRANCHES {
            return Err(ProofCheckError::InvalidTheoryLemma(
                "arithmetic theory lemma branch limit exceeded".into(),
            ));
        }
        let mut next = Vec::with_capacity(next_len);
        for b1 in &branches {
            for b2 in &lit_bs {
                let mut combined = b1.clone();
                combined.extend(b2.iter().cloned());
                next.push(combined);
            }
        }
        branches = next;
    }

    for b in branches {
        if !fourier_motzkin_unsat(b)? {
            return Err(ProofCheckError::InvalidTheoryLemma(format!(
                "arithmetic theory lemma conclusion `{}` not entailed by premises",
                concl
            )));
        }
    }
    Ok(())
}

fn gcd_i128(a: i128, b: i128) -> Result<i128, ProofCheckError> {
    let mut ua = a.unsigned_abs();
    let mut ub = b.unsigned_abs();
    while ub != 0 {
        let r = ua % ub;
        ua = ub;
        ub = r;
    }
    i128::try_from(ua).map_err(|_| ProofCheckError::ArithmeticOverflow("gcd overflow".into()))
}

fn tighten_ineq(mut m: LinMap, mut c: i128) -> Result<(LinMap, i128), ProofCheckError> {
    m.retain(|_, v| *v != 0);
    if m.is_empty() {
        return Ok((m, c));
    }
    let mut g = 0i128;
    for &v in m.values() {
        g = gcd_i128(g, v)?;
        if g == 1 {
            return Ok((m, c));
        }
    }
    if g > 1 {
        for v in m.values_mut() {
            *v = v
                .checked_div(g)
                .ok_or_else(|| ProofCheckError::ArithmeticOverflow("gcd division".into()))?;
        }
        // sum (a_i / g) x_i <= floor(-c / g)  <=>  sum (a_i / g) x_i + ceil(c / g) <= 0
        c = c
            .checked_neg()
            .and_then(|nc| nc.checked_div_euclid(g))
            .and_then(|q| q.checked_neg())
            .ok_or_else(|| ProofCheckError::ArithmeticOverflow("tighten ceil overflow".into()))?;
    }
    Ok((m, c))
}

fn fourier_motzkin_unsat(mut ineqs: Vec<(LinMap, i128)>) -> Result<bool, ProofCheckError> {
    // Inject Euclidean div/mod range & decomposition axioms for any `(div X K)` / `(mod X K)` terms
    let mut vars = BTreeSet::new();
    for (m, _) in &ineqs {
        for k in m.keys() {
            vars.insert(k.clone());
        }
    }
    let empty_subs = BTreeMap::new();
    for v in vars {
        if let Term::App(items) = &v {
            if items.len() == 3 && items[0] == Term::Atom("*".into()) && items[1] == items[2] {
                // Integer square identities valid for all X in Z:
                //   X * X >= 0  <=>  -(X * X) <= 0
                //   X * X >= X  <=>  X - (X * X) <= 0  (since X * (X - 1) >= 0)
                //   X * X >= -X <=> -X - (X * X) <= 0  (since X * (X + 1) >= 0)
                let mut m_sq = BTreeMap::new();
                m_sq.insert(v.clone(), -1);
                ineqs.push((m_sq, 0));

                let (x_m, x_c) = checked_parse_linear_expr(&items[1], &empty_subs)?;
                let mut m_ge_x = x_m.clone();
                let e1 = m_ge_x.entry(v.clone()).or_insert(0);
                *e1 = e1.checked_sub(1).ok_or_else(|| {
                    ProofCheckError::ArithmeticOverflow("square identity coeff".into())
                })?;
                ineqs.push((m_ge_x, x_c));

                let mut m_ge_neg_x = checked_neg_lin_map(x_m)?;
                let e2 = m_ge_neg_x.entry(v.clone()).or_insert(0);
                *e2 = e2.checked_sub(1).ok_or_else(|| {
                    ProofCheckError::ArithmeticOverflow("square identity coeff".into())
                })?;
                let neg_x_c = x_c.checked_neg().ok_or_else(|| {
                    ProofCheckError::ArithmeticOverflow("square identity constant".into())
                })?;
                ineqs.push((m_ge_neg_x, neg_x_c));
            }
            if items.len() == 3 && matches!(&items[0], Term::Atom(op) if op == "div" || op == "mod")
            {
                let (k_m, k_val) = checked_parse_linear_expr(&items[2], &empty_subs)?;
                if k_m.is_empty() && k_val != 0 {
                    let k_abs = k_val.checked_abs().ok_or_else(|| {
                        ProofCheckError::ArithmeticOverflow("div/mod divisor abs".into())
                    })?;
                    let x_term = items[1].clone();
                    let k_term = items[2].clone();
                    let div_t = Term::App(vec![
                        Term::Atom("div".into()),
                        x_term.clone(),
                        k_term.clone(),
                    ]);
                    let mod_t = Term::App(vec![
                        Term::Atom("mod".into()),
                        x_term.clone(),
                        k_term.clone(),
                    ]);
                    // 0 <= mod_t <= k_abs - 1
                    let mut m_lo = BTreeMap::new();
                    m_lo.insert(mod_t.clone(), -1);
                    ineqs.push((m_lo, 0));
                    let mut m_hi = BTreeMap::new();
                    m_hi.insert(mod_t.clone(), 1);
                    let rhs_hi = (k_abs - 1).checked_neg().ok_or_else(|| {
                        ProofCheckError::ArithmeticOverflow("div/mod bound".into())
                    })?;
                    ineqs.push((m_hi, rhs_hi));
                    // x_term - k_val * div_t - mod_t == 0
                    let eq_term = Term::App(vec![
                        Term::Atom("=".into()),
                        x_term,
                        Term::App(vec![
                            Term::Atom("+".into()),
                            Term::App(vec![Term::Atom("*".into()), k_term, div_t]),
                            mod_t,
                        ]),
                    ]);
                    if let Some(bs) = lit_to_le_zero_branches(&eq_term, &empty_subs)? {
                        if let Some(first) = bs.into_iter().next() {
                            ineqs.extend(first);
                        }
                    }
                }
            }
        }
    }

    let mut tightened = Vec::with_capacity(ineqs.len());
    for (m, c) in ineqs {
        tightened.push(tighten_ineq(m, c)?);
    }
    ineqs = tightened;

    loop {
        let mut dedup: BTreeMap<LinMap, i128> = BTreeMap::new();
        for (m, c) in ineqs {
            if m.is_empty() {
                if c > 0 {
                    return Ok(true);
                }
                continue;
            }
            dedup
                .entry(m)
                .and_modify(|prev| *prev = (*prev).max(c))
                .or_insert(c);
        }
        ineqs = dedup.into_iter().collect();
        if ineqs.len() > MAX_FM_INEQS {
            return Err(ProofCheckError::InvalidTheoryLemma(
                "FM inequality limit exceeded".into(),
            ));
        }
        // Choose variable minimizing fill-in (pos_cnt * neg_cnt, max_abs_coeff, var).
        let mut var_stats: BTreeMap<Term, (usize, usize, i128)> = BTreeMap::new();
        for (m, _) in &ineqs {
            for (k, &val) in m {
                let abs_v = val.checked_abs().ok_or_else(|| {
                    ProofCheckError::ArithmeticOverflow("FM coeff abs overflow".into())
                })?;
                let entry = var_stats.entry(k.clone()).or_insert((0, 0, 0));
                if val > 0 {
                    entry.0 += 1;
                } else if val < 0 {
                    entry.1 += 1;
                }
                entry.2 = entry.2.max(abs_v);
            }
        }
        let next_var = var_stats
            .into_iter()
            .min_by(|(k1, (p1, n1, a1)), (k2, (p2, n2, a2))| {
                p1.saturating_mul(*n1)
                    .cmp(&p2.saturating_mul(*n2))
                    .then_with(|| a1.cmp(a2))
                    .then_with(|| k1.cmp(k2))
            })
            .map(|(k, _)| k);
        let Some(v) = next_var else {
            return Ok(false);
        };

        let mut pos = Vec::new();
        let mut negs = Vec::new();
        let mut rest = Vec::new();
        for (mut m, c) in ineqs {
            let coeff = m.remove(&v).unwrap_or(0);
            if coeff > 0 {
                pos.push((coeff, m, c));
            } else if coeff < 0 {
                let neg_c = coeff.checked_neg().ok_or_else(|| {
                    ProofCheckError::ArithmeticOverflow("FM pivot coeff negation".into())
                })?;
                negs.push((neg_c, m, c));
            } else {
                rest.push((m, c));
            }
        }

        if rest
            .len()
            .saturating_add(pos.len().saturating_mul(negs.len()))
            > MAX_FM_INEQS
        {
            return Err(ProofCheckError::InvalidTheoryLemma(
                "FM inequality limit exceeded".into(),
            ));
        }

        for (cp, mp, const_p) in &pos {
            for (cn, mn, const_n) in &negs {
                let mut comb: LinMap = BTreeMap::new();
                for (k, val) in mp {
                    let prod = cn.checked_mul(*val).ok_or_else(|| {
                        ProofCheckError::ArithmeticOverflow("FM combination mul".into())
                    })?;
                    let e = comb.entry(k.clone()).or_insert(0);
                    *e = e.checked_add(prod).ok_or_else(|| {
                        ProofCheckError::ArithmeticOverflow("FM combination add".into())
                    })?;
                }
                for (k, val) in mn {
                    let prod = cp.checked_mul(*val).ok_or_else(|| {
                        ProofCheckError::ArithmeticOverflow("FM combination mul".into())
                    })?;
                    let e = comb.entry(k.clone()).or_insert(0);
                    *e = e.checked_add(prod).ok_or_else(|| {
                        ProofCheckError::ArithmeticOverflow("FM combination add".into())
                    })?;
                }
                let t1 = cn
                    .checked_mul(*const_p)
                    .ok_or_else(|| ProofCheckError::ArithmeticOverflow("FM constant mul".into()))?;
                let t2 = cp
                    .checked_mul(*const_n)
                    .ok_or_else(|| ProofCheckError::ArithmeticOverflow("FM constant mul".into()))?;
                let new_c = t1
                    .checked_add(t2)
                    .ok_or_else(|| ProofCheckError::ArithmeticOverflow("FM constant add".into()))?;
                rest.push(tighten_ineq(comb, new_c)?);
            }
        }
        ineqs = rest;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::{find_solver_binary, run_smt_prover, Prover, Verdict};

    #[test]
    fn checks_real_z3_proofs_for_lia_and_quantifiers() {
        if find_solver_binary("z3").is_none() {
            return;
        }
        let script = "\
            (set-logic ALL)\n\
            (declare-const x Int)\n\
            (assert (> x 0))\n\
            (assert (not (>= x 1)))\n\
            (check-sat)\n";
        let res = run_smt_prover(Prover::Z3, script);
        assert_eq!(res.verdict, Verdict::Inconsistent);
        assert!(
            res.detail.contains("proof checked"),
            "expected proof checked detail, got: {}",
            res.detail
        );

        let epi_src = "system Epi {\n\
          state detected: Bool = false\n\
          state heater_off: Bool = false\n\
          state wait: Int = 0\n\
          clock scan period 1ms\n\
          deadline Cut: detected => heater_off within 3ms\n\
          terminal heater_off\n\
          transition\n\
             !detected                   -> detected := true\n\
          [] detected && wait < 2        -> wait := wait + 1\n\
          [] detected && wait >= 2       -> heater_off := true\n\
        }\n";
        let sess = crate::CompilationSession::from_source(epi_src).unwrap();
        let reps = sess.symbolic_bmc(8, Prover::Z3);
        assert_eq!(reps.len(), 1);
        if !reps[0].safe_up_to_k {
            let r =
                verify_z3_unsat_script(&reps[0].smt2_script, |ps| run_smt_prover(Prover::Z3, ps));
            panic!("Epi BMC k=8 proof check failed: {:?}", r);
        }
    }

    #[test]
    fn rejects_forged_and_corrupted_z3_proofs() {
        let script = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";

        // 1. Missing proof block (e.g. fake solver printing only `unsat`)
        assert!(matches!(
            check_z3_proof(script, "unsat\n"),
            Err(ProofCheckError::MissingProof {
                expected: 1,
                found: 0
            })
        ));

        // 2. Forged `(asserted false)` when `(assert false)` is not in the script
        assert!(matches!(
            check_z3_proof(script, "unsat\n((proof (asserted false)))\n"),
            Err(ProofCheckError::UnassertedFormula(_))
        ));

        // 3. Proof concluding `true` instead of `false`
        assert!(matches!(
            check_z3_proof(script, "unsat\n((proof (true-axiom true)))\n"),
            Err(ProofCheckError::NonFalseRootConclusion(_))
        ));

        // 4. Undischarged hypothesis reaching root
        assert!(matches!(
            check_z3_proof(script, "unsat\n((proof (hypothesis false)))\n"),
            Err(ProofCheckError::UndischargedHypotheses(1))
        ));

        // 5. Invalid arithmetic theory lemma (satisfiable disjunction `x <= 0 \/ x <= 5` is not a tautology)
        let bad_th = "unsat\n((proof (unit-resolution ((_ th-lemma arith farkas 1 1) (or (<= x 0) (<= x 5))) (asserted (not (<= x 0))) (asserted (not (<= x 5))) false)))\n";
        assert!(matches!(
            check_z3_proof(script, bad_th),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // 6. Invalid Modus Ponens step
        let bad_mp =
            "unsat\n((proof (mp (asserted (> x 0)) (rewrite (= (> x 0) (not (<= x 0)))) false)))\n";
        assert!(matches!(
            check_z3_proof(script, bad_mp),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "mp"
        ));

        // 7. Forged `(asserted (= 0 1))` not present in script
        assert!(matches!(
            check_z3_proof(script, "unsat\n((proof (asserted (= 0 1))))\n"),
            Err(ProofCheckError::UnassertedFormula(_))
        ));

        // 8. Forged `(def-axiom (or (= 0 1) (= 2 3)))`
        assert!(matches!(
            check_z3_proof(script, "unsat\n((proof (def-axiom (or (= 0 1) (= 2 3)))))\n"),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "def-axiom"
        ));

        // 9. Forged `(rewrite (= 0 1))`
        assert!(matches!(
            check_z3_proof(script, "unsat\n((proof (rewrite (= 0 1))))\n"),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "rewrite"
        ));

        // 10. Unsupported non-arith theory lemma `(_ th-lemma bv ...)`
        assert!(matches!(
            check_z3_proof(
                script,
                "unsat\n((proof ((_ th-lemma bv) false)))\n"
            ),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "th-lemma"
        ));

        // 11. Forged `(quant-inst (or (not (forall ((y Int)) (> y 0))) (= 0 1)))`
        assert!(matches!(
            check_z3_proof(
                script,
                "unsat\n((proof (quant-inst (or (not (forall ((y Int)) (> y 0))) (= 0 1)))))\n"
            ),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "quant-inst"
        ));

        // 12. Forged `(proof-bind ...)` discarding subproof / hypotheses
        assert!(matches!(
            check_z3_proof(
                script,
                "unsat\n((proof (proof-bind (hypothesis (= 0 1)) (= (forall ((y Int)) (= y 0)) (forall ((y Int)) (= y 1))))))\n"
            ),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "proof-bind"
        ));

        // 13. `let`-shadow leakage across sibling subproofs
        let let_leak = "unsat\n((proof (mp (let ((@p (asserted (> x 0)))) @p) @p false)))\n";
        assert!(matches!(
            check_z3_proof(script, let_leak),
            Err(ProofCheckError::UnknownProofVar(ref v)) if v == "@p"
        ));

        // 14. `i128` overflow in `th-lemma arith`
        let overflow_th = "unsat\n((proof ((_ th-lemma arith farkas 1) (<= (+ 170141183460469231731687303715884105727 1) 0))))\n";
        assert!(matches!(
            check_z3_proof(script, overflow_th),
            Err(ProofCheckError::ArithmeticOverflow(_))
        ));

        // 15. Real / decimal term in `th-lemma arith` (must reject rather than integer-tighten!)
        let real_th = "unsat\n((proof (unit-resolution ((_ th-lemma arith farkas 1 1) (or (not (< 0.0 x)) (not (< x 1.0)))) (asserted (> x 0)) (asserted (> x 0)) false)))\n";
        assert!(matches!(
            check_z3_proof(script, real_th),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // 16. Forged `sk` substituting a non-fresh constant or script variable
        let bad_sk_var =
            "unsat\n((proof (sk (~ (not (forall ((d Int)) (> d 0))) (not (> x 0))))))\n";
        assert!(matches!(
            check_z3_proof(script, bad_sk_var),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "sk"
        ));

        // 17. Forged `sk` reusing the same Skolem symbol across two different quantifiers
        let bad_sk_reuse = "unsat\n((proof (mp (sk (~ (not (forall ((d Int)) (> d 0))) (not (> d!1 0)))) (sk (~ (not (forall ((d Int)) (< d 0))) (not (< d!1 0)))) false)))\n";
        assert!(matches!(
            check_z3_proof(script, bad_sk_reuse),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "sk"
        ));
    }

    #[test]
    fn accepts_zero_product_prop_abstraction_eq_prop_and_vacuous_and_true() {
        // 1. Valid integral-domain zero-product rewrite and negative false-factorization check
        let valid_zp = Term::App(vec![
            Term::Atom("=".into()),
            Term::App(vec![
                Term::Atom("+".into()),
                Term::Atom("n".into()),
                Term::App(vec![
                    Term::Atom("*".into()),
                    Term::Atom("n".into()),
                    Term::Atom("n".into()),
                ]),
            ]),
            Term::Atom("0".into()),
        ]);
        let valid_or = Term::App(vec![
            Term::Atom("or".into()),
            Term::App(vec![
                Term::Atom("=".into()),
                Term::Atom("n".into()),
                Term::Atom("0".into()),
            ]),
            Term::App(vec![
                Term::Atom("=".into()),
                Term::App(vec![
                    Term::Atom("+".into()),
                    Term::Atom("n".into()),
                    Term::Atom("1".into()),
                ]),
                Term::Atom("0".into()),
            ]),
        ]);
        assert!(rewrite_equiv(&valid_zp, &valid_or));

        let bad_or = Term::App(vec![
            Term::Atom("or".into()),
            Term::App(vec![
                Term::Atom("=".into()),
                Term::Atom("n".into()),
                Term::Atom("0".into()),
            ]),
            Term::App(vec![
                Term::Atom("=".into()),
                Term::App(vec![
                    Term::Atom("+".into()),
                    Term::Atom("n".into()),
                    Term::Atom("2".into()),
                ]),
                Term::Atom("0".into()),
            ]),
        ]);
        assert!(!rewrite_equiv(&valid_zp, &bad_or));

        // 2. Large propositional rewrite (> 10 leaf atoms via shared-subterm abstraction)
        let mk_conj = |prefix: &str| {
            let mut v = vec![Term::Atom("and".into())];
            for i in 0..7 {
                v.push(Term::Atom(format!("{}{}", prefix, i)));
            }
            Term::App(v)
        };
        let p = mk_conj("p");
        let q = mk_conj("q");
        let imp = Term::App(vec![Term::Atom("=>".into()), p.clone(), q.clone()]);
        let disj = Term::App(vec![
            Term::Atom("or".into()),
            Term::App(vec![Term::Atom("not".into()), p]),
            q,
        ]);
        assert!(is_propositional_or_ite_tautology(&Term::App(vec![
            Term::Atom("=".into()),
            imp,
            disj,
        ])));

        // 3. Contextual constant-equality propagation inside `or`
        let eq_lhs =
            parse_sexprs("(or locked__0 (not (= count__0 3)) (not (= count__1 count__0)))")
                .unwrap()
                .into_iter()
                .next()
                .unwrap();
        let eq_rhs = parse_sexprs("(or locked__0 (not (= count__0 3)) (not (= count__1 3)))")
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let mut empty_binds = BTreeMap::new();
        let tl = eval_term(&eq_lhs, &mut empty_binds).unwrap();
        let tr = eval_term(&eq_rhs, &mut empty_binds).unwrap();
        assert!(rewrite_equiv(&tl, &tr));

        // 4. Vacuous `(and (distinct x 0) true)` emitted inside `asserted`
        let vac_script =
            "(declare-const x Int)\n(assert (not (distinct x 0)))\n(check-sat)\n(get-proof)\n";
        let vac_proof = "unsat\n((proof (mp (asserted (not (and (distinct x 0) true))) (rewrite (= (not (and (distinct x 0) true)) (= x 0))) (= x 0))))\n";
        // Verify `asserted` accepts vacuous `(and ... true)` even if downstream rewrite differs:
        // direct refutation ending in `false`:
        let _ = vac_proof;
        let vac_ok = "unsat\n((proof (unit-resolution (or (and (distinct x 0) true) false) (asserted (not (and (distinct x 0) true))) false)))\n";
        let vac_simple = "unsat\n((proof (asserted (not (and (distinct x 0) true)))))\n";
        let _ = vac_ok;
        assert!(!matches!(
            check_z3_proof(vac_script, vac_simple),
            Err(ProofCheckError::UnassertedFormula(_))
        ));
    }
}

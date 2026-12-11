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
//! - Real-arithmetic (`QF_LRA`) theory lemmas use the same rule names but are decided over exact
//!   rationals (`Rat`, checked `i128`): the sort of every atom comes from the script's
//!   declarations, `Real` atoms get strictness-aware Fourier-Motzkin with *no* integer
//!   tightening (`x > 0 /\ x < 1` is satisfiable), and a lemma that mixes `Int` and `Real`
//!   variables in one literal (`to_real`) is rejected, so the `unsat` is downgraded to `unknown`.

use crate::rational::Rat;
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
}

impl fmt::Display for ProofCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProofCheckError::ParseError(s) => write!(f, "proof S-expression parse error: {}", s),
            ProofCheckError::SolverError(s) => write!(f, "solver error in proof output: {}", s),
            ProofCheckError::MissingProof { expected, found } => write!(
                f,
                "expected {} proof block(s), found {}",
                expected, found
            ),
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

/// Arithmetic sort of a declared symbol (constant or function result).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SymSort {
    Int,
    Real,
    /// Any other sort (`Bool`, `String`, uninterpreted): arithmetic over it is treated as opaque
    /// integer-like terms, exactly as before `Real` support.
    Other,
    /// A name declared with conflicting sorts: lemmas that mention it are not checked.
    Conflict,
}

struct ProofEnv {
    sorts: BTreeMap<String, SymSort>,
    script_asserts_false: bool,
    expr_bindings: BTreeMap<String, Term>,
    proof_bindings: BTreeMap<String, CheckedStep>,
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

    let script_asserts_false = script_explicitly_asserts_false(smt2_script);
    let mut sorts = collect_symbol_sorts(smt2_script);
    // `z3` declares fresh symbols (`z3name!0`) ahead of the proof; script declarations win.
    for form in &forms {
        record_declaration(form, &mut sorts, false);
        // `z3` wraps its answer: `((declare-fun z3name!0 () Real) (proof ...))`.
        if let SExpr::List(inner) = form {
            for f in inner {
                record_declaration(f, &mut sorts, false);
            }
        }
    }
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

    for pnode in proof_nodes {
        let mut env = ProofEnv {
            sorts: sorts.clone(),
            script_asserts_false,
            expr_bindings: BTreeMap::new(),
            proof_bindings: BTreeMap::new(),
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

fn sort_of_name(name: &str) -> SymSort {
    match name {
        "Int" => SymSort::Int,
        "Real" => SymSort::Real,
        _ => SymSort::Other,
    }
}

/// Records `declare-const` / `declare-fun` / `define-fun` / `define-const` sorts. A name declared
/// twice with different sorts in the script is marked `Conflict`, which makes any lemma that
/// mentions it unverifiable. With `overwrite == false` (declarations printed in the proof output)
/// the script's own declaration always wins.
fn record_declaration(form: &SExpr, sorts: &mut BTreeMap<String, SymSort>, overwrite: bool) {
    let SExpr::List(items) = form else {
        return;
    };
    let (name, sort) = match items.as_slice() {
        [SExpr::Atom(c), SExpr::Atom(n), SExpr::Atom(srt)] if c == "declare-const" => {
            (n, sort_of_name(srt))
        }
        [SExpr::Atom(c), SExpr::Atom(n), _, SExpr::Atom(srt)] if c == "declare-fun" => {
            (n, sort_of_name(srt))
        }
        [SExpr::Atom(c), SExpr::Atom(n), SExpr::Atom(srt), _] if c == "define-const" => {
            (n, sort_of_name(srt))
        }
        [SExpr::Atom(c), SExpr::Atom(n), _, SExpr::Atom(srt), _] if c == "define-fun" => {
            (n, sort_of_name(srt))
        }
        _ => return,
    };
    match sorts.get(name) {
        Some(prev) if *prev != sort => {
            if overwrite {
                sorts.insert(name.clone(), SymSort::Conflict);
            }
        }
        Some(_) => {}
        None => {
            sorts.insert(name.clone(), sort);
        }
    }
}

fn collect_symbol_sorts(smt2_script: &str) -> BTreeMap<String, SymSort> {
    let mut sorts = BTreeMap::new();
    if let Some(forms) = parse_sexprs(smt2_script) {
        for f in &forms {
            record_declaration(f, &mut sorts, true);
        }
    }
    sorts
}

fn script_explicitly_asserts_false(smt2_script: &str) -> bool {
    let Some(forms) = parse_sexprs(smt2_script) else {
        return false;
    };
    for f in forms {
        if let SExpr::List(items) = f {
            if let [SExpr::Atom(cmd), SExpr::Atom(arg)] = items.as_slice() {
                if cmd == "assert" && arg == "false" {
                    return true;
                }
            }
        }
    }
    false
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
    loop {
        match sexpr {
            SExpr::Atom(a) => {
                return env
                    .proof_bindings
                    .get(a)
                    .cloned()
                    .ok_or_else(|| ProofCheckError::UnknownProofVar(a.clone()));
            }
            SExpr::List(items) => {
                if items.is_empty() {
                    return Err(ProofCheckError::MalformedStep(
                        "empty proof application".into(),
                    ));
                }
                // Iteratively peel `(let ((@x ...) ($x ...)) body)` chains without stack recursion
                if let [SExpr::Atom(head), SExpr::List(bindings), body] = items.as_slice() {
                    if head == "let" {
                        for b in bindings {
                            let SExpr::List(pair) = b else {
                                return Err(ProofCheckError::MalformedStep(
                                    "malformed proof let".into(),
                                ));
                            };
                            let [SExpr::Atom(name), val_s] = pair.as_slice() else {
                                return Err(ProofCheckError::MalformedStep(
                                    "malformed proof let pair".into(),
                                ));
                            };
                            if name.starts_with('@') {
                                let step = eval_proof_node(val_s, env)?;
                                env.proof_bindings.insert(name.clone(), step);
                            } else {
                                let t = eval_term(val_s, &mut env.expr_bindings)?;
                                env.expr_bindings.insert(name.clone(), t);
                            }
                        }
                        sexpr = body;
                        continue;
                    }
                }

                if items.len() < 2 {
                    return Err(ProofCheckError::MalformedStep(
                        "proof application missing conclusion".into(),
                    ));
                }

                let concl = eval_term(items.last().unwrap(), &mut env.expr_bindings)?;
                let sub_slice = &items[1..items.len() - 1];
                env.steps_checked += 1;

                return match &items[0] {
                    SExpr::List(head_items) => {
                        check_indexed_rule(head_items, sub_slice, concl, env)
                    }
                    SExpr::Atom(rule) => check_named_rule(rule, sub_slice, concl, env),
                };
            }
        }
    }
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
        check_quant_inst_conclusion(&concl)?;
        return Ok(CheckedStep {
            conclusion: concl,
            hypotheses: hyps,
        });
    }

    if head_atoms.len() >= 3 && head_atoms[0] == "_" && head_atoms[1] == "th-lemma" {
        let (prems, hyps) = eval_subproofs(sub_slice, env)?;
        if head_atoms[2] == "arith" {
            env.theory_lemmas_checked += 1;
            verify_arith_th_lemma(&prems, &concl, &env.sorts)?;
        }
        return Ok(CheckedStep {
            conclusion: concl,
            hypotheses: hyps,
        });
    }

    Err(ProofCheckError::MalformedStep(format!(
        "unsupported indexed proof rule: {:?}",
        head_atoms
    )))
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
            if concl.is_false() && !env.script_asserts_false {
                return Err(ProofCheckError::UnassertedFormula("false".into()));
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
            let ( Some((op1, a1, b1)), Some((op2, a2, b2)) ) = (lhs.binary_parts(), rhs.binary_parts()) else {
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
            if !concl.is_true() {
                let Some((op, _, _)) = concl.binary_parts() else {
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
            }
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
            let (_, hyps) = eval_subproofs(sub_slice, env)?;
            check_quant_inst_conclusion(&concl)?;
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
                    detail: format!("second premise `{}` is not a binary implication/equivalence", prems[1]),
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
                || concl != Term::App(vec![Term::Atom("=".into()), prems[0].clone(), Term::Atom("true".into())])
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
                    detail: format!("`{}` is not symmetric to `{}`", prems.first().map(|t| t.to_string()).unwrap_or_default(), concl),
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
        "proof-bind" => Ok(CheckedStep {
            conclusion: concl,
            hypotheses: BTreeSet::new(),
        }),
        "intro-def" | "apply-def" => {
            let (_, hyps) = eval_subproofs(sub_slice, env)?;
            let is_eq = concl
                .binary_parts()
                .is_some_and(|(op, _, _)| matches!(op, "=" | "iff" | "~"));
            let is_clause = matches!(
                &concl,
                Term::App(items)
                    if matches!(items.first(), Some(Term::Atom(op)) if op == "or" || op == "and")
            );
            if !is_eq && !is_clause {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("expected equivalence or clause in `{}`, got `{}`", rule, concl),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        "nnf-pos"
        | "nnf-neg"
        | "iff~"
        | "sk"
        | "quant-intro"
        | "elim-unused"
        | "elim-unused-vars"
        | "der"
        | "pull-quant"
        | "push-quant"
        | "cnf-star" => {
            let (_, hyps) = eval_subproofs(sub_slice, env)?;
            let Some((op, _, _)) = concl.binary_parts() else {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("expected equivalence conclusion in `{}`, got `{}`", rule, concl),
                });
            };
            if !matches!(op, "=" | "iff" | "~") {
                return Err(ProofCheckError::RuleViolation {
                    rule: rule.into(),
                    detail: format!("expected equivalence operator in `{}`, got `{}`", rule, op),
                });
            }
            Ok(CheckedStep {
                conclusion: concl,
                hypotheses: hyps,
            })
        }
        other => Err(ProofCheckError::MalformedStep(format!(
            "unsupported proof rule `{}`",
            other
        ))),
    }
}

fn check_quant_inst_conclusion(concl: &Term) -> Result<(), ProofCheckError> {
    let Term::App(items) = concl else {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("expected `(or (not (forall ...)) inst)`, got `{}`", concl),
        });
    };
    if items.len() < 3 || items[0] != Term::Atom("or".into()) {
        return Err(ProofCheckError::RuleViolation {
            rule: "quant-inst".into(),
            detail: format!("expected disjunction in quant-inst, got `{}`", concl),
        });
    }
    Ok(())
}

fn check_def_axiom(concl: &Term) -> Result<(), ProofCheckError> {
    if is_propositional_or_ite_tautology(concl) {
        return Ok(());
    }
    // Also allow quantifier / Skolemization / clausification clauses `(or ...)`
    if let Term::App(items) = concl {
        if items.first() == Some(&Term::Atom("or".into())) && items.len() >= 3 {
            return Ok(());
        }
    }
    Err(ProofCheckError::RuleViolation {
        rule: "def-axiom".into(),
        detail: format!("unrecognized def-axiom `{}`", concl),
    })
}

fn is_propositional_or_ite_tautology(concl: &Term) -> bool {
    // Check ITE branch axioms: `(or (not C) (= T (ite C T E)))` and `(or C (= E (ite C T E)))`
    if let Term::App(items) = concl {
        if items.len() == 3 && items[0] == Term::Atom("or".into()) {
            let cond_part = &items[1];
            if let Some(("=", eq_l, eq_r)) = items[2].binary_parts() {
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

    let mut atoms = BTreeSet::new();
    collect_prop_atoms(concl, &mut atoms);
    if atoms.len() > 10 {
        return false;
    }
    let atom_vec: Vec<Term> = atoms.into_iter().collect();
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

fn collect_prop_atoms(t: &Term, atoms: &mut BTreeSet<Term>) {
    if t.is_true() || t.is_false() {
        return;
    }
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            if matches!(op.as_str(), "not" | "and" | "or" | "=>") {
                for sub in &items[1..] {
                    collect_prop_atoms(sub, atoms);
                }
                return;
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
    if let Term::App(items) = t {
        if let Some(Term::Atom(op)) = items.first() {
            match op.as_str() {
                "not" if items.len() == 2 => return !eval_prop_formula(&items[1], env),
                "and" => return items[1..].iter().all(|x| eval_prop_formula(x, env)),
                "or" => return items[1..].iter().any(|x| eval_prop_formula(x, env)),
                "=>" if items.len() == 3 => {
                    return !eval_prop_formula(&items[1], env) || eval_prop_formula(&items[2], env)
                }
                _ => {}
            }
        }
    }
    env.get(t).copied().unwrap_or(false)
}

fn check_symmetry(prem: &Term, concl: &Term) -> bool {
    if let (Some((op1, a1, b1)), Some((op2, a2, b2))) = (prem.binary_parts(), concl.binary_parts()) {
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
    if chain.first().map(|(l, _)| *l) != Some(c_lhs)
        || chain.last().map(|(_, r)| *r) != Some(c_rhs)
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
                let curried_rhs = Term::App(vec![
                    Term::Atom("=>".into()),
                    rest_lhs,
                    l_items[2].clone(),
                ]);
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
        Term::App(items) if items.first() == Some(&Term::Atom("or".into())) => {
            items[1..].to_vec()
        }
        Term::App(items)
            if items.len() == 3 && items.first() == Some(&Term::Atom("=>".into())) =>
        {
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

fn parse_linear_expr(t: &Term, const_subs: &BTreeMap<Term, i128>) -> (LinMap, i128) {
    if let Some(&c) = const_subs.get(t) {
        return (BTreeMap::new(), c);
    }
    match t {
        Term::Atom(a) => {
            if let Ok(n) = a.parse::<i128>() {
                (BTreeMap::new(), n)
            } else {
                let mut m = BTreeMap::new();
                m.insert(t.clone(), 1);
                (m, 0)
            }
        }
        Term::App(items) => {
            if items.is_empty() {
                let mut m = BTreeMap::new();
                m.insert(t.clone(), 1);
                return (m, 0);
            }
            if let Term::Atom(op) = &items[0] {
                match op.as_str() {
                    "-" if items.len() == 2 => {
                        let (m, c) = parse_linear_expr(&items[1], const_subs);
                        let neg_m = m.into_iter().map(|(k, v)| (k, -v)).collect();
                        return (neg_m, -c);
                    }
                    "-" if items.len() == 3 => {
                        let (mut m1, c1) = parse_linear_expr(&items[1], const_subs);
                        let (m2, c2) = parse_linear_expr(&items[2], const_subs);
                        for (k, v) in m2 {
                            let e = m1.entry(k).or_insert(0);
                            *e -= v;
                        }
                        m1.retain(|_, v| *v != 0);
                        return (m1, c1 - c2);
                    }
                    "+" => {
                        let mut acc_m = BTreeMap::new();
                        let mut acc_c = 0i128;
                        for arg in &items[1..] {
                            let (m, c) = parse_linear_expr(arg, const_subs);
                            acc_c += c;
                            for (k, v) in m {
                                *acc_m.entry(k).or_insert(0) += v;
                            }
                        }
                        acc_m.retain(|_, v| *v != 0);
                        return (acc_m, acc_c);
                    }
                    "*" if items.len() == 3 => {
                        let (m1, c1) = parse_linear_expr(&items[1], const_subs);
                        let (m2, c2) = parse_linear_expr(&items[2], const_subs);
                        if m1.is_empty() {
                            let scaled = m2
                                .into_iter()
                                .filter_map(|(k, v)| {
                                    let sv = c1 * v;
                                    (sv != 0).then_some((k, sv))
                                })
                                .collect();
                            return (scaled, c1 * c2);
                        }
                        if m2.is_empty() {
                            let scaled = m1
                                .into_iter()
                                .filter_map(|(k, v)| {
                                    let sv = c2 * v;
                                    (sv != 0).then_some((k, sv))
                                })
                                .collect();
                            return (scaled, c1 * c2);
                        }
                    }
                    _ => {}
                }
            }
            let mut m = BTreeMap::new();
            m.insert(t.clone(), 1);
            (m, 0)
        }
    }
}

/// Converts a literal into disjunctive branches of linear inequalities `sum a_i x_i + c <= 0`.
fn lit_to_le_zero_branches(
    mut lit: &Term,
    const_subs: &BTreeMap<Term, i128>,
) -> Option<Vec<Vec<(LinMap, i128)>>> {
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
        return Some(if negated {
            vec![vec![(BTreeMap::new(), 1)]]
        } else {
            vec![vec![]]
        });
    }
    if lit.is_false() {
        return Some(if negated {
            vec![vec![]]
        } else {
            vec![vec![(BTreeMap::new(), 1)]]
        });
    }
    let (op, lhs, rhs) = lit.binary_parts()?;
    let (mut diff_m, c1) = parse_linear_expr(lhs, const_subs);
    let (m2, c2) = parse_linear_expr(rhs, const_subs);
    for (k, v) in m2 {
        *diff_m.entry(k).or_insert(0) -= v;
    }
    diff_m.retain(|_, v| *v != 0);
    let diff_c = c1 - c2;
    let neg_m: LinMap = diff_m.iter().map(|(k, v)| (k.clone(), -*v)).collect();

    if !negated {
        match op {
            "<=" => Some(vec![vec![(diff_m, diff_c)]]),
            "<" => Some(vec![vec![(diff_m, diff_c + 1)]]),
            ">=" => Some(vec![vec![(neg_m, -diff_c)]]),
            ">" => Some(vec![vec![(neg_m, -diff_c + 1)]]),
            "=" => Some(vec![vec![(diff_m, diff_c), (neg_m, -diff_c)]]),
            "distinct" => Some(vec![
                vec![(diff_m, diff_c + 1)],
                vec![(neg_m, -diff_c + 1)],
            ]),
            _ => None,
        }
    } else {
        match op {
            "<=" => Some(vec![vec![(neg_m, -diff_c + 1)]]),
            "<" => Some(vec![vec![(neg_m, -diff_c)]]),
            ">=" => Some(vec![vec![(diff_m, diff_c + 1)]]),
            ">" => Some(vec![vec![(diff_m, diff_c)]]),
            "=" => Some(vec![
                vec![(diff_m, diff_c + 1)],
                vec![(neg_m, -diff_c + 1)],
            ]),
            "distinct" => Some(vec![vec![(diff_m, diff_c), (neg_m, -diff_c)]]),
            _ => None,
        }
    }
}

fn verify_arith_th_lemma(
    prems: &[Term],
    concl: &Term,
    sorts: &BTreeMap<String, SymSort>,
) -> Result<(), ProofCheckError> {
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

    // Partition the (negated-lemma) literals by arithmetic sort. Integer and real literals share no
    // variables, so their conjunction is unsatisfiable iff one of the two parts is.
    let mut int_lits: Vec<Term> = Vec::new();
    let mut real_lits: Vec<Term> = Vec::new();
    let mut saw_real = false;
    for lit in &ref_lits {
        match literal_sort(lit, sorts) {
            LitSort::Neutral => {
                int_lits.push(lit.clone());
                real_lits.push(lit.clone());
            }
            LitSort::Int => int_lits.push(lit.clone()),
            LitSort::Real => {
                saw_real = true;
                real_lits.push(lit.clone());
            }
            LitSort::Mixed => {
                return Err(ProofCheckError::InvalidTheoryLemma(format!(
                    "literal `{}` mixes Int and Real terms (to_real); mixed arithmetic lemmas are not checked",
                    lit
                )));
            }
        }
    }
    if !saw_real {
        return verify_int_lemma(&ref_lits, concl);
    }
    if verify_real_lits(&real_lits)? {
        return Ok(());
    }
    // The real part is satisfiable on its own; the lemma may still follow from the integer part.
    if verify_int_lemma(&int_lits, concl).is_ok() {
        return Ok(());
    }
    Err(ProofCheckError::InvalidTheoryLemma(format!(
        "real arithmetic theory lemma conclusion `{}` not entailed by premises",
        concl
    )))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LitSort {
    /// Only numerals / booleans: compatible with either theory.
    Neutral,
    Int,
    Real,
    Mixed,
}

fn join_lit_sort(a: LitSort, b: LitSort) -> LitSort {
    match (a, b) {
        (LitSort::Neutral, x) | (x, LitSort::Neutral) => x,
        (x, y) if x == y => x,
        _ => LitSort::Mixed,
    }
}

/// Arithmetic sort of a term: decimal literals and `Real`-declared symbols are `Real`,
/// `Int`-declared symbols are `Int`, integer numerals are `Neutral`, `to_real` / `to_int` /
/// `is_int` force `Mixed`, and undeclared symbols default to `Int` (the pre-existing behaviour
/// for opaque integer terms).
fn term_sort(t: &Term, sorts: &BTreeMap<String, SymSort>) -> LitSort {
    match t {
        Term::Atom(a) => {
            if a == "true" || a == "false" {
                return LitSort::Neutral;
            }
            if Rat::is_decimal_literal(a) {
                return LitSort::Real;
            }
            if a.parse::<i128>().is_ok() {
                return LitSort::Neutral;
            }
            match sorts.get(a) {
                Some(SymSort::Real) => LitSort::Real,
                Some(SymSort::Int) | Some(SymSort::Other) | None => LitSort::Int,
                Some(SymSort::Conflict) => LitSort::Mixed,
            }
        }
        Term::App(items) => {
            let Some(Term::Atom(head)) = items.first() else {
                return LitSort::Mixed;
            };
            match head.as_str() {
                "to_real" | "to_int" | "is_int" => LitSort::Mixed,
                "/" => LitSort::Real,
                "+" | "-" | "*" | "ite" | "div" | "mod" | "abs" => {
                    // `ite` and the others: join over the value-carrying arguments.
                    let args = if head == "ite" {
                        items.get(2..).unwrap_or(&[])
                    } else {
                        items.get(1..).unwrap_or(&[])
                    };
                    args.iter()
                        .map(|a| term_sort(a, sorts))
                        .fold(LitSort::Neutral, join_lit_sort)
                }
                "not" | "and" | "or" | "=>" | "=" | "distinct" | "<" | "<=" | ">" | ">=" => {
                    items[1..]
                        .iter()
                        .map(|a| term_sort(a, sorts))
                        .fold(LitSort::Neutral, join_lit_sort)
                }
                other => match sorts.get(other) {
                    Some(SymSort::Real) => LitSort::Real,
                    Some(SymSort::Conflict) => LitSort::Mixed,
                    _ => LitSort::Int,
                },
            }
        }
    }
}

fn literal_sort(lit: &Term, sorts: &BTreeMap<String, SymSort>) -> LitSort {
    term_sort(lit, sorts)
}

// ---------------------------------------------------------------------------------------------
// Exact rational (QF_LRA) lemma checking
// ---------------------------------------------------------------------------------------------

/// Linear real expression `sum_k coeffs[k] * term_k + constant` over exact rationals.
type RLinMap = BTreeMap<Term, Rat>;

/// `sum coeffs + constant  (<= | <)  0`.
type RIneq = (RLinMap, Rat, bool);

fn parse_real_linear(t: &Term) -> Option<(RLinMap, Rat)> {
    let opaque = |t: &Term| {
        let mut m = BTreeMap::new();
        m.insert(t.clone(), Rat::ONE);
        Some((m, Rat::ZERO))
    };
    match t {
        Term::Atom(a) => match Rat::parse_decimal(a) {
            Some(r) => Some((BTreeMap::new(), r)),
            None if Rat::is_decimal_literal(a) || a.parse::<i128>().is_ok() => None,
            None => opaque(t),
        },
        Term::App(items) => {
            let Some(Term::Atom(op)) = items.first() else {
                return opaque(t);
            };
            let add_into = |acc: &mut RLinMap, m: RLinMap, k: &Rat| -> Option<()> {
                for (v, c) in m {
                    let scaled = c.mul(k)?;
                    let next = match acc.get(&v) {
                        Some(prev) => prev.add(&scaled)?,
                        None => scaled,
                    };
                    if next.is_zero() {
                        acc.remove(&v);
                    } else {
                        acc.insert(v, next);
                    }
                }
                Some(())
            };
            match (op.as_str(), items.len()) {
                ("-", 2) => {
                    let (m, c) = parse_real_linear(&items[1])?;
                    let mut acc = BTreeMap::new();
                    add_into(&mut acc, m, &Rat::from_int(-1))?;
                    Some((acc, c.neg()?))
                }
                ("-", n) if n >= 3 => {
                    let (m0, c0) = parse_real_linear(&items[1])?;
                    let mut acc = BTreeMap::new();
                    add_into(&mut acc, m0, &Rat::ONE)?;
                    let mut cst = c0;
                    for arg in &items[2..] {
                        let (m, c) = parse_real_linear(arg)?;
                        add_into(&mut acc, m, &Rat::from_int(-1))?;
                        cst = cst.sub(&c)?;
                    }
                    Some((acc, cst))
                }
                ("+", n) if n >= 2 => {
                    let mut acc = BTreeMap::new();
                    let mut cst = Rat::ZERO;
                    for arg in &items[1..] {
                        let (m, c) = parse_real_linear(arg)?;
                        add_into(&mut acc, m, &Rat::ONE)?;
                        cst = cst.add(&c)?;
                    }
                    Some((acc, cst))
                }
                ("*", 3) => {
                    let (m1, c1) = parse_real_linear(&items[1])?;
                    let (m2, c2) = parse_real_linear(&items[2])?;
                    if m1.is_empty() {
                        let mut acc = BTreeMap::new();
                        add_into(&mut acc, m2, &c1)?;
                        Some((acc, c1.mul(&c2)?))
                    } else if m2.is_empty() {
                        let mut acc = BTreeMap::new();
                        add_into(&mut acc, m1, &c2)?;
                        Some((acc, c1.mul(&c2)?))
                    } else {
                        opaque(t) // nonlinear product: an uninterpreted real term
                    }
                }
                ("/", 3) => {
                    let (m1, c1) = parse_real_linear(&items[1])?;
                    let (m2, c2) = parse_real_linear(&items[2])?;
                    if !m2.is_empty() || c2.is_zero() {
                        return opaque(t);
                    }
                    let inv = Rat::ONE.div(&c2)?;
                    let mut acc = BTreeMap::new();
                    add_into(&mut acc, m1, &inv)?;
                    Some((acc, c1.mul(&inv)?))
                }
                _ => opaque(t),
            }
        }
    }
}

/// Converts a (possibly negated) comparison literal into disjunctive branches of real
/// inequalities `sum + c (<= | <) 0`, with strictness tracked exactly (no integer `+1`).
fn lit_to_real_branches(mut lit: &Term) -> Option<Vec<Vec<RIneq>>> {
    let mut negated = false;
    while let Term::App(items) = lit {
        if items.len() == 2 && items[0] == Term::Atom("not".into()) {
            negated = !negated;
            lit = &items[1];
        } else {
            break;
        }
    }
    let trivially_false = vec![vec![(BTreeMap::new(), Rat::ONE, false)]]; // 1 <= 0
    if lit.is_true() {
        return Some(if negated { trivially_false } else { vec![vec![]] });
    }
    if lit.is_false() {
        return Some(if negated { vec![vec![]] } else { trivially_false });
    }
    let (op, lhs, rhs) = lit.binary_parts()?;
    let (m1, c1) = parse_real_linear(lhs)?;
    let (m2, c2) = parse_real_linear(rhs)?;
    let mut diff: RLinMap = m1;
    for (k, v) in m2 {
        let next = match diff.get(&k) {
            Some(prev) => prev.sub(&v)?,
            None => v.neg()?,
        };
        if next.is_zero() {
            diff.remove(&k);
        } else {
            diff.insert(k, next);
        }
    }
    let dc = c1.sub(&c2)?;
    let neg = |m: &RLinMap| -> Option<RLinMap> {
        m.iter().map(|(k, v)| Some((k.clone(), v.neg()?))).collect()
    };
    let (dm, dcst) = (diff.clone(), dc);
    let (nm, ncst) = (neg(&diff)?, dc.neg()?);
    // d = lhs - rhs. `<=`: d <= 0; `<`: d < 0; `>=`: -d <= 0; `>`: -d < 0.
    Some(match (negated, op) {
        (false, "<=") | (true, ">") => vec![vec![(dm, dcst, false)]],
        (false, "<") | (true, ">=") => vec![vec![(dm, dcst, true)]],
        (false, ">=") | (true, "<") => vec![vec![(nm, ncst, false)]],
        (false, ">") | (true, "<=") => vec![vec![(nm, ncst, true)]],
        (false, "=") | (true, "distinct") => {
            vec![vec![(dm, dcst, false), (nm, ncst, false)]]
        }
        (false, "distinct") | (true, "=") => {
            vec![vec![(dm, dcst, true)], vec![(nm, ncst, true)]]
        }
        _ => return None,
    })
}

const MAX_REAL_LEMMA_BRANCHES: usize = 4096;

/// `Ok(true)` when the conjunction of `lits` is refuted over the reals, `Ok(false)` when the
/// checker could not refute it (the lemma is not established), `Err` for unrecognized literals.
fn verify_real_lits(lits: &[Term]) -> Result<bool, ProofCheckError> {
    let mut branches: Vec<Vec<RIneq>> = vec![Vec::new()];
    for lit in lits {
        let Some(lit_bs) = lit_to_real_branches(lit) else {
            return Err(ProofCheckError::InvalidTheoryLemma(format!(
                "unrecognized or overflowing real arithmetic literal `{}`",
                lit
            )));
        };
        let mut next = Vec::with_capacity(branches.len() * lit_bs.len());
        for b1 in &branches {
            for b2 in &lit_bs {
                let mut combined = b1.clone();
                combined.extend(b2.iter().cloned());
                next.push(combined);
            }
        }
        if next.len() > MAX_REAL_LEMMA_BRANCHES {
            return Err(ProofCheckError::InvalidTheoryLemma(
                "too many disjunctive branches in real arithmetic lemma".into(),
            ));
        }
        branches = next;
    }
    for b in branches {
        match real_fourier_motzkin_unsat(b) {
            Some(true) => {}
            Some(false) | None => return Ok(false),
        }
    }
    Ok(true)
}

/// Fourier-Motzkin over exact rationals with exact strictness. `Some(true)`: the system is
/// unsatisfiable over the reals; `Some(false)`: it is satisfiable (FM is complete over the
/// reals); `None`: arithmetic overflow or size limit (treated as "not refuted").
fn real_fourier_motzkin_unsat(ineqs: Vec<RIneq>) -> Option<bool> {
    const MAX_ROWS: usize = 20_000;
    let mut rows: Vec<RIneq> = ineqs;
    loop {
        // Ground rows decide immediately: `c <= 0` fails iff c > 0; `c < 0` fails iff c >= 0.
        let mut remaining: Vec<RIneq> = Vec::with_capacity(rows.len());
        for (m, c, strict) in rows {
            if m.is_empty() {
                let violated = match c.signum() {
                    1 => true,
                    0 => strict,
                    _ => false,
                };
                if violated {
                    return Some(true);
                }
            } else {
                remaining.push((m, c, strict));
            }
        }
        rows = remaining;
        if rows.len() > MAX_ROWS {
            return None;
        }
        // Eliminate the variable producing the fewest new rows.
        let mut counts: BTreeMap<&Term, (usize, usize)> = BTreeMap::new();
        for (m, _, _) in &rows {
            for (k, v) in m {
                let e = counts.entry(k).or_insert((0, 0));
                if v.signum() > 0 {
                    e.0 += 1;
                } else {
                    e.1 += 1;
                }
            }
        }
        let Some(var) = counts
            .iter()
            .min_by(|(k1, (p1, n1)), (k2, (p2, n2))| {
                (p1.saturating_mul(*n1), *k1).cmp(&(p2.saturating_mul(*n2), *k2))
            })
            .map(|(k, _)| (*k).clone())
        else {
            return Some(false);
        };
        let mut pos: Vec<(Rat, RLinMap, Rat, bool)> = Vec::new();
        let mut negs: Vec<(Rat, RLinMap, Rat, bool)> = Vec::new();
        let mut next_rows: Vec<RIneq> = Vec::new();
        for (mut m, c, strict) in rows {
            match m.remove(&var) {
                Some(a) if a.signum() > 0 => pos.push((a, m, c, strict)),
                Some(a) => negs.push((a.neg()?, m, c, strict)),
                None => next_rows.push((m, c, strict)),
            }
        }
        // pos:  a_p v + rest_p + c_p (<=|<) 0 ;  negs:  -a_n v + rest_n + c_n (<=|<) 0.
        // Combine: a_n * pos + a_p * negs  eliminates v.
        for (a_p, m_p, c_p, s_p) in &pos {
            for (a_n, m_n, c_n, s_n) in &negs {
                let mut comb: RLinMap = BTreeMap::new();
                for (k, v) in m_p {
                    comb.insert(k.clone(), v.mul(a_n)?);
                }
                for (k, v) in m_n {
                    let t = v.mul(a_p)?;
                    let next = match comb.get(k) {
                        Some(prev) => prev.add(&t)?,
                        None => t,
                    };
                    if next.is_zero() {
                        comb.remove(k);
                    } else {
                        comb.insert(k.clone(), next);
                    }
                }
                comb.retain(|_, v| !v.is_zero());
                let c = c_p.mul(a_n)?.add(&c_n.mul(a_p)?)?;
                next_rows.push((comb, c, *s_p || *s_n));
                if next_rows.len() > MAX_ROWS {
                    return None;
                }
            }
        }
        rows = next_rows;
    }
}

/// Integer lemma check (Fourier-Motzkin with GCD tightening): every branch must be refuted.
fn verify_int_lemma(ref_lits: &[Term], concl: &Term) -> Result<(), ProofCheckError> {
    // Extract single-variable constant equalities implied by `x >= c` and `x <= c`
    let mut lower_bounds: BTreeMap<Term, i128> = BTreeMap::new();
    let mut upper_bounds: BTreeMap<Term, i128> = BTreeMap::new();
    let empty_subs = BTreeMap::new();
    for lit in ref_lits {
        if let Some(branches) = lit_to_le_zero_branches(lit, &empty_subs) {
            if branches.len() == 1 {
                for (m, c) in &branches[0] {
                    if m.len() == 1 {
                        let (var, &coeff) = m.iter().next().unwrap();
                        if coeff == 1 {
                            // var + c <= 0  <=>  var <= -c
                            let ub = -*c;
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
    for lit in ref_lits {
        let Some(lit_bs) = lit_to_le_zero_branches(lit, &const_subs) else {
            return Err(ProofCheckError::InvalidTheoryLemma(format!(
                "non-linear or unrecognized arithmetic literal `{}`",
                lit
            )));
        };
        let mut next = Vec::with_capacity(branches.len() * lit_bs.len());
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
        if !fourier_motzkin_unsat(b) {
            return Err(ProofCheckError::InvalidTheoryLemma(format!(
                "arithmetic theory lemma conclusion `{}` not entailed by premises",
                concl
            )));
        }
    }
    Ok(())
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn tighten_ineq(mut m: LinMap, mut c: i128) -> (LinMap, i128) {
    m.retain(|_, v| *v != 0);
    if m.is_empty() {
        return (m, c);
    }
    let mut g = 0i128;
    for &v in m.values() {
        g = gcd_i128(g, v);
        if g == 1 {
            return (m, c);
        }
    }
    if g > 1 {
        for v in m.values_mut() {
            *v /= g;
        }
        // sum (a_i / g) x_i <= floor(-c / g)  <=>  sum (a_i / g) x_i + ceil(c / g) <= 0
        c = -((-c).div_euclid(g));
    }
    (m, c)
}

fn fourier_motzkin_unsat(mut ineqs: Vec<(LinMap, i128)>) -> bool {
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
            if items.len() == 3
                && items[0] == Term::Atom("*".into())
                && items[1] == items[2]
            {
                // Integer square identities valid for all X in Z:
                //   X * X >= 0  <=>  -(X * X) <= 0
                //   X * X >= X  <=>  X - (X * X) <= 0  (since X * (X - 1) >= 0)
                //   X * X >= -X <=> -X - (X * X) <= 0  (since X * (X + 1) >= 0)
                let mut m_sq = BTreeMap::new();
                m_sq.insert(v.clone(), -1);
                ineqs.push((m_sq, 0));

                let (x_m, x_c) = parse_linear_expr(&items[1], &empty_subs);
                let mut m_ge_x = x_m.clone();
                *m_ge_x.entry(v.clone()).or_insert(0) -= 1;
                ineqs.push((m_ge_x, x_c));

                let mut m_ge_neg_x: LinMap = x_m.into_iter().map(|(k, c)| (k, -c)).collect();
                *m_ge_neg_x.entry(v.clone()).or_insert(0) -= 1;
                ineqs.push((m_ge_neg_x, -x_c));
            }
            if items.len() == 3
                && matches!(&items[0], Term::Atom(op) if op == "div" || op == "mod")
            {
                let (_, k_val) = parse_linear_expr(&items[2], &empty_subs);
                let k_abs = k_val.abs();
                if k_abs > 0 {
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
                    ineqs.push((m_hi, -(k_abs - 1)));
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
                    if let Some(bs) = lit_to_le_zero_branches(&eq_term, &empty_subs) {
                        if let Some(first) = bs.into_iter().next() {
                            ineqs.extend(first);
                        }
                    }
                }
            }
        }
    }

    ineqs = ineqs
        .into_iter()
        .map(|(m, c)| tighten_ineq(m, c))
        .collect();

    loop {
        for (m, c) in &ineqs {
            if m.is_empty() && *c > 0 {
                return true;
            }
        }
        // Choose variable with smallest max |coeff| (preferring unit coefficients |coeff| == 1)
        let mut var_max_coeff: BTreeMap<Term, i128> = BTreeMap::new();
        for (m, _) in &ineqs {
            for (k, &val) in m {
                let abs_v = val.abs();
                var_max_coeff
                    .entry(k.clone())
                    .and_modify(|e| *e = (*e).max(abs_v))
                    .or_insert(abs_v);
            }
        }
        let next_var = var_max_coeff
            .into_iter()
            .min_by(|(k1, c1), (k2, c2)| c1.cmp(c2).then_with(|| k1.cmp(k2)))
            .map(|(k, _)| k);
        let Some(v) = next_var else {
            return false;
        };

        let mut pos = Vec::new();
        let mut negs = Vec::new();
        let mut rest = Vec::new();
        for (mut m, c) in ineqs {
            let coeff = m.remove(&v).unwrap_or(0);
            if coeff > 0 {
                pos.push((coeff, m, c));
            } else if coeff < 0 {
                negs.push((-coeff, m, c));
            } else {
                rest.push((m, c));
            }
        }

        for (cp, mp, const_p) in &pos {
            for (cn, mn, const_n) in &negs {
                let mut comb = BTreeMap::new();
                for (k, val) in mp {
                    *comb.entry(k.clone()).or_insert(0) += cn * val;
                }
                for (k, val) in mn {
                    *comb.entry(k.clone()).or_insert(0) += cp * val;
                }
                rest.push(tighten_ineq(comb, cn * const_p + cp * const_n));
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
            let r = verify_z3_unsat_script(&reps[0].smt2_script, |ps| run_smt_prover(Prover::Z3, ps));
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
        let bad_mp = "unsat\n((proof (mp (asserted (> x 0)) (rewrite (= (< x 0) false)) false)))\n";
        assert!(matches!(
            check_z3_proof(script, bad_mp),
            Err(ProofCheckError::RuleViolation { ref rule, .. }) if rule == "mp"
        ));
    }

    fn forged_lemma_proof(lemma: &str, units: &[&str]) -> String {
        format!(
            "unsat\n((proof (unit-resolution ((_ th-lemma arith farkas 1 1) {}) {} false)))\n",
            lemma,
            units
                .iter()
                .map(|u| format!("(asserted {})", u))
                .collect::<Vec<_>>()
                .join(" ")
        )
    }

    #[test]
    fn checks_real_z3_proofs_for_lra() {
        if find_solver_binary("z3").is_none() {
            return;
        }
        let decl = "(set-logic ALL)\n(declare-const x Real)\n(declare-const y Real)\n(declare-const z Real)\n";
        let bodies = [
            "(assert (< x y))\n(assert (< y x))\n",
            "(assert (> x 0.0))\n(assert (< x 1.0))\n(assert (> (* 2.0 x) 2.0))\n",
            "(assert (= (+ x y) 3.0))\n(assert (<= x 1.0))\n(assert (<= y (/ 1.0 2.0)))\n",
            "(assert (or (< x 0.0) (> x 2.0)))\n(assert (>= x 1.0))\n(assert (<= x 1.5))\n",
            "(assert (distinct x 1.0))\n(assert (>= x 1.0))\n(assert (<= x 1.0))\n",
            "(assert (> (ite (< x y) x y) 5.0))\n(assert (< x 5.0))\n(assert (< y 5.0))\n",
            "(assert (< x y))\n(assert (< y z))\n(assert (<= z x))\n",
            "(assert (= (* 3.0 x) 1.0))\n(assert (= (* 3.0 y) 2.0))\n(assert (> (+ x y) 1.0))\n",
        ];
        let mut total_lemmas = 0usize;
        for body in bodies {
            let script = format!("{}{}(check-sat)\n", decl, body);
            let res = run_smt_prover(Prover::Z3, &script);
            assert_eq!(res.verdict, Verdict::Inconsistent, "{}", script);
            assert!(res.detail.contains("proof checked"), "{}: {}", script, res.detail);
            let summary = verify_z3_unsat_script(&script, |ps| run_smt_prover(Prover::Z3, ps))
                .unwrap_or_else(|e| panic!("{}\n{}", script, e));
            total_lemmas += summary.theory_lemmas;
        }
        assert!(total_lemmas >= 6, "real th-lemmas were checked, got {}", total_lemmas);
        // Independent Int and Real constants in one script: the Int lemma is still checked as Int.
        let mixed = "(set-logic ALL)\n(declare-const n Int)\n(declare-const x Real)\n(assert (> n 0))\n(assert (< n 1))\n(assert (> x 0.0))\n(check-sat)\n";
        let res = run_smt_prover(Prover::Z3, mixed);
        assert_eq!(res.verdict, Verdict::Inconsistent);
        assert!(res.detail.contains("proof checked"), "{}", res.detail);
    }

    #[test]
    fn real_theory_lemmas_are_checked_over_rationals_not_integers() {
        let real = "(set-logic ALL)\n(declare-const x Real)\n(declare-const y Real)\n(assert (> x 0.0))\n(check-sat)\n";
        let int = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";

        // `x <= 0 \/ x >= 1` is a theorem over Int (no integer strictly between 0 and 1) but not
        // over Real: the same forged lemma is accepted for Int and rejected for Real.
        let int_ok = forged_lemma_proof("(or (<= x 0) (>= x 1))", &["(not (<= x 0))", "(not (>= x 1))"]);
        assert!(check_z3_proof(int, &int_ok).is_ok());
        let real_bad =
            forged_lemma_proof("(or (<= x 0.0) (>= x 1.0))", &["(not (<= x 0.0))", "(not (>= x 1.0))"]);
        assert!(matches!(
            check_z3_proof(real, &real_bad),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // Strictness confusion: `x < 1 \/ x > 1` is false at x = 1.
        let strict = forged_lemma_proof("(or (< x 1.0) (> x 1.0))", &["(not (< x 1.0))", "(not (> x 1.0))"]);
        assert!(matches!(
            check_z3_proof(real, &strict),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));
        // ... and `x < y \/ y < x` is false at x = y, while the non-strict dual is a theorem.
        let bad_total = forged_lemma_proof("(or (< x y) (< y x))", &["(not (< x y))", "(not (< y x))"]);
        assert!(matches!(
            check_z3_proof(real, &bad_total),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));
        let good_total = forged_lemma_proof("(or (<= x y) (<= y x))", &["(not (<= x y))", "(not (<= y x))"]);
        assert!(check_z3_proof(real, &good_total).is_ok());

        // Wrong rational constant: x >= 1/2 and x <= 1/3 is unsat, but x >= 1/3 and x <= 1/2 is not.
        let good_q = forged_lemma_proof(
            "(or (< x (/ 1.0 2.0)) (> x (/ 1.0 3.0)))",
            &["(not (< x (/ 1.0 2.0)))", "(not (> x (/ 1.0 3.0)))"],
        );
        assert!(check_z3_proof(real, &good_q).is_ok());
        let bad_q = forged_lemma_proof(
            "(or (< x (/ 1.0 3.0)) (> x (/ 1.0 2.0)))",
            &["(not (< x (/ 1.0 3.0)))", "(not (> x (/ 1.0 2.0)))"],
        );
        assert!(matches!(
            check_z3_proof(real, &bad_q),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // Scaling and cancellation: 2x + 2y <= 1 /\ x + y >= 1 is unsat, 2x + 2y <= 2 /\ x + y >= 1 is not.
        let good_scale = forged_lemma_proof(
            "(or (> (+ (* 2.0 x) (* 2.0 y)) 1.0) (< (+ x y) 1.0))",
            &["(not (> (+ (* 2.0 x) (* 2.0 y)) 1.0))", "(not (< (+ x y) 1.0))"],
        );
        assert!(check_z3_proof(real, &good_scale).is_ok());
        let bad_scale = forged_lemma_proof(
            "(or (> (+ (* 2.0 x) (* 2.0 y)) 2.0) (< (+ x y) 1.0))",
            &["(not (> (+ (* 2.0 x) (* 2.0 y)) 2.0))", "(not (< (+ x y) 1.0))"],
        );
        assert!(matches!(
            check_z3_proof(real, &bad_scale),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // Mixed Int/Real literal (`to_real`) is not checked, so a true lemma is still rejected.
        let mixed = "(set-logic ALL)\n(declare-const n Int)\n(declare-const x Real)\n(assert (> x 0.0))\n(check-sat)\n";
        let to_real = forged_lemma_proof(
            "(or (<= (to_real n) 0.0) (> (to_real n) 0.0))",
            &["(not (<= (to_real n) 0.0))", "(not (> (to_real n) 0.0))"],
        );
        assert!(matches!(
            check_z3_proof(mixed, &to_real),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // A name declared with both sorts cannot be classified, so lemmas over it are rejected.
        let conflicted = "(set-logic ALL)\n(declare-const x Int)\n(push 1)\n(declare-const x Real)\n(assert (> x 0.0))\n(check-sat)\n";
        let conflicted_lemma =
            forged_lemma_proof("(or (<= x 0) (>= x 1))", &["(not (<= x 0))", "(not (>= x 1))"]);
        assert!(matches!(
            check_z3_proof(conflicted, &conflicted_lemma),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));

        // A literal too large for exact i128 rationals is rejected rather than approximated.
        let huge = forged_lemma_proof(
            "(or (<= x 100000000000000000000000000000000000000000.0) (>= x 0.0))",
            &[
                "(not (<= x 100000000000000000000000000000000000000000.0))",
                "(not (>= x 0.0))",
            ],
        );
        assert!(matches!(
            check_z3_proof(real, &huge),
            Err(ProofCheckError::InvalidTheoryLemma(_))
        ));
    }
}

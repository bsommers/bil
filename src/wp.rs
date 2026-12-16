use crate::ast::*;
use crate::eval::{Interpreter, Value};
pub use crate::expr_utils::{extract_int_constants, format_expr_concise, free_vars, subst_expr};
use crate::ontology::OntologyRegistry;
use crate::smt::{
    attach_model, emit_vc_smt2_header_with_ufs, emit_vc_smt2_with_context, evaluate_vc_agreement,
    map_type_to_smt_opt, parse_smt_model, parse_smt_model_map,
    run_smt_incremental_batch_with_prover, run_smt_prover, sanitize_smt_ident,
    vc_to_smt_with_context, AgreementOutcome, Prover, ProverResult, Verdict,
};
use crate::types::{Type, TypeEnv};
use crate::unfold::{
    collect_pure_determinism_vcs, expr_calls_fn, expr_contains_call, UfDecl, UnfoldContext,
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Status {
    Proved { by: String },
    Refuted { counterexample: String },
    /// `samples` assignments were evaluated out of a space of `space` (equal when exhaustive).
    BoundedOnly { samples: usize, space: usize },
    Unknown { reason: String },
}

impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Status::Proved { by } => write!(f, "PROVED (by {})", by),
            Status::Refuted { .. } => write!(f, "REFUTED"),
            Status::BoundedOnly { samples, space } if space > samples => {
                write!(f, "BOUNDED ({} of {} samples)", samples, space)
            }
            Status::BoundedOnly { samples, .. } => write!(f, "BOUNDED ({} samples)", samples),
            Status::Unknown { reason } => write!(f, "UNKNOWN ({})", reason),
        }
    }
}

pub fn decide_status(
    bounded_ce: Option<String>,
    samples: usize,
    smt: Option<&ProverResult>,
) -> Status {
    decide_status_sampled(bounded_ce, Samples { evaluated: samples, space: samples }, smt)
}

/// [`decide_status`] for a bounded check that may have sampled only part of its space.
pub fn decide_status_sampled(
    bounded_ce: Option<String>,
    samples: Samples,
    smt: Option<&ProverResult>,
) -> Status {
    let Samples { evaluated, space } = samples;
    if let Some(ce) = bounded_ce {
        return Status::Refuted { counterexample: ce };
    }
    match smt.map(|r| (&r.verdict, r.prover.as_str(), r.stdout.as_str(), r.detail.as_str())) {
        Some((Verdict::Inconsistent, prover, _, _)) => Status::Proved {
            by: prover.to_string(),
        },
        Some((Verdict::Consistent, _, stdout, _)) => Status::Refuted {
            counterexample: parse_smt_model(stdout)
                .unwrap_or_else(|| format!("SMT model: {}", stdout.trim())),
        },
        Some((Verdict::Skipped, _, _, _)) | Some((Verdict::Unknown, _, _, _)) | None
            if evaluated > 0 =>
        {
            Status::BoundedOnly {
                samples: evaluated,
                space,
            }
        }
        Some((_, _, _, detail)) => Status::Unknown {
            reason: detail.to_string(),
        },
        None => Status::Unknown {
            reason: "no solver and no samples".into(),
        },
    }
}

#[derive(Debug, Clone, PartialEq, Serialize)]
pub enum ObligationKind {
    IfFiGuardTotality,
    IfFiBranchPostcondition(usize),
    DoOdInitialization,
    DoOdPreservation(usize),
    DoOdVariantNonNegative(usize),
    DoOdVariantDecrease(usize),
    DoOdExitPostcondition,
    FunctionContract,
    RefinementPrecondition(String),
    RefinementPostcondition(String),
    ProofLemma,
    /// `--int64`: no `i64` operation of the function overflows or divides by zero.
    Int64Overflow,
}

impl fmt::Display for ObligationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ObligationKind::Int64Overflow => write!(f, "i64 Overflow Safety"),
            ObligationKind::IfFiGuardTotality => write!(f, "if..fi Guard Totality (BB = ∨ Gi)"),
            ObligationKind::IfFiBranchPostcondition(i) => {
                write!(f, "if..fi Branch #{} Postcondition (G{} => wp(S{}, Q))", i + 1, i + 1, i + 1)
            }
            ObligationKind::DoOdInitialization => {
                write!(f, "do..od Invariant Initialization (Pre => I)")
            }
            ObligationKind::DoOdPreservation(i) => {
                write!(f, "do..od Invariant Preservation Branch #{} (I ∧ G{} => wp(S{}, I))", i + 1, i + 1, i + 1)
            }
            ObligationKind::DoOdVariantNonNegative(i) => {
                write!(f, "do..od Variant Non-Negativity Branch #{} (I ∧ G{} => V >= 0)", i + 1, i + 1)
            }
            ObligationKind::DoOdVariantDecrease(i) => {
                write!(f, "do..od Variant Strict Decrease Branch #{} (I ∧ G{} => wp(S{}, V < V0))", i + 1, i + 1, i + 1)
            }
            ObligationKind::DoOdExitPostcondition => {
                write!(f, "do..od Exit Correctness (I ∧ ¬BB => Post)")
            }
            ObligationKind::FunctionContract => {
                write!(f, "Function Contract (Pre => wp(Body, Post))")
            }
            ObligationKind::RefinementPrecondition(spec) => {
                write!(f, "Refinement Weakened Precondition (Pre_{} => Pre_impl)", spec)
            }
            ObligationKind::RefinementPostcondition(spec) => {
                write!(f, "Refinement Strengthened Postcondition (Post_impl => Post_{})", spec)
            }
            ObligationKind::ProofLemma => {
                write!(f, "Verus Ghost Proof Lemma ((Requires ∧ Body) => Ensures)")
            }
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ProofObligation {
    pub fn_name: String,
    pub kind: ObligationKind,
    pub formula_desc: String,
    pub status: Status,
    pub verified: bool,
    pub counterexample: Option<String>,
    pub smt_prover: Option<String>,
    pub smt_verdict: Option<Verdict>,
    pub agreement: Option<AgreementOutcome>,
    pub smt2_script: Option<String>,
}

/// Peels top-level `let x = v in body` bindings by substituting `x := v` into `body`,
/// allowing structural GCL obligations (`if..fi`, `do..od`) inside `let` bindings to be verified.
/// Stops if `x` is unused in `body` or `v` contains a call (so call-site `requires`/termination
/// checks on `v` are never dropped or pushed past branch guards).
fn peel_let_bindings(expr: &Expr) -> Expr {
    match expr {
        Expr::LetIn { name, value, body } => {
            if !free_vars(body).contains(name) || expr_contains_call(value) {
                return expr.clone();
            }
            let mut map = BTreeMap::new();
            map.insert(name.clone(), (**value).clone());
            let substituted = subst_expr(body, &map);
            peel_let_bindings(&substituted)
        }
        other => other.clone(),
    }
}

fn conj(a: Expr, b: Expr) -> Expr {
    if a == Expr::Bool(true) {
        return b;
    }
    if b == Expr::Bool(true) {
        return a;
    }
    Expr::Binary {
        op: BinOp::And,
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn disj(a: Expr, b: Expr) -> Expr {
    if a == Expr::Bool(false) {
        return b;
    }
    if b == Expr::Bool(false) {
        return a;
    }
    Expr::Binary {
        op: BinOp::Or,
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn implies(a: Expr, b: Expr) -> Expr {
    if a == Expr::Bool(false) || b == Expr::Bool(true) {
        return Expr::Bool(true);
    }
    Expr::Binary {
        op: BinOp::Implies,
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn not(a: Expr) -> Expr {
    Expr::Unary {
        op: UnaryOp::Not,
        expr: Box::new(a),
    }
}

/// Computes `wp(branch_body, post)` under Dijkstra's predicate transformer calculus
fn wp_branch_body(body: &GclBody, post: &Expr, default_var: Option<&str>) -> Expr {
    match body {
        GclBody::Skip => post.clone(),
        GclBody::Abort => Expr::Bool(false),
        GclBody::Updates(ups) => {
            let mut map = BTreeMap::new();
            for (v, e) in ups {
                map.insert(v.clone(), e.clone());
            }
            subst_expr(post, &map)
        }
        GclBody::Expr(e) => {
            let mut map = BTreeMap::new();
            if let Some(dv) = default_var {
                map.insert(dv.to_string(), e.clone());
            }
            map.insert("result".to_string(), e.clone());
            subst_expr(post, &map)
        }
    }
}

fn parse_smt_sexpr_real(sexpr: &crate::smt::SExpr) -> Option<crate::rational::Rat> {
    use crate::rational::Rat as SmtRat;
    use crate::smt::SExpr;
    match sexpr {
        SExpr::Atom(a) => SmtRat::parse_decimal(a),
        SExpr::List(items) => match items.as_slice() {
            [SExpr::Atom(op), x] if op == "-" => parse_smt_sexpr_real(x)?.neg(),
            [SExpr::Atom(op), a, b] if op == "/" => {
                let n = parse_smt_sexpr_real(a)?;
                let d = parse_smt_sexpr_real(b)?;
                n.div(&d)
            }
            _ => None,
        },
    }
}

fn parse_smt_real_to_rat(raw: &str) -> Option<crate::rat::Rat> {
    use crate::rational::Rat as SmtRat;
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }
    let smt_rat = if s.starts_with('(') {
        let forms = crate::smt::parse_sexprs(s)?;
        if forms.len() != 1 {
            return None;
        }
        parse_smt_sexpr_real(&forms[0])?
    } else if let Some(r) = SmtRat::parse_decimal(s) {
        r
    } else if let Some((num, den)) = s.split_once('/') {
        let n = SmtRat::parse_decimal(num.trim())?;
        let d = SmtRat::parse_decimal(den.trim())?;
        n.div(&d)?
    } else {
        let rest = s.strip_prefix('-')?;
        let r = parse_smt_real_to_rat(rest)?;
        return r
            .num
            .checked_neg()
            .and_then(|neg| crate::rat::Rat::new(neg, r.den).ok());
    };
    crate::rat::Rat::new(smt_rat.numer(), smt_rat.denom()).ok()
}

fn parse_smt_value_for_type(raw: &str, ty: &TypeExpr, program: &Program) -> Option<Value> {
    match ty {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Integer" => raw.parse::<i64>().ok().map(Value::Int),
            "Bool" | "Boolean" => match raw {
                "true" => Some(Value::Bool(true)),
                "false" => Some(Value::Bool(false)),
                _ => None,
            },
            "String" | "Str" => {
                let s = raw.strip_prefix('"')?.strip_suffix('"')?;
                Some(Value::Str(s.replace("\"\"", "\"")))
            }
            "Float" | "Double" => {
                if let Some((num, den)) = raw.split_once('/') {
                    let n: f64 = num.parse().ok()?;
                    let d: f64 = den.parse().ok()?;
                    (d != 0.0).then_some(Value::Float(n / d))
                } else {
                    raw.parse::<f64>().ok().map(Value::Float)
                }
            }
            "Rat" => parse_smt_real_to_rat(raw).map(Value::Rat),
            other => {
                let idx = raw.parse::<usize>().ok()?;
                for item in &program.items {
                    if let Item::TypeDecl(adt) = item {
                        if adt.name == other && adt.variants.iter().all(|v| v.payload.is_empty()) {
                            let v = adt.variants.get(idx)?;
                            return Some(Value::AdtVariant {
                                variant: v.name.clone(),
                                fields: Vec::new(),
                            });
                        }
                    }
                }
                None
            }
        },
        _ => None,
    }
}

/// When a VC encodes recursive pure functions as SMT UFs with finite one-step defining axioms,
/// `unsat` is sound (`PROVED`), whereas `sat` may be a spurious countermodel where the UF took
/// arbitrary values past one unfolding step. Validate `sat` models against the real interpreter
/// before accepting them as `REFUTED`.
fn filter_spurious_uf_model(
    program: &Program,
    ontology: &OntologyRegistry,
    params: &[Param],
    vc: &Expr,
    uses_uf: bool,
    mut smt_res: ProverResult,
) -> ProverResult {
    if !uses_uf || smt_res.verdict != Verdict::Consistent {
        return smt_res;
    }
    let model_map = parse_smt_model_map(&smt_res.stdout);
    let mut env = BTreeMap::new();
    for p in params {
        let smt_name = sanitize_smt_ident(&p.name);
        let Some(raw) = model_map.get(&smt_name).or_else(|| model_map.get(&p.name)) else {
            smt_res.verdict = Verdict::Unknown;
            smt_res.detail = "SMT countermodel incomplete under finite recursive unfolding".into();
            return smt_res;
        };
        let Some(val) = parse_smt_value_for_type(raw, &p.ty, program) else {
            smt_res.verdict = Verdict::Unknown;
            smt_res.detail =
                "SMT countermodel non-concrete under finite recursive unfolding".into();
            return smt_res;
        };
        env.insert(p.name.clone(), val);
    }
    let mut interp = bounded_interpreter(program, ontology);
    match interp.eval_expr(vc, &env) {
        Ok(Value::Bool(false)) => smt_res,
        Err(e) if !e.message.starts_with(crate::eval::CALL_DEPTH_EXCEEDED) => smt_res,
        _ => {
            smt_res.verdict = Verdict::Unknown;
            smt_res.detail =
                "SMT countermodel was spurious under finite recursive unfolding".into();
            smt_res
        }
    }
}

fn type_to_type_expr(ty: &Type) -> Option<TypeExpr> {
    match ty {
        Type::Int => Some(TypeExpr::Named("Int".into())),
        Type::Float => Some(TypeExpr::Named("Float".into())),
        Type::Rat => Some(TypeExpr::Named("Rat".into())),
        Type::Bool => Some(TypeExpr::Named("Bool".into())),
        Type::Str => Some(TypeExpr::Named("String".into())),
        Type::Unit => Some(TypeExpr::Named("Unit".into())),
        Type::Concept(c) => Some(TypeExpr::Named(c.clone())),
        Type::Adt(a) => Some(TypeExpr::Named(a.clone())),
        Type::List(inner) => Some(TypeExpr::List(Box::new(type_to_type_expr(inner)?))),
        Type::Map(k, v) => Some(TypeExpr::Map(
            Box::new(type_to_type_expr(k)?),
            Box::new(type_to_type_expr(v)?),
        )),
        Type::Fn(args, ret) => {
            let mut rargs = Vec::with_capacity(args.len());
            for a in args {
                rargs.push(type_to_type_expr(a)?);
            }
            Some(TypeExpr::Fn(rargs, Box::new(type_to_type_expr(ret)?)))
        }
        Type::Var(_) => None,
    }
}

/// Infers `do..od` state variable types for arbitrary initializer expressions using `TypeEnv`.
fn infer_do_od_state_params(
    type_env: &mut TypeEnv,
    f: &FnDecl,
    inits: &[(String, Expr)],
    invariant: Option<&Expr>,
    branches: &[GuardedBranch],
) -> Vec<Param> {
    let mut local = type_env.bindings.clone();
    for p in &f.params {
        if let Ok(pt) = type_env.resolve_type_expr(&p.ty, f.span) {
            local.insert(p.name.clone(), pt);
        }
    }
    let mut inferred = Vec::with_capacity(inits.len());
    for (vname, iexpr) in inits {
        let it = type_env
            .infer_expr(iexpr, &mut local, f.span)
            .unwrap_or_else(|_| {
                f.params
                    .iter()
                    .find(|p| Expr::Var(p.name.clone()) == *iexpr)
                    .and_then(|p| type_env.resolve_type_expr(&p.ty, f.span).ok())
                    .unwrap_or(Type::Int)
            });
        local.insert(vname.clone(), it.clone());
        inferred.push((vname.clone(), it));
    }
    // Unify any remaining type variables (e.g., empty list `[]`) against invariant, guards, and updates.
    if let Some(inv_e) = invariant {
        let _ = type_env.infer_expr(inv_e, &mut local, f.span);
    }
    for br in branches {
        let _ = type_env.infer_expr(&br.guard, &mut local, f.span);
        if let GclBody::Updates(ups) = &br.body {
            for (v, ue) in ups {
                if let (Some(vt), Ok(ut)) = (
                    local.get(v).cloned(),
                    type_env.infer_expr(ue, &mut local, f.span),
                ) {
                    let _ = type_env.unify(&ut, &vt, f.span);
                }
            }
        }
    }
    inferred
        .into_iter()
        .map(|(name, ty)| {
            let resolved = type_env.apply(&ty);
            let texpr = type_to_type_expr(&resolved)
                .unwrap_or_else(|| TypeExpr::Named("Int".into()));
            Param { name, ty: texpr }
        })
        .collect()
}

/// Returns `true` if `f` is a verified terminating, pure, deterministic recursive function whose
/// SMT UF declaration + one-step defining axiom can be soundly used in downstream VCs.
fn qualify_verified_recursive_fn(
    program: &Program,
    ontology: &OntologyRegistry,
    f: &FnDecl,
    fn_obs: &[ProofObligation],
    verified_recursive_fns: &BTreeSet<String>,
    proved_lemmas: &[ProofDecl],
    prover: Option<Prover>,
) -> bool {
    let Some(p) = prover else {
        return false;
    };
    if f.variant.is_none() || !expr_calls_fn(&f.body, &f.name) {
        return false;
    }
    if fn_obs.is_empty() || !fn_obs.iter().all(|o| matches!(o.status, Status::Proved { .. })) {
        return false;
    }
    if f.params
        .iter()
        .any(|param| map_type_to_smt_opt(&param.ty, ontology, program).is_none())
        || map_type_to_smt_opt(&f.ret_ty, ontology, program).is_none()
    {
        return false;
    }
    let Some(det_vcs) = collect_pure_determinism_vcs(f, verified_recursive_fns) else {
        return false;
    };

    // Prove every totality & pairwise-disjointness VC for all `if..fi` blocks in `f.body`.
    if !det_vcs.is_empty() {
        let det_ctx = UnfoldContext {
            enclosing_fn: None,
            recursive_ufs: verified_recursive_fns,
        };
        let mut all_ufs: Vec<UfDecl> = Vec::new();
        let mut seen_ufs = BTreeSet::new();
        let mut refutations = Vec::with_capacity(det_vcs.len());
        for vc in &det_vcs {
            let Some((smt_expr, ufs)) =
                vc_to_smt_with_context(program, ontology, &f.params, vc, &det_ctx)
            else {
                return false;
            };
            for uf in ufs {
                if seen_ufs.insert(uf.name.clone()) {
                    all_ufs.push(uf);
                }
            }
            refutations.push(format!("(not {})", smt_expr));
        }
        let Some(header) = emit_vc_smt2_header_with_ufs(
            program,
            ontology,
            &f.params,
            false,
            proved_lemmas,
            &all_ufs,
            Some(&refutations),
        ) else {
            return false;
        };
        if refutations.len() == 1 {
            let script = format!("{}(assert {})\n(check-sat)\n", header, refutations[0]);
            if run_smt_prover(p, &script).verdict != Verdict::Inconsistent {
                return false;
            }
        } else {
            let all_proved = match run_smt_incremental_batch_with_prover(p, &header, &refutations)
            {
                Some((_, verdicts)) => verdicts.iter().all(|&v| v == Verdict::Inconsistent),
                None => refutations.iter().all(|r| {
                    let script = format!("{}(assert {})\n(check-sat)\n", header, r);
                    run_smt_prover(p, &script).verdict == Verdict::Inconsistent
                }),
            };
            if !all_proved {
                return false;
            }
        }
    }

    // Smoke-check that `f`'s one-step defining axiom encodes cleanly to SMT.
    let mut test_ufs = verified_recursive_fns.clone();
    test_ufs.insert(f.name.clone());
    let test_ctx = UnfoldContext {
        enclosing_fn: None,
        recursive_ufs: &test_ufs,
    };
    let sample_call = Expr::Call {
        func: f.name.clone(),
        args: f.params.iter().map(|pm| Expr::Var(pm.name.clone())).collect(),
    };
    let probe_vc = Expr::Binary {
        op: BinOp::Eq,
        left: Box::new(sample_call.clone()),
        right: Box::new(sample_call),
    };
    vc_to_smt_with_context(program, ontology, &f.params, &probe_vc, &test_ctx).is_some()
}

fn format_vc_desc(vc: &Expr) -> String {
    if let Expr::Binary {
        op: BinOp::Implies,
        left,
        right,
    } = vc
    {
        if let Expr::LetIn { name, value, body } = right.as_ref() {
            if name == "result" && **body == Expr::Bool(true) {
                return format!(
                    "({} => terminates({}))",
                    format_expr_concise(left),
                    format_expr_concise(value)
                );
            }
        }
    }
    format_expr_concise(vc)
}

#[allow(clippy::too_many_arguments)]
fn build_vc_obligation(
    program: &Program,
    ontology: &OntologyRegistry,
    fn_name: &str,
    kind: ObligationKind,
    fn_params: &[Param],
    state_params: &[Param],
    vc: &Expr,
    include_axioms: bool,
    proved_lemmas: &[ProofDecl],
    unfold_ctx: &UnfoldContext<'_>,
    prover: Option<Prover>,
) -> ProofObligation {
    let (bounded_ok, ce, samples) =
        check_vc_bounded(
            program,
            ontology,
            fn_params,
            state_params,
            vc,
            kind == ObligationKind::Int64Overflow,
        );

    let mut all_params = Vec::new();
    let mut seen = BTreeSet::new();
    for p in fn_params.iter().chain(state_params.iter()) {
        if seen.insert(p.name.clone()) {
            all_params.push(p.clone());
        }
    }

    let emitted = emit_vc_smt2_with_context(
        program,
        ontology,
        &all_params,
        vc,
        include_axioms,
        proved_lemmas,
        unfold_ctx,
    );
    let (smt2_script, uses_uf) = match emitted {
        Some((script, uses_uf)) => (Some(script), uses_uf),
        None => (None, false),
    };
    let smt_res = if let Some(p) = prover {
        smt2_script.as_ref().map(|script| {
            let res = attach_model(run_smt_prover(p, script), script);
            filter_spurious_uf_model(program, ontology, &all_params, vc, uses_uf, res)
        })
    } else {
        None
    };
    let (smt_prover, smt_verdict, agreement) = if let Some(ref res) = smt_res {
        let agr = evaluate_vc_agreement(bounded_ok, res.verdict);
        (Some(res.prover.clone()), Some(res.verdict), Some(agr))
    } else {
        (None, None, None)
    };

    let status = decide_status_sampled(ce.clone(), samples, smt_res.as_ref());
    let verified = matches!(status, Status::Proved { .. } | Status::BoundedOnly { .. });
    let counterexample = match &status {
        Status::Refuted { counterexample } => Some(counterexample.clone()),
        _ => ce,
    };

    ProofObligation {
        fn_name: fn_name.to_string(),
        kind,
        formula_desc: format_vc_desc(vc),
        status,
        verified,
        counterexample,
        smt_prover,
        smt_verdict,
        agreement,
        smt2_script,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_vc_obligations_batch(
    program: &Program,
    ontology: &OntologyRegistry,
    fn_name: &str,
    fn_params: &[Param],
    specs: Vec<(ObligationKind, Vec<Param>, Expr)>,
    include_axioms: bool,
    proved_lemmas: &[ProofDecl],
    unfold_ctx: &UnfoldContext<'_>,
    prover: Option<Prover>,
) -> Vec<ProofObligation> {
    let Some(p) = prover else {
        return specs
            .into_iter()
            .map(|(kind, state_params, vc)| {
                build_vc_obligation(
                    program,
                    ontology,
                    fn_name,
                    kind,
                    fn_params,
                    &state_params,
                    &vc,
                    include_axioms,
                    proved_lemmas,
                    unfold_ctx,
                    None,
                )
            })
            .collect();
    };
    if specs.len() <= 1 {
        return specs
            .into_iter()
            .map(|(kind, state_params, vc)| {
                build_vc_obligation(
                    program,
                    ontology,
                    fn_name,
                    kind,
                    fn_params,
                    &state_params,
                    &vc,
                    include_axioms,
                    proved_lemmas,
                    unfold_ctx,
                    Some(p),
                )
            })
            .collect();
    }

    let mut union_params = Vec::new();
    let mut seen = BTreeSet::new();
    for p in fn_params {
        if seen.insert(p.name.clone()) {
            union_params.push(p.clone());
        }
    }
    for (_, sp, _) in &specs {
        for p in sp {
            if seen.insert(p.name.clone()) {
                union_params.push(p.clone());
            }
        }
    }

    let encoded_opt: Option<Vec<(String, Vec<UfDecl>)>> = specs
        .iter()
        .map(|(_, _, vc)| vc_to_smt_with_context(program, ontology, &union_params, vc, unfold_ctx))
        .collect();

    let (header_opt, refutations_opt) = match encoded_opt {
        Some(encoded) => {
            let mut union_ufs = Vec::new();
            let mut seen_ufs = BTreeSet::new();
            let mut refutations = Vec::with_capacity(encoded.len());
            for (s, ufs) in encoded {
                for uf in ufs {
                    if seen_ufs.insert(uf.name.clone()) {
                        union_ufs.push(uf);
                    }
                }
                refutations.push(format!("(not {})", s));
            }
            let header = emit_vc_smt2_header_with_ufs(
                program,
                ontology,
                &union_params,
                include_axioms,
                proved_lemmas,
                &union_ufs,
                Some(&refutations),
            );
            (header, Some(refutations))
        }
        None => (None, None),
    };

    let batch_smt = match (header_opt, refutations_opt) {
        (Some(header), Some(refutations)) => {
            run_smt_incremental_batch_with_prover(p, &header, &refutations)
        }
        _ => None,
    };

    let Some((prover_name, verdicts)) = batch_smt else {
        return specs
            .into_iter()
            .map(|(kind, state_params, vc)| {
                build_vc_obligation(
                    program,
                    ontology,
                    fn_name,
                    kind,
                    fn_params,
                    &state_params,
                    &vc,
                    include_axioms,
                    proved_lemmas,
                    unfold_ctx,
                    Some(p),
                )
            })
            .collect();
    };

    specs
        .into_iter()
        .zip(verdicts)
        .map(|((kind, state_params, vc), verdict)| {
            let (bounded_ok, ce, samples) =
                check_vc_bounded(program, ontology, fn_params, &state_params, &vc, false);

            let mut all_params = Vec::new();
            let mut p_seen = BTreeSet::new();
            for p in fn_params.iter().chain(state_params.iter()) {
                if p_seen.insert(p.name.clone()) {
                    all_params.push(p.clone());
                }
            }

            let emitted = emit_vc_smt2_with_context(
                program,
                ontology,
                &all_params,
                &vc,
                include_axioms,
                proved_lemmas,
                unfold_ctx,
            );
            let (smt2_script, uses_uf) = match emitted {
                Some((script, uses_uf)) => (Some(script), uses_uf),
                None => (None, false),
            };
            let smt_res = ProverResult {
                prover: prover_name.clone(),
                verdict,
                stdout: match verdict {
                    Verdict::Consistent => "sat".into(),
                    Verdict::Inconsistent => "unsat".into(),
                    _ => "unknown".into(),
                },
                stderr: String::new(),
                elapsed_ms: 0,
                detail: format!("{} incremental batch ({})", prover_name, verdict),
            };
            let smt_res = match &smt2_script {
                Some(script) => attach_model(smt_res, script),
                None => smt_res,
            };
            let smt_res =
                filter_spurious_uf_model(program, ontology, &all_params, &vc, uses_uf, smt_res);
            let agr = evaluate_vc_agreement(bounded_ok, smt_res.verdict);
            let status = decide_status_sampled(ce.clone(), samples, Some(&smt_res));
            let verified = matches!(status, Status::Proved { .. } | Status::BoundedOnly { .. });
            let counterexample = match &status {
                Status::Refuted { counterexample } => Some(counterexample.clone()),
                _ => ce,
            };

            ProofObligation {
                fn_name: fn_name.to_string(),
                kind,
                formula_desc: format_vc_desc(&vc),
                status,
                verified,
                counterexample,
                smt_prover: Some(smt_res.prover),
                smt_verdict: Some(smt_res.verdict),
                agreement: Some(agr),
                smt2_script,
            }
        })
        .collect()
}

/// Generates all Dijkstra Weakest Precondition (`wp`), Refinement (`refines`),
/// and Verus Ghost Proof (`proof`) obligations purely in-memory without spawning external SMT solvers.
pub fn generate_obligations(
    program: &Program,
    ontology: &OntologyRegistry,
) -> Vec<ProofObligation> {
    verify_program_inner(program, ontology, None, false)
}

/// Generates and verifies all Dijkstra Weakest Precondition (`wp`), Refinement (`refines`),
/// and Verus Ghost Proof (`proof`) obligations using both bounded domain search and unbounded SMT-LIB2.
pub fn verify_program(program: &Program, ontology: &OntologyRegistry) -> Vec<ProofObligation> {
    verify_program_inner(program, ontology, Some(Prover::Auto), false)
}

/// [`verify_program`] with an explicit SMT [`Prover`] selection.
pub fn verify_program_with_prover(
    program: &Program,
    ontology: &OntologyRegistry,
    prover: Prover,
) -> Vec<ProofObligation> {
    verify_program_inner(program, ontology, Some(prover), false)
}

/// [`verify_program_with_prover`] plus `--int64` overflow obligations for every function.
pub fn verify_program_int64(
    program: &Program,
    ontology: &OntologyRegistry,
    prover: Prover,
) -> Vec<ProofObligation> {
    verify_program_inner(program, ontology, Some(prover), true)
}

fn verify_program_inner(
    program: &Program,
    ontology: &OntologyRegistry,
    prover: Option<Prover>,
    int64: bool,
) -> Vec<ProofObligation> {
    // Bounded sampling of recursive functions drives the interpreter up to MAX_CALL_DEPTH (64),
    // which can exceed a 2 MiB test thread stack in debug/coverage builds.
    let has_recursion = program
        .items
        .iter()
        .any(|i| matches!(i, Item::FnDecl(f) if expr_calls_fn(&f.body, &f.name)));
    if has_recursion {
        return std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(32 << 20)
                .spawn_scoped(s, || verify_program_body(program, ontology, prover, int64))
                .map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
                .unwrap_or_else(|_| verify_program_body(program, ontology, prover, int64))
        });
    }
    verify_program_body(program, ontology, prover, int64)
}

fn verify_program_body(
    program: &Program,
    ontology: &OntologyRegistry,
    prover: Option<Prover>,
    int64: bool,
) -> Vec<ProofObligation> {
    let mut obligations = Vec::new();
    let mut specs = BTreeMap::new();
    for item in &program.items {
        if let Item::Spec(sp) = item {
            specs.insert(sp.name.clone(), sp.clone());
        }
    }

    let mut type_env = TypeEnv::new(ontology.clone());
    let _ = type_env.check_program(program);

    let has_axioms = program.items.iter().any(|i| matches!(i, Item::Axiom(_)));
    let axioms_consistent = if let Some(p) = prover.filter(|_| has_axioms) {
        let consistency = crate::smt::check_ontology_consistency(program, ontology, p);
        consistency.verdict != Verdict::Inconsistent
    } else {
        true
    };
    let mut proved_lemmas: Vec<ProofDecl> = Vec::new();
    let mut verified_recursive_fns: BTreeSet<String> = BTreeSet::new();

    for item in &program.items {
        match item {
            Item::Proof(pr) => {
                let req = pr.requires.clone().unwrap_or(Expr::Bool(true));
                let body = pr.body.clone().unwrap_or(Expr::Bool(true));
                let ens = pr.ensures.clone();
                let vc = implies(conj(req, body), ens);
                let proof_ctx = UnfoldContext {
                    enclosing_fn: None,
                    recursive_ufs: &verified_recursive_fns,
                };
                let ob = build_vc_obligation(
                    program,
                    ontology,
                    &pr.name,
                    ObligationKind::ProofLemma,
                    &pr.params,
                    &[],
                    &vc,
                    axioms_consistent,
                    &proved_lemmas,
                    &proof_ctx,
                    prover,
                );
                if matches!(ob.status, Status::Proved { .. }) {
                    proved_lemmas.push(pr.clone());
                }
                obligations.push(ob);
            }
            Item::FnDecl(f) => {
                let pre = f.requires.clone().unwrap_or(Expr::Bool(true));
                let post = f.ensures.clone().unwrap_or(Expr::Bool(true));
                let fn_start_idx = obligations.len();
                let fn_ctx = UnfoldContext {
                    enclosing_fn: Some(f.name.as_str()),
                    recursive_ufs: &verified_recursive_fns,
                };

                // 1. Refinement Calculus Obligations (`fn` refines `spec`)
                if let Some(spec_name) = &f.refines {
                    if let Some(spec) = specs.get(spec_name) {
                        let mut param_map = BTreeMap::new();
                        for (sp_p, fn_p) in spec.params.iter().zip(f.params.iter()) {
                            param_map.insert(sp_p.name.clone(), Expr::Var(fn_p.name.clone()));
                        }
                        let spec_pre = spec
                            .requires
                            .as_ref()
                            .map(|r| subst_expr(r, &param_map))
                            .unwrap_or(Expr::Bool(true));
                        let spec_ens = spec
                            .ensures
                            .as_ref()
                            .map(|e| subst_expr(e, &param_map))
                            .unwrap_or(Expr::Bool(true));

                        // Pre_spec => Pre_impl
                        let vc_pre = implies(spec_pre, pre.clone());
                        obligations.push(build_vc_obligation(
                            program,
                            ontology,
                            &f.name,
                            ObligationKind::RefinementPrecondition(spec_name.clone()),
                            &f.params,
                            &[],
                            &vc_pre,
                            false,
                            &proved_lemmas,
                            &fn_ctx,
                            prover,
                        ));

                        // (Pre_spec && Post_impl) => Post_spec (checked over actual execution of f + SMT on contract)
                        let (ok_post, ce_post, samples_post) =
                            check_refinement_execution(program, ontology, f, &spec_ens);
                        let mut post_params = f.params.clone();
                        post_params.push(Param {
                            name: "result".into(),
                            ty: f.ret_ty.clone(),
                        });
                        let vc_post_formula = implies(conj(pre.clone(), post.clone()), spec_ens.clone());
                        let emitted = emit_vc_smt2_with_context(
                            program,
                            ontology,
                            &post_params,
                            &vc_post_formula,
                            false,
                            &proved_lemmas,
                            &fn_ctx,
                        );
                        let (smt2_script, uses_uf) = match emitted {
                            Some((script, uses_uf)) => (Some(script), uses_uf),
                            None => (None, false),
                        };
                        let smt_res = if let Some(p) = prover {
                            smt2_script.as_ref().map(|script| {
                                let res = attach_model(run_smt_prover(p, script), script);
                                filter_spurious_uf_model(
                                    program,
                                    ontology,
                                    &post_params,
                                    &vc_post_formula,
                                    uses_uf,
                                    res,
                                )
                            })
                        } else {
                            None
                        };
                        let (smt_prover, smt_verdict, agreement) =
                            if let Some(ref res) = smt_res {
                                let agr = evaluate_vc_agreement(ok_post, res.verdict);
                                (Some(res.prover.clone()), Some(res.verdict), Some(agr))
                            } else {
                                (None, None, None)
                            };
                        let status = decide_status_sampled(ce_post.clone(), samples_post, smt_res.as_ref());
                        let verified =
                            matches!(status, Status::Proved { .. } | Status::BoundedOnly { .. });
                        let counterexample = match &status {
                            Status::Refuted { counterexample } => Some(counterexample.clone()),
                            _ => ce_post,
                        };
                        obligations.push(ProofObligation {
                            fn_name: f.name.clone(),
                            kind: ObligationKind::RefinementPostcondition(spec_name.clone()),
                            formula_desc: format!(
                                "({} && {}) => {}",
                                format_expr_concise(&pre),
                                format_expr_concise(&post),
                                format_expr_concise(&spec_ens)
                            ),
                            status,
                            verified,
                            counterexample,
                            smt_prover,
                            smt_verdict,
                            agreement,
                            smt2_script,
                        });
                    }
                }

                // 2. Structural GCL obligations inside function body (peeling outer let-bindings)
                let peeled_body = peel_let_bindings(&f.body);
                match &peeled_body {
                    Expr::IfFi { branches } => {
                        let mut batch_specs = Vec::with_capacity(1 + branches.len());
                        // Obligation A: Guard Totality: Pre => (G1 ∨ G2 ∨ ... ∨ Gn)
                        let bb = branches
                            .iter()
                            .map(|b| b.guard.clone())
                            .fold(Expr::Bool(false), disj);
                        let vc_totality = implies(pre.clone(), bb);
                        batch_specs.push((ObligationKind::IfFiGuardTotality, Vec::new(), vc_totality));

                        // Obligation B: Each branch satisfies Post: (Pre ∧ Gi) => wp(Si, Post)
                        // When a function declares `variant` without `ensures`, keep EVERY
                        // branch expression under `let result = e in true` so both recursive
                        // termination and callee `requires`/totality are checked on all branches.
                        for (idx, br) in branches.iter().enumerate() {
                            let wp_s = match (&br.body, &f.ensures, &f.variant) {
                                (GclBody::Expr(e), None, Some(_)) => Expr::LetIn {
                                    name: "result".into(),
                                    value: Box::new(e.clone()),
                                    body: Box::new(Expr::Bool(true)),
                                },
                                _ => wp_branch_body(&br.body, &post, None),
                            };
                            let vc_br = implies(conj(pre.clone(), br.guard.clone()), wp_s);
                            batch_specs.push((
                                ObligationKind::IfFiBranchPostcondition(idx),
                                Vec::new(),
                                vc_br,
                            ));
                        }
                        obligations.extend(build_vc_obligations_batch(
                            program,
                            ontology,
                            &f.name,
                            &f.params,
                            batch_specs,
                            false,
                            &proved_lemmas,
                            &fn_ctx,
                            prover,
                        ));
                    }
                    Expr::DoOd {
                        inits,
                        invariant,
                        variant,
                        branches,
                        then_expr,
                    } => {
                        let inv = invariant
                            .as_ref()
                            .map(|b| (**b).clone())
                            .unwrap_or(Expr::Bool(true));

                        let mut init_map = BTreeMap::new();
                        for (vname, iexpr) in inits {
                            init_map.insert(vname.clone(), iexpr.clone());
                        }
                        let state_params = infer_do_od_state_params(
                            &mut type_env,
                            f,
                            inits,
                            invariant.as_deref(),
                            branches,
                        );

                        let mut batch_specs = Vec::new();

                        // 1. Initialization: Pre => I[state := init]
                        let inv_init = subst_expr(&inv, &init_map);
                        let vc_init = implies(pre.clone(), inv_init);
                        batch_specs.push((ObligationKind::DoOdInitialization, Vec::new(), vc_init));

                        let default_state_var = inits.first().map(|(n, _)| n.as_str());

                        // 2. Preservation & 3/4. Variant obligations per branch
                        for (idx, br) in branches.iter().enumerate() {
                            let pre_inv_g = conj(pre.clone(), conj(inv.clone(), br.guard.clone()));
                            let wp_inv = wp_branch_body(&br.body, &inv, default_state_var);
                            let vc_pres = implies(pre_inv_g.clone(), wp_inv);
                            batch_specs.push((
                                ObligationKind::DoOdPreservation(idx),
                                state_params.clone(),
                                vc_pres,
                            ));

                            if let Some(var_expr) = variant {
                                // Non-negativity: (Pre ∧ I ∧ Gi) => V >= 0
                                let v_non_neg = Expr::Binary {
                                    op: BinOp::Ge,
                                    left: var_expr.clone(),
                                    right: Box::new(Expr::Int(0)),
                                };
                                let vc_nn = implies(pre_inv_g.clone(), v_non_neg);
                                batch_specs.push((
                                    ObligationKind::DoOdVariantNonNegative(idx),
                                    state_params.clone(),
                                    vc_nn,
                                ));

                                // Strict decrease: (Pre ∧ I ∧ Gi) => wp(Si, V) < V
                                let wp_v = wp_branch_body(&br.body, var_expr, default_state_var);
                                let v_dec = Expr::Binary {
                                    op: BinOp::Lt,
                                    left: Box::new(wp_v),
                                    right: var_expr.clone(),
                                };
                                let vc_dec = implies(pre_inv_g, v_dec);
                                batch_specs.push((
                                    ObligationKind::DoOdVariantDecrease(idx),
                                    state_params.clone(),
                                    vc_dec,
                                ));
                            }
                        }

                        // 5. Exit Postcondition: (Pre ∧ I ∧ ¬BB) => Post[result := then_expr]
                        let bb = branches
                            .iter()
                            .map(|b| b.guard.clone())
                            .fold(Expr::Bool(false), disj);
                        let mut res_map = BTreeMap::new();
                        res_map.insert("result".into(), (**then_expr).clone());
                        let post_exit = subst_expr(&post, &res_map);
                        let vc_exit = implies(conj(pre.clone(), conj(inv, not(bb))), post_exit);
                        batch_specs.push((
                            ObligationKind::DoOdExitPostcondition,
                            state_params,
                            vc_exit,
                        ));

                        obligations.extend(build_vc_obligations_batch(
                            program,
                            ontology,
                            &f.name,
                            &f.params,
                            batch_specs,
                            false,
                            &proved_lemmas,
                            &fn_ctx,
                            prover,
                        ));
                    }
                    _ => {
                        if f.requires.is_some() || f.ensures.is_some() || f.variant.is_some() {
                            let (ok, ce, samples) =
                                check_refinement_execution(program, ontology, f, &post);
                            let vc_direct = if f.ensures.is_none() && f.variant.is_some() {
                                implies(
                                    pre.clone(),
                                    Expr::LetIn {
                                        name: "result".into(),
                                        value: Box::new(f.body.clone()),
                                        body: Box::new(Expr::Bool(true)),
                                    },
                                )
                            } else {
                                let mut map = BTreeMap::new();
                                map.insert("result".to_string(), f.body.clone());
                                implies(pre.clone(), subst_expr(&post, &map))
                            };
                            let emitted = emit_vc_smt2_with_context(
                                program,
                                ontology,
                                &f.params,
                                &vc_direct,
                                axioms_consistent,
                                &proved_lemmas,
                                &fn_ctx,
                            );
                            let (smt2_script, uses_uf) = match emitted {
                                Some((script, uses_uf)) => (Some(script), uses_uf),
                                None => (None, false),
                            };
                            let smt_res = if let Some(p) = prover {
                                smt2_script.as_ref().map(|script| {
                                    let res = attach_model(run_smt_prover(p, script), script);
                                    filter_spurious_uf_model(
                                        program,
                                        ontology,
                                        &f.params,
                                        &vc_direct,
                                        uses_uf,
                                        res,
                                    )
                                })
                            } else {
                                None
                            };
                            let (smt_prover, smt_verdict, agreement) =
                                if let Some(ref res) = smt_res {
                                    let agr = evaluate_vc_agreement(ok, res.verdict);
                                    (Some(res.prover.clone()), Some(res.verdict), Some(agr))
                                } else {
                                    (None, None, None)
                                };
                            let status = decide_status_sampled(ce.clone(), samples, smt_res.as_ref());
                            let verified = matches!(
                                status,
                                Status::Proved { .. } | Status::BoundedOnly { .. }
                            );
                            let counterexample = match &status {
                                Status::Refuted { counterexample } => Some(counterexample.clone()),
                                _ => ce,
                            };
                            obligations.push(ProofObligation {
                                fn_name: f.name.clone(),
                                kind: ObligationKind::FunctionContract,
                                formula_desc: format!(
                                    "{} => wp(body, {})",
                                    format_expr_concise(&pre),
                                    format_expr_concise(&post)
                                ),
                                status,
                                verified,
                                counterexample,
                                smt_prover,
                                smt_verdict,
                                agreement,
                                smt2_script,
                            });
                        }
                    }
                }

                if qualify_verified_recursive_fn(
                    program,
                    ontology,
                    f,
                    &obligations[fn_start_idx..],
                    &verified_recursive_fns,
                    &proved_lemmas,
                    prover,
                ) {
                    verified_recursive_fns.insert(f.name.clone());
                }

                // 3. `--int64` overflow safety (`SOL-204`). Added after the recursion check so
                // it does not change which functions get an SMT definition.
                if int64 {
                    let ctx = UnfoldContext {
                        enclosing_fn: Some(f.name.as_str()),
                        recursive_ufs: &verified_recursive_fns,
                    };
                    obligations.extend(overflow_obligations(
                        program,
                        ontology,
                        &mut type_env,
                        &specs,
                        f,
                        &proved_lemmas,
                        &ctx,
                        prover,
                    ));
                }
            }
            _ => {}
        }
    }

    obligations
}

#[allow(clippy::too_many_arguments)]
fn overflow_obligations(
    program: &Program,
    ontology: &OntologyRegistry,
    type_env: &mut TypeEnv,
    specs: &BTreeMap<String, SpecDecl>,
    f: &FnDecl,
    proved_lemmas: &[ProofDecl],
    unfold_ctx: &UnfoldContext<'_>,
    prover: Option<Prover>,
) -> Vec<ProofObligation> {
    let or_true = |e: &Option<Expr>| e.clone().unwrap_or(Expr::Bool(true));
    let mut contracts = vec![(or_true(&f.requires), or_true(&f.ensures))];
    if let Some(spec) = f.refines.as_ref().and_then(|n| specs.get(n)) {
        let map: BTreeMap<String, Expr> = spec
            .params
            .iter()
            .zip(&f.params)
            .map(|(s, p)| (s.name.clone(), Expr::Var(p.name.clone())))
            .collect();
        contracts.push((
            subst_expr(&or_true(&spec.requires), &map),
            subst_expr(&or_true(&spec.ensures), &map),
        ));
    }

    let mut body = &f.body;
    while let Expr::LetIn { body: rest, .. } = body {
        body = rest;
    }
    let state = match body {
        Expr::DoOd {
            inits,
            invariant,
            branches,
            ..
        } => infer_do_od_state_params(type_env, f, inits, invariant.as_deref(), branches),
        _ => Vec::new(),
    };

    let Some(vcs) = crate::overflow::conditions(f, &contracts, &state) else {
        let reason = "--int64 cannot analyse `sum`, `rat`, `Float`, pipelines, or arithmetic \
                      in a quantifier or nested loop";
        return vec![ProofObligation {
            fn_name: f.name.clone(),
            kind: ObligationKind::Int64Overflow,
            formula_desc: "no i64 overflow".to_string(),
            status: Status::Unknown {
                reason: reason.to_string(),
            },
            verified: false,
            counterexample: None,
            smt_prover: None,
            smt_verdict: None,
            agreement: None,
            smt2_script: None,
        }];
    };

    vcs.into_iter()
        .map(|(state_params, vc)| {
            let vc = crate::overflow::assume_ranges(
                f.params.iter().chain(&state_params),
                ontology,
                vc,
            );
            build_vc_obligation(
                program,
                ontology,
                &f.name,
                ObligationKind::Int64Overflow,
                &f.params,
                &state_params,
                &vc,
                false,
                proved_lemmas,
                unfold_ctx,
                prover,
            )
        })
        .collect()
}

/// Most parameter assignments the bounded cross-check evaluates for one obligation. Spaces up to
/// this size are enumerated exhaustively; larger ones get a deterministic sample of this size.
pub const SAMPLE_BUDGET: usize = 10_000;

/// How many assignments a bounded check evaluated, out of how many its sample domains span.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Samples {
    pub evaluated: usize,
    pub space: usize,
}

/// Chooses which assignments (one index per domain) to evaluate. When the product of `sizes` fits
/// `budget`, every assignment is returned in lexicographic order. Otherwise the result starts with
/// a pairwise covering array, so every pair of values of every two domains appears together, when
/// one fits the budget, or else with assignments that together use every value of every domain.
/// Distinct fixed-seed pseudo-random assignments fill the rest of the budget.
fn plan_samples(sizes: &[usize], budget: usize) -> (Vec<Vec<usize>>, usize) {
    let space = sizes.iter().fold(1usize, |acc, &n| acc.saturating_mul(n));
    if space == 0 {
        return (Vec::new(), 0);
    }
    if space <= budget {
        let mut plan = Vec::with_capacity(space);
        let mut idx = vec![0usize; sizes.len()];
        loop {
            plan.push(idx.clone());
            let mut d = sizes.len();
            loop {
                if d == 0 {
                    return (plan, space);
                }
                d -= 1;
                idx[d] += 1;
                if idx[d] < sizes[d] {
                    break;
                }
                idx[d] = 0;
            }
        }
    }

    let mut seen = BTreeSet::new();
    let mut plan = Vec::with_capacity(budget);
    let first = pairwise_rows(sizes, budget).unwrap_or_else(|| {
        let widest = sizes.iter().copied().max().unwrap_or(0);
        (0..widest.min(budget))
            .map(|i| sizes.iter().map(|&n| i % n).collect())
            .collect()
    });
    for a in first.into_iter().take(budget) {
        if seen.insert(a.clone()) {
            plan.push(a);
        }
    }
    // xorshift64*, fixed seed: the same program always gets the same samples.
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut attempts = 0;
    while plan.len() < budget && attempts < budget * 8 {
        attempts += 1;
        let a: Vec<usize> = sizes
            .iter()
            .map(|&n| {
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                (state.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n
            })
            .collect();
        if seen.insert(a.clone()) {
            plan.push(a);
        }
    }
    (plan, space)
}

/// A pairwise covering array over domains of `sizes`, built with the deterministic IPOG strategy
/// (Lei and Tai): cover all pairs of the two largest domains, then add one domain at a time, first
/// extending each row with the value that covers the most new pairs, then adding rows for the pairs
/// still missing. `None` when the two largest domains alone need more than `budget` rows.
fn pairwise_rows(sizes: &[usize], budget: usize) -> Option<Vec<Vec<usize>>> {
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_by_key(|&d| std::cmp::Reverse(sizes[d]));
    let s: Vec<usize> = order.iter().map(|&d| sizes[d]).collect();
    if s.len() < 2 || s[0].checked_mul(s[1])? > budget {
        return None;
    }
    let k = s.len();
    let mut rows: Vec<Vec<Option<usize>>> = Vec::with_capacity(s[0] * s[1]);
    for a in 0..s[0] {
        for b in 0..s[1] {
            let mut row = vec![None; k];
            row[0] = Some(a);
            row[1] = Some(b);
            rows.push(row);
        }
    }
    for p in 2..k {
        let np = s[p];
        // uncovered[j][a * np + b]: value `a` of domain `j` has not yet met value `b` of domain `p`.
        let mut uncovered: Vec<Vec<bool>> = (0..p).map(|j| vec![true; s[j] * np]).collect();
        for (r, row) in rows.iter_mut().enumerate() {
            let gain = |b: usize| {
                (0..p)
                    .filter(|&j| row[j].is_some_and(|a| uncovered[j][a * np + b]))
                    .count()
            };
            // Ties go to the first value at or after this row's position, which spreads values
            // across rows.
            let best = (0..np)
                .max_by_key(|&b| (gain(b), std::cmp::Reverse((b + np - r % np) % np)))
                .unwrap_or(0);
            row[p] = Some(best);
            for j in 0..p {
                if let Some(a) = row[j] {
                    uncovered[j][a * np + best] = false;
                }
            }
        }
        for j in 0..p {
            for a in 0..s[j] {
                for b in 0..np {
                    if !uncovered[j][a * np + b] {
                        continue;
                    }
                    match rows
                        .iter_mut()
                        .find(|row| row[p] == Some(b) && row[j].is_none())
                    {
                        Some(row) => row[j] = Some(a),
                        None => {
                            if rows.len() >= budget {
                                return None;
                            }
                            let mut row = vec![None; k];
                            row[j] = Some(a);
                            row[p] = Some(b);
                            rows.push(row);
                        }
                    }
                    uncovered[j][a * np + b] = false;
                }
            }
        }
    }
    // Unconstrained positions take a value that varies by row, then domains go back in input order.
    Some(
        rows.iter()
            .enumerate()
            .map(|(r, row)| {
                let mut out = vec![0; k];
                for (i, &d) in order.iter().enumerate() {
                    out[d] = row[i].unwrap_or(r % s[i]);
                }
                out
            })
            .collect(),
    )
}

/// Evaluates `check` on each planned assignment of `domains` until it reports a counterexample.
fn search_samples(
    domains: &[(String, Vec<Value>)],
    mut check: impl FnMut(&BTreeMap<String, Value>) -> Sample,
) -> (bool, Option<String>, Samples) {
    let sizes: Vec<usize> = domains.iter().map(|(_, vals)| vals.len()).collect();
    let (plan, space) = plan_samples(&sizes, SAMPLE_BUDGET);
    let mut samples = Samples {
        evaluated: 0,
        space,
    };
    let mut env = BTreeMap::new();
    for assignment in &plan {
        for ((name, vals), &i) in domains.iter().zip(assignment) {
            env.insert(name.clone(), vals[i].clone());
        }
        match check(&env) {
            Sample::Pass => samples.evaluated += 1,
            Sample::Skip => {}
            Sample::Fail(ce) => {
                samples.evaluated += 1;
                return (false, Some(ce), samples);
            }
        }
    }
    (true, None, samples)
}

/// Outcome of evaluating one sampled assignment.
enum Sample {
    Pass,
    Fail(String),
    /// The interpreter ran out of call depth, which says nothing about the obligation.
    Skip,
}

impl Sample {
    fn from_error(env: &BTreeMap<String, Value>, e: &crate::eval::RuntimeError) -> Sample {
        if e.message.starts_with(crate::eval::CALL_DEPTH_EXCEEDED) {
            Sample::Skip
        } else {
            Sample::Fail(format!("{} -> {}", format_env_assignment(env), e))
        }
    }
}

/// Loads the program's types, functions and specs into a fresh interpreter for bounded checks.
fn bounded_interpreter(program: &Program, ontology: &OntologyRegistry) -> Interpreter {
    let mut interp = Interpreter::new(ontology.clone(), 42, false);
    let _ = interp.run_program(&Program {
        expr_spans: Vec::new(),
        items: program
            .items
            .iter()
            .filter(|i| matches!(i, Item::TypeDecl(_) | Item::FnDecl(_) | Item::Spec(_)))
            .cloned()
            .collect(),
    });
    interp
}

/// Bounded domain search for a Verification Condition
fn check_vc_bounded(
    program: &Program,
    ontology: &OntologyRegistry,
    fn_params: &[Param],
    state_params: &[Param],
    vc: &Expr,
    premises_are_assumptions: bool,
) -> (bool, Option<String>, Samples) {
    let mut all_params = Vec::new();
    let mut seen = BTreeSet::new();
    for p in fn_params.iter().chain(state_params.iter()) {
        if seen.insert(p.name.clone()) {
            all_params.push(p.clone());
        }
    }

    let mut extra_ints = BTreeSet::new();
    extract_int_constants(vc, &mut extra_ints);

    let domains: Vec<(String, Vec<Value>)> = all_params
        .iter()
        .map(|p| {
            (
                p.name.clone(),
                sample_domain_for_type(&p.ty, ontology, program, &extra_ints),
            )
        })
        .collect();

    let mut interp = bounded_interpreter(program, ontology);
    search_samples(&domains, |env| {
        // For `--int64` conditions an error while evaluating an assumption is not a finding:
        // the runtime reaches such a state only if an earlier condition already failed.
        let mut goal = vc;
        if premises_are_assumptions {
            while let Expr::Binary {
                op: BinOp::Implies,
                left,
                right,
            } = goal
            {
                if !matches!(interp.eval_expr(left, env), Ok(Value::Bool(true))) {
                    return Sample::Pass;
                }
                goal = right;
            }
        }
        match interp.eval_expr(goal, env) {
        Ok(Value::Bool(true)) => Sample::Pass,
        Ok(Value::Bool(false)) => Sample::Fail(format_env_assignment(env)),
        Ok(other) => Sample::Fail(format!(
            "{} -> non-boolean VC: {}",
            format_env_assignment(env),
            other
        )),
        Err(e) => Sample::from_error(env, &e),
        }
    })
}

fn check_refinement_execution(
    program: &Program,
    ontology: &OntologyRegistry,
    f: &FnDecl,
    post: &Expr,
) -> (bool, Option<String>, Samples) {
    let mut extra_ints = BTreeSet::new();
    if let Some(req) = &f.requires {
        extract_int_constants(req, &mut extra_ints);
    }
    extract_int_constants(&f.body, &mut extra_ints);
    extract_int_constants(post, &mut extra_ints);

    let domains: Vec<(String, Vec<Value>)> = f
        .params
        .iter()
        .map(|p| {
            (
                p.name.clone(),
                sample_domain_for_type(&p.ty, ontology, program, &extra_ints),
            )
        })
        .collect();

    let mut interp = bounded_interpreter(program, ontology);
    let pre = f.requires.clone().unwrap_or(Expr::Bool(true));
    search_samples(&domains, |env| {
        if interp.eval_expr(&pre, env).unwrap_or(Value::Bool(false)) != Value::Bool(true) {
            return Sample::Pass;
        }
        match interp.eval_expr(&f.body, env) {
            Ok(res) => {
                let mut post_env = env.clone();
                post_env.insert("result".into(), res);
                match interp.eval_expr(post, &post_env) {
                    Ok(Value::Bool(true)) => Sample::Pass,
                    Err(e) => Sample::from_error(&post_env, &e),
                    _ => Sample::Fail(format_env_assignment(&post_env)),
                }
            }
            Err(e) => Sample::from_error(env, &e),
        }
    })
}

fn format_env_assignment(env: &BTreeMap<String, Value>) -> String {
    let parts: Vec<String> = env.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
    format!("{{ {} }}", parts.join(", "))
}

fn sample_domain_for_type(
    ty: &TypeExpr,
    ontology: &OntologyRegistry,
    program: &Program,
    extra_ints: &BTreeSet<i64>,
) -> Vec<Value> {
    use std::rc::Rc;

    match ty {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Integer" => {
                let mut set: BTreeSet<i64> = [-1, 0, 1, 2, 6, 12, 800, 950, 1250]
                    .into_iter()
                    .collect();
                for &c in extra_ints {
                    if set.len() < 16 {
                        set.insert(c);
                    }
                }
                set.into_iter().map(Value::Int).collect()
            }
            "Float" | "Double" => vec![Value::Float(-1.0), Value::Float(0.0), Value::Float(1.0)],
            "Rat" => {
                let r = |n, d| Value::Rat(crate::rat::Rat::new(n, d).expect("nonzero denominator"));
                vec![r(-1, 1), r(0, 1), r(1, 2), r(1, 1)]
            }
            "Bool" | "Boolean" => vec![Value::Bool(false), Value::Bool(true)],
            "String" | "Str" => vec![Value::Str(String::new()), Value::Str("id-1".into())],
            other => {
                if let Some(cinfo) = ontology.concepts.get(other) {
                    let mut int_samples: Vec<i64> = vec![-50, 0, 500, 800, 950, 1300];
                    for &c in extra_ints.iter().take(4) {
                        if !int_samples.contains(&c) {
                            int_samples.push(c);
                        }
                    }
                    let mut instances = Vec::new();
                    for (idx, &p) in int_samples.iter().enumerate() {
                        let alt_p = int_samples[(idx + 1) % int_samples.len()];
                        for skew in [false, true] {
                            let mut fmap = BTreeMap::new();
                            for (f_idx, (fname, fty)) in cinfo.all_fields.iter().enumerate() {
                                let chosen_int = if skew && f_idx % 2 == 1 { alt_p } else { p };
                                let fval = match fty {
                                    TypeExpr::Named(tn) if tn == "Int" || tn == "Integer" => {
                                        Value::Int(chosen_int)
                                    }
                                    TypeExpr::Named(tn) if tn == "Bool" || tn == "Boolean" => {
                                        Value::Bool(!skew)
                                    }
                                    TypeExpr::Named(tn) if tn == "String" || tn == "Str" => {
                                        Value::Str("P-1".into())
                                    }
                                    _ => Value::Int(0),
                                };
                                fmap.insert(fname.clone(), fval);
                            }
                            let inst = Value::ConceptInstance {
                                concept: other.to_string(),
                                fields: fmap,
                            };
                            if !instances.contains(&inst) {
                                instances.push(inst);
                            }
                        }
                    }
                    instances
                } else {
                    for item in &program.items {
                        if let Item::TypeDecl(adt) = item {
                            if adt.name == other {
                                let mut variants = Vec::new();
                                for v in &adt.variants {
                                    let fields: Vec<Value> = v
                                        .payload
                                        .iter()
                                        .map(|pty| {
                                            sample_domain_for_type(
                                                pty,
                                                ontology,
                                                program,
                                                extra_ints,
                                            )
                                            .into_iter()
                                            .next()
                                            .unwrap_or(Value::Unit)
                                        })
                                        .collect();
                                    variants.push(Value::AdtVariant {
                                        variant: v.name.clone(),
                                        fields,
                                    });
                                }
                                if !variants.is_empty() {
                                    return variants;
                                }
                            }
                        }
                    }
                    vec![Value::Unit]
                }
            }
        },
        TypeExpr::List(inner) => {
            let elem_samples = sample_domain_for_type(inner, ontology, program, extra_ints);
            let mut lists = vec![Value::List(Rc::new(vec![]))];
            if let Some(first) = elem_samples.first() {
                lists.push(Value::List(Rc::new(vec![first.clone()])));
            }
            if elem_samples.len() >= 2 {
                lists.push(Value::List(Rc::new(vec![
                    elem_samples[0].clone(),
                    elem_samples[1].clone(),
                ])));
            }
            lists
        }
        _ => vec![Value::Unit],
    }
}

#[cfg(test)]
mod sample_plan_tests {
    use super::*;

    #[test]
    fn small_spaces_are_enumerated_in_lexicographic_order() {
        let (plan, space) = plan_samples(&[2, 3], 100);
        assert_eq!(space, 6);
        assert_eq!(
            plan,
            vec![
                vec![0, 0],
                vec![0, 1],
                vec![0, 2],
                vec![1, 0],
                vec![1, 1],
                vec![1, 2]
            ]
        );
        assert_eq!(plan_samples(&[], 100), (vec![vec![]], 1));
        assert_eq!(plan_samples(&[3, 0], 100), (vec![], 0));
    }

    #[test]
    fn large_spaces_are_sampled_within_budget_and_cover_every_value() {
        let sizes = [16, 3, 16, 16, 16, 9];
        let (plan, space) = plan_samples(&sizes, 500);
        assert_eq!(space, 16 * 3 * 16 * 16 * 16 * 9);
        assert_eq!(plan.len(), 500);
        let distinct: BTreeSet<_> = plan.iter().collect();
        assert_eq!(distinct.len(), 500, "samples are distinct");
        for (d, &n) in sizes.iter().enumerate() {
            let used: BTreeSet<usize> = plan.iter().map(|a| a[d]).collect();
            assert_eq!(used.len(), n, "every value of domain {d} is tried");
        }
        assert_eq!(plan_samples(&sizes, 500).0, plan, "sampling is deterministic");
    }

    #[test]
    fn sampled_plans_cover_every_pair_of_values() {
        let sizes = [5, 12, 3, 9, 7, 12, 4];
        let (plan, space) = plan_samples(&sizes, 2_000);
        assert!(space > 2_000);
        for d in 0..sizes.len() {
            for e in d + 1..sizes.len() {
                let pairs: BTreeSet<(usize, usize)> = plan.iter().map(|a| (a[d], a[e])).collect();
                assert_eq!(pairs.len(), sizes[d] * sizes[e], "domains {d} and {e}");
            }
        }
        let rows = pairwise_rows(&sizes, 2_000).unwrap();
        assert!(rows.len() < 300, "covering array stays small: {}", rows.len());
        assert!(pairwise_rows(&[20; 12], SAMPLE_BUDGET).unwrap().len() < 1_000);
        // When the two largest domains alone exceed the budget, pairwise coverage is not attempted.
        assert_eq!(pairwise_rows(&[200, 100, 3], 10_000), None);
    }

    #[test]
    fn huge_spaces_saturate_instead_of_overflowing() {
        let (plan, space) = plan_samples(&[1 << 20; 8], 10);
        assert_eq!(space, usize::MAX);
        assert_eq!(plan.len(), 10);
    }

    #[test]
    fn parse_smt_value_for_rat_handles_all_real_forms() {
        let prog = Program {
            items: Vec::new(),
            expr_spans: Vec::new(),
        };
        let rat_ty = TypeExpr::Named("Rat".into());
        let mk = |n, d| Some(Value::Rat(crate::rat::Rat::new(n, d).unwrap()));
        assert_eq!(parse_smt_value_for_type("1/2", &rat_ty, &prog), mk(1, 2));
        assert_eq!(parse_smt_value_for_type("(/ 1 2)", &rat_ty, &prog), mk(1, 2));
        assert_eq!(parse_smt_value_for_type("(/ 1.0 2.0)", &rat_ty, &prog), mk(1, 2));
        assert_eq!(parse_smt_value_for_type("1.0/2.0", &rat_ty, &prog), mk(1, 2));
        assert_eq!(parse_smt_value_for_type("-3/4", &rat_ty, &prog), mk(-3, 4));
        assert_eq!(parse_smt_value_for_type("-3.0/2.0", &rat_ty, &prog), mk(-3, 2));
        assert_eq!(parse_smt_value_for_type("(- (/ 3 2))", &rat_ty, &prog), mk(-3, 2));
        assert_eq!(parse_smt_value_for_type("(- (/ 3.0 2.0))", &rat_ty, &prog), mk(-3, 2));
        assert_eq!(parse_smt_value_for_type("(- 5)", &rat_ty, &prog), mk(-5, 1));
        assert_eq!(parse_smt_value_for_type("(- 1.5)", &rat_ty, &prog), mk(-3, 2));
        assert_eq!(parse_smt_value_for_type("0.5", &rat_ty, &prog), mk(1, 2));
        assert_eq!(parse_smt_value_for_type("-0.25", &rat_ty, &prog), mk(-1, 4));
        assert_eq!(parse_smt_value_for_type("1.0", &rat_ty, &prog), mk(1, 1));
        assert_eq!(parse_smt_value_for_type("7", &rat_ty, &prog), mk(7, 1));
        assert_eq!(parse_smt_value_for_type("-7", &rat_ty, &prog), mk(-7, 1));
        assert_eq!(parse_smt_value_for_type("1/0", &rat_ty, &prog), None);
        assert_eq!(parse_smt_value_for_type("(/ 1 0)", &rat_ty, &prog), None);
        assert_eq!(parse_smt_value_for_type("1.", &rat_ty, &prog), None);
        assert_eq!(parse_smt_value_for_type("", &rat_ty, &prog), None);
    }

    #[test]
    fn do_od_state_inference_preserves_rat_initializer_sort() {
        assert_eq!(type_to_type_expr(&Type::Rat), Some(TypeExpr::Named("Rat".into())));
        let src = r#"
            fn halve_steps(n: Int) -> Rat
              requires n >= 0
              ensures  result > rat(0, 1)
            =
              do i = n, r = rat(1, 1)
                invariant i >= 0 && r > rat(0, 1)
                variant   i
              :
                i > 0 -> i := i - 1, r := r / rat(2, 1)
              od
              then r
        "#;
        let prog = crate::parse_source(src).expect("parse");
        let ont = OntologyRegistry::build(&prog).expect("ont");
        let obs = verify_program_with_prover(&prog, &ont, Prover::BilSmt);
        assert!(!obs.is_empty());
        for ob in &obs {
            assert!(
                matches!(ob.status, Status::Proved { .. }),
                "expected PROVED for {}: {} (script:\n{})",
                ob.kind,
                ob.status,
                ob.smt2_script.as_deref().unwrap_or("<none>")
            );
        }
        let pres = obs
            .iter()
            .find(|o| matches!(o.kind, ObligationKind::DoOdPreservation(0)))
            .expect("preservation obligation");
        let script = pres.smt2_script.as_deref().expect("smt2");
        assert!(script.contains("(declare-const r Real)"), "{script}");
        assert!(script.contains("(/ r (/ (to_real 2) (to_real 1)))"), "{script}");
    }
}

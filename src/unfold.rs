//! Unfolds calls to user-defined functions inside a Verification Condition so the SMT encoding can
//! reason about them. Each call `f(a)` is replaced by `f`'s body with `a` substituted for its
//! parameters, and the VC is strengthened with the checks the interpreter performs on every call:
//! `f`'s `requires` (and a refined spec's) must hold on entry and its `ensures` on exit. Those
//! checks are guarded by the short-circuit context of the call, matching `eval.rs`.
//!
//! A recursive call is not unfolded again. If the callee declares a `variant`, the call is replaced
//! by a fresh value that is assumed to satisfy the callee's `ensures`, after checking its `requires`
//! and that the variant is non-negative and strictly smaller than at the enclosing activation of
//! the same function. That is the usual inductive argument: the variant bounds every call chain,
//! and the callee's own contract obligation proves the `ensures` it assumes.
//!
//! An `if..fi` in a position whose type is known (a function body, possibly under `let`s) gets a
//! fresh value assumed equal to the body of some branch whose guard holds, so the VC must hold for
//! every enabled branch, as Dijkstra's nondeterministic choice requires.
//!
//! Every assumption is guarded by the checks that make it satisfiable (a guard holds, or the
//! callee's `requires` and the variant check hold), so a failed check can never be hidden by a
//! false hypothesis.

use crate::ast::{BinOp, Expr, FnDecl, GclBody, Item, Program, QuantifierKind, SpecDecl, TypeExpr, UnaryOp};
use crate::builtins::BuiltinFn;
use crate::expr_utils::{format_expr_concise, free_vars, subst_expr};
use std::collections::{BTreeMap, BTreeSet};

/// Deepest chain of nested user calls that is unfolded before giving up.
const MAX_DEPTH: usize = 16;

/// An SMT uninterpreted function declaration required for a verified pure recursive `bil` function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UfDecl {
    pub name: String,
    pub params: Vec<TypeExpr>,
    pub ret_ty: TypeExpr,
}

/// Context controlling how `unfold_user_calls_with_context` treats recursive functions.
#[derive(Debug, Clone)]
pub struct UnfoldContext<'a> {
    /// Function whose own body/branches are currently being verified. Pre-seeding the unfolding
    /// stack with it causes direct recursive calls to immediately check `variant` decrease and
    /// apply the induction hypothesis (`ensures`).
    pub enclosing_fn: Option<&'a str>,
    /// Verified terminating, pure, deterministic recursive functions that callers and loop
    /// invariants may encode via SMT uninterpreted functions + one-step defining axioms.
    pub recursive_ufs: &'a BTreeSet<String>,
}

/// A VC with its user calls unfolded. `expr` mentions the `fresh` variables free; the VC holds iff
/// `expr` holds for every value of them.
#[derive(Debug, Clone, PartialEq)]
pub struct Unfolded {
    pub expr: Expr,
    pub fresh: Vec<(String, TypeExpr)>,
    pub uf_decls: Vec<UfDecl>,
}

/// Returns `vc` with every user-defined call unfolded, conjoined with the call-site contract checks.
/// Returns `None` when a call cannot be unfolded (recursion without a `variant`, too deep, or a
/// call under a quantifier whose checks cannot be expressed), leaving the obligation to the bounded
/// checker.
pub fn unfold_user_calls(program: &Program, vc: &Expr) -> Option<Unfolded> {
    let empty = BTreeSet::new();
    unfold_user_calls_with_context(
        program,
        vc,
        &UnfoldContext {
            enclosing_fn: None,
            recursive_ufs: &empty,
        },
    )
}

/// Like [`unfold_user_calls`], with an explicit [`UnfoldContext`] for enclosing-function induction
/// and SMT uninterpreted-function encoding of verified pure recursive functions.
pub fn unfold_user_calls_with_context(
    program: &Program,
    vc: &Expr,
    ctx: &UnfoldContext<'_>,
) -> Option<Unfolded> {
    let mut u = Unfolder {
        fns: BTreeMap::new(),
        specs: BTreeMap::new(),
        stack: Vec::new(),
        fresh: Vec::new(),
        recursive_ufs: ctx.recursive_ufs,
        uf_decls: Vec::new(),
        uf_decl_names: BTreeSet::new(),
        top_axioms: Vec::new(),
        seen_top_axioms: BTreeSet::new(),
        bound_vars: BTreeSet::new(),
        in_uf_def: false,
        enclosing_ret_ty: None,
    };
    for item in &program.items {
        match item {
            Item::FnDecl(f) => {
                u.fns.insert(f.name.as_str(), f);
            }
            Item::Spec(s) => {
                u.specs.insert(s.name.as_str(), s);
            }
            _ => {}
        }
    }
    if u.fns.is_empty() {
        return Some(Unfolded {
            expr: vc.clone(),
            fresh: Vec::new(),
            uf_decls: Vec::new(),
        });
    }
    if let Some(encl) = ctx.enclosing_fn {
        if let Some(&f) = u.fns.get(encl) {
            let id_map: BTreeMap<String, Expr> = f
                .params
                .iter()
                .map(|p| (p.name.clone(), Expr::Var(p.name.clone())))
                .collect();
            u.stack.push((f.name.as_str(), id_map));
            u.enclosing_ret_ty = Some(&f.ret_ty);
        }
    }
    let p = u.go(vc, None)?;
    let mut assume = p.assume;
    for ax in u.top_axioms.into_iter().rev() {
        assume = conj(ax, assume);
    }
    let expr = implies(assume, conj(p.safe, p.value));
    let used = free_vars(&expr);
    let fresh = u
        .fresh
        .into_iter()
        .filter(|(name, _)| used.contains(name))
        .collect();
    Some(Unfolded {
        expr,
        fresh,
        uf_decls: u.uf_decls,
    })
}

/// Returns `true` if `expr` contains a direct call to `name` anywhere in its syntax tree.
pub fn expr_calls_fn(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Call { func, args } => {
            func == name || args.iter().any(|a| expr_calls_fn(a, name))
        }
        Expr::Unary { expr: inner, .. } => expr_calls_fn(inner, name),
        Expr::Binary { left, right, .. } => {
            expr_calls_fn(left, name) || expr_calls_fn(right, name)
        }
        Expr::Quantifier { domain, body, .. } => {
            expr_calls_fn(domain, name) || expr_calls_fn(body, name)
        }
        Expr::IfFi { branches } => branches.iter().any(|b| {
            expr_calls_fn(&b.guard, name)
                || match &b.body {
                    GclBody::Expr(e) => expr_calls_fn(e, name),
                    GclBody::Updates(ups) => ups.iter().any(|(_, ue)| expr_calls_fn(ue, name)),
                    GclBody::Skip | GclBody::Abort => false,
                }
        }),
        Expr::DoOd {
            inits,
            invariant,
            variant,
            branches,
            then_expr,
        } => {
            inits.iter().any(|(_, e)| expr_calls_fn(e, name))
                || invariant.as_deref().is_some_and(|e| expr_calls_fn(e, name))
                || variant.as_deref().is_some_and(|e| expr_calls_fn(e, name))
                || branches.iter().any(|b| {
                    expr_calls_fn(&b.guard, name)
                        || match &b.body {
                            GclBody::Expr(e) => expr_calls_fn(e, name),
                            GclBody::Updates(ups) => {
                                ups.iter().any(|(_, ue)| expr_calls_fn(ue, name))
                            }
                            GclBody::Skip | GclBody::Abort => false,
                        }
                })
                || expr_calls_fn(then_expr, name)
        }
        Expr::Match { scrutinee, arms } => {
            expr_calls_fn(scrutinee, name)
                || arms.iter().any(|a| expr_calls_fn(&a.body, name))
        }
        Expr::RecordInit { fields, .. } => fields.iter().any(|(_, e)| expr_calls_fn(e, name)),
        Expr::RecordWith { base, updates } => {
            expr_calls_fn(base, name) || updates.iter().any(|(_, e)| expr_calls_fn(e, name))
        }
        Expr::FieldAccess { base, .. } => expr_calls_fn(base, name),
        Expr::List(items) => items.iter().any(|e| expr_calls_fn(e, name)),
        Expr::LetIn { value, body, .. } => {
            expr_calls_fn(value, name) || expr_calls_fn(body, name)
        }
        _ => false,
    }
}

/// Returns `true` if `expr` contains any function call (user or builtin).
pub fn expr_contains_call(expr: &Expr) -> bool {
    match expr {
        Expr::Call { .. } => true,
        Expr::Unary { expr: inner, .. } => expr_contains_call(inner),
        Expr::Binary { left, right, .. } => expr_contains_call(left) || expr_contains_call(right),
        Expr::Quantifier { domain, body, .. } => {
            expr_contains_call(domain) || expr_contains_call(body)
        }
        Expr::IfFi { branches } => branches.iter().any(|b| {
            expr_contains_call(&b.guard)
                || match &b.body {
                    GclBody::Expr(e) => expr_contains_call(e),
                    GclBody::Updates(ups) => ups.iter().any(|(_, ue)| expr_contains_call(ue)),
                    GclBody::Skip | GclBody::Abort => false,
                }
        }),
        Expr::DoOd {
            inits,
            invariant,
            variant,
            branches,
            then_expr,
        } => {
            inits.iter().any(|(_, e)| expr_contains_call(e))
                || invariant.as_deref().is_some_and(expr_contains_call)
                || variant.as_deref().is_some_and(expr_contains_call)
                || branches.iter().any(|b| {
                    expr_contains_call(&b.guard)
                        || match &b.body {
                            GclBody::Expr(e) => expr_contains_call(e),
                            GclBody::Updates(ups) => {
                                ups.iter().any(|(_, ue)| expr_contains_call(ue))
                            }
                            GclBody::Skip | GclBody::Abort => false,
                        }
                })
                || expr_contains_call(then_expr)
        }
        Expr::Match { scrutinee, arms } => {
            expr_contains_call(scrutinee) || arms.iter().any(|a| expr_contains_call(&a.body))
        }
        Expr::RecordInit { fields, .. } => fields.iter().any(|(_, e)| expr_contains_call(e)),
        Expr::RecordWith { base, updates } => {
            expr_contains_call(base) || updates.iter().any(|(_, e)| expr_contains_call(e))
        }
        Expr::FieldAccess { base, .. } => expr_contains_call(base),
        Expr::List(items) => items.iter().any(expr_contains_call),
        Expr::LetIn { value, body, .. } => expr_contains_call(value) || expr_contains_call(body),
        _ => false,
    }
}

/// Checks whether a function body is pure & deterministic in shape and collects all SMT VCs
/// required to prove that every `if..fi` in `f`'s body is total and pairwise disjoint under
/// `f.requires` (so its one-step defining axiom is guaranteed consistent).
/// Returns `None` if `f.body` contains impure/nondeterministic constructs, calls to functions
/// outside `BuiltinFn ∪ {f.name} ∪ allowed_callees`, or unused `let` bindings.
pub fn collect_pure_determinism_vcs(
    f: &FnDecl,
    allowed_callees: &BTreeSet<String>,
) -> Option<Vec<Expr>> {
    let pre = f.requires.clone().unwrap_or(Expr::Bool(true));
    let mut vcs = Vec::new();
    check_pure_body_shape(&f.body, &f.name, allowed_callees, &pre, true, &mut vcs)?;
    Some(vcs)
}

fn check_pure_body_shape(
    expr: &Expr,
    self_name: &str,
    allowed_callees: &BTreeSet<String>,
    path_cond: &Expr,
    allow_multi_if: bool,
    vcs: &mut Vec<Expr>,
) -> Option<()> {
    match expr {
        Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Var(_) => Some(()),
        Expr::Unary { expr: inner, .. } => {
            check_pure_body_shape(inner, self_name, allowed_callees, path_cond, false, vcs)
        }
        Expr::Binary { op, left, right } => {
            if matches!(op, BinOp::Range | BinOp::RangeInc | BinOp::In | BinOp::Pipe) {
                return None;
            }
            check_pure_body_shape(left, self_name, allowed_callees, path_cond, false, vcs)?;
            check_pure_body_shape(right, self_name, allowed_callees, path_cond, false, vcs)
        }
        Expr::FieldAccess { base, .. } => {
            check_pure_body_shape(base, self_name, allowed_callees, path_cond, false, vcs)
        }
        Expr::Call { func, args } => {
            if BuiltinFn::from_name(func).is_none()
                && func != self_name
                && !allowed_callees.contains(func)
            {
                return None;
            }
            for a in args {
                check_pure_body_shape(a, self_name, allowed_callees, path_cond, false, vcs)?;
            }
            Some(())
        }
        Expr::LetIn { name, value, body } => {
            if !free_vars(body).contains(name) {
                return None;
            }
            check_pure_body_shape(value, self_name, allowed_callees, path_cond, false, vcs)?;
            let mut inner_vcs = Vec::new();
            check_pure_body_shape(
                body,
                self_name,
                allowed_callees,
                path_cond,
                allow_multi_if,
                &mut inner_vcs,
            )?;
            for vc in inner_vcs {
                vcs.push(Expr::LetIn {
                    name: name.clone(),
                    value: value.clone(),
                    body: Box::new(vc),
                });
            }
            Some(())
        }
        Expr::IfFi { branches } => {
            if branches.is_empty() {
                return None;
            }
            if !allow_multi_if {
                // Inside an arithmetic/boolean subexpression, only 2-branch complementary `ite` is allowed.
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
                check_pure_body_shape(
                    &then_b.guard,
                    self_name,
                    allowed_callees,
                    path_cond,
                    false,
                    vcs,
                )?;
                check_pure_body_shape(
                    a,
                    self_name,
                    allowed_callees,
                    &conj(path_cond.clone(), then_b.guard.clone()),
                    false,
                    vcs,
                )?;
                return check_pure_body_shape(
                    b,
                    self_name,
                    allowed_callees,
                    &conj(path_cond.clone(), else_b.guard.clone()),
                    false,
                    vcs,
                );
            }

            let mut any_guard = Expr::Bool(false);
            for br in branches {
                check_pure_body_shape(
                    &br.guard,
                    self_name,
                    allowed_callees,
                    path_cond,
                    false,
                    vcs,
                )?;
                any_guard = disj(any_guard, br.guard.clone());
            }
            vcs.push(implies(path_cond.clone(), any_guard));
            for i in 0..branches.len() {
                for j in (i + 1)..branches.len() {
                    let overlap = conj(branches[i].guard.clone(), branches[j].guard.clone());
                    vcs.push(implies(path_cond.clone(), not(overlap)));
                }
            }
            for br in branches {
                match &br.body {
                    GclBody::Expr(e) => {
                        let branch_pc = conj(path_cond.clone(), br.guard.clone());
                        check_pure_body_shape(
                            e,
                            self_name,
                            allowed_callees,
                            &branch_pc,
                            true,
                            vcs,
                        )?;
                    }
                    GclBody::Abort | GclBody::Skip | GclBody::Updates(_) => return None,
                }
            }
            Some(())
        }
        _ => None,
    }
}

/// One unfolded expression: its `value`, the condition `safe` under which evaluating it raises no
/// contract violation, and the facts `assume` that define the fresh variables it introduced.
struct Part {
    value: Expr,
    safe: Expr,
    assume: Expr,
}

impl Part {
    fn pure(value: Expr) -> Part {
        Part {
            value,
            safe: Expr::Bool(true),
            assume: Expr::Bool(true),
        }
    }
}

struct Unfolder<'a> {
    fns: BTreeMap<&'a str, &'a FnDecl>,
    specs: BTreeMap<&'a str, &'a SpecDecl>,
    /// Active unfoldings, innermost last, with each one's parameter-to-argument map.
    stack: Vec<(&'a str, BTreeMap<String, Expr>)>,
    fresh: Vec<(String, TypeExpr)>,
    recursive_ufs: &'a BTreeSet<String>,
    uf_decls: Vec<UfDecl>,
    uf_decl_names: BTreeSet<String>,
    top_axioms: Vec<Expr>,
    seen_top_axioms: BTreeSet<String>,
    bound_vars: BTreeSet<String>,
    in_uf_def: bool,
    enclosing_ret_ty: Option<&'a TypeExpr>,
}

impl<'a> Unfolder<'a> {
    /// Unfolds `e`. `ty` is its type when known, which an `if..fi` needs for its fresh value.
    fn go(&mut self, e: &Expr, ty: Option<&TypeExpr>) -> Option<Part> {
        match e {
            Expr::Unary { op, expr } => {
                let p = self.go(expr, None)?;
                Some(Part {
                    value: Expr::Unary {
                        op: *op,
                        expr: Box::new(p.value),
                    },
                    ..p
                })
            }
            Expr::Binary { op, left, right } => {
                let l = self.go(left, None)?;
                let r = self.go(right, None)?;
                // The right operand of `&&`, `=>` and `||` is evaluated only when the left one
                // does not decide the result.
                let guard = match op {
                    BinOp::And | BinOp::Implies => Some(l.value.clone()),
                    BinOp::Or => Some(not(l.value.clone())),
                    _ => None,
                };
                let (safe, assume) = match guard {
                    Some(g) => (
                        conj(l.safe, implies(g.clone(), r.safe)),
                        conj(l.assume, implies(g, r.assume)),
                    ),
                    None => (conj(l.safe, r.safe), conj(l.assume, r.assume)),
                };
                Some(Part {
                    value: bin(*op, l.value, r.value),
                    safe,
                    assume,
                })
            }
            Expr::FieldAccess { base, field } => {
                let p = self.go(base, None)?;
                Some(Part {
                    value: Expr::FieldAccess {
                        base: Box::new(p.value),
                        field: field.clone(),
                    },
                    ..p
                })
            }
            Expr::LetIn { name, value, body } => {
                let val_ty = if name == "result" && **body == Expr::Bool(true) {
                    self.enclosing_ret_ty
                } else {
                    None
                };
                let v = self.go(value, val_ty)?;
                let had_var = !self.bound_vars.insert(name.clone());
                let b = self.go(body, ty);
                if !had_var {
                    self.bound_vars.remove(name);
                }
                let b = b?;
                let let_in = |x: Expr| {
                    if x == Expr::Bool(true) {
                        x
                    } else {
                        Expr::LetIn {
                            name: name.clone(),
                            value: Box::new(v.value.clone()),
                            body: Box::new(x),
                        }
                    }
                };
                Some(Part {
                    safe: conj(v.safe.clone(), let_in(b.safe)),
                    assume: conj(v.assume.clone(), let_in(b.assume)),
                    value: let_in(b.value),
                })
            }
            Expr::Quantifier {
                kind,
                var,
                domain,
                body,
            } => {
                let d = self.go(domain, None)?;
                let fresh_before = self.fresh.len();
                let had_var = !self.bound_vars.insert(var.clone());
                let b = self.go(body, None);
                if !had_var {
                    self.bound_vars.remove(var);
                }
                let b = b?;
                if b.safe != Expr::Bool(true) || self.fresh.len() != fresh_before {
                    return None;
                }
                let body_val = if b.assume == Expr::Bool(true) {
                    b.value
                } else {
                    match kind {
                        QuantifierKind::Forall => implies(b.assume, b.value),
                        QuantifierKind::Exists | QuantifierKind::Choose => conj(b.assume, b.value),
                    }
                };
                Some(Part {
                    value: Expr::Quantifier {
                        kind: kind.clone(),
                        var: var.clone(),
                        domain: Box::new(d.value),
                        body: Box::new(body_val),
                    },
                    ..d
                })
            }
            Expr::IfFi { branches } => {
                let ty = ty?;
                let r = self.fresh_var("if", ty);
                // All guards are evaluated first; at least one must hold.
                let mut safe = Expr::Bool(true);
                let mut assume = Expr::Bool(true);
                let mut any = Expr::Bool(false);
                let mut choice = Expr::Bool(false);
                let mut guarded = Vec::with_capacity(branches.len());
                for br in branches {
                    let g = self.go(&br.guard, None)?;
                    safe = conj(safe, g.safe);
                    assume = conj(assume, g.assume);
                    any = disj(any, g.value.clone());
                    guarded.push(g.value);
                }
                safe = conj(safe, any.clone());
                for (br, g) in branches.iter().zip(guarded) {
                    match &br.body {
                        GclBody::Expr(body) => {
                            let b = self.go(body, Some(ty))?;
                            safe = conj(safe, implies(g.clone(), b.safe));
                            assume = conj(assume, implies(g.clone(), b.assume));
                            choice = disj(choice, conj(g, bin(BinOp::Eq, r.clone(), b.value)));
                        }
                        GclBody::Abort => safe = conj(safe, not(g)),
                        GclBody::Skip | GclBody::Updates(_) => return None,
                    }
                }
                Some(Part {
                    value: r,
                    safe,
                    assume: conj(assume, implies(any, choice)),
                })
            }
            Expr::Call { func, args } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                let mut safe = Expr::Bool(true);
                let mut assume = Expr::Bool(true);
                for a in args {
                    let p = self.go(a, None)?;
                    arg_vals.push(p.value);
                    safe = conj(safe, p.safe);
                    assume = conj(assume, p.assume);
                }
                let callee = match self.fns.get(func.as_str()) {
                    Some(f) if BuiltinFn::from_name(func).is_none() => *f,
                    _ => {
                        let call = Expr::Call {
                            func: func.clone(),
                            args: arg_vals,
                        };
                        return Some(Part {
                            value: call,
                            safe,
                            assume,
                        });
                    }
                };
                let on_stack = self.stack.iter().any(|(n, _)| *n == callee.name);
                let is_recursive_uf = self.recursive_ufs.contains(&callee.name);
                let p = if is_recursive_uf && (self.in_uf_def || !on_stack) {
                    self.uf_call(callee, &arg_vals)?
                } else if on_stack {
                    self.abstract_call(callee, &arg_vals)?
                } else if self.stack.len() >= MAX_DEPTH {
                    return None;
                } else {
                    self.unfold_call(callee, &arg_vals)?
                };
                Some(Part {
                    value: p.value,
                    safe: conj(safe, p.safe),
                    assume: conj(assume, p.assume),
                })
            }
            // Literals and variables need no unfolding. Forms the SMT encoding rejects anyway
            // (`do..od`, `match`, records, lists) are left as-is.
            _ => Some(Part::pure(e.clone())),
        }
    }

    fn record_uf_decl(&mut self, f: &FnDecl) {
        if self.uf_decl_names.insert(f.name.clone()) {
            self.uf_decls.push(UfDecl {
                name: f.name.clone(),
                params: f.params.iter().map(|p| p.ty.clone()).collect(),
                ret_ty: f.ret_ty.clone(),
            });
        }
    }

    /// Encodes a call to a verified pure recursive function `f` as an SMT uninterpreted function
    /// application `fn_f(args)` with a one-step defining axiom and `f`'s proved `ensures`.
    fn uf_call(&mut self, f: &'a FnDecl, args: &[Expr]) -> Option<Part> {
        self.record_uf_decl(f);
        let call_expr = Expr::Call {
            func: f.name.clone(),
            args: args.to_vec(),
        };
        let (pre, post) = self.contract(f, args, &call_expr);
        let can_hoist = free_vars(&call_expr).is_disjoint(&self.bound_vars);

        if self.in_uf_def {
            // Inside another defining axiom: keep the call uninterpreted (no second-step
            // unfolding), and attach `f`'s proved `ensures` if any.
            let mut part = Part::pure(call_expr.clone());
            if !post.is_empty() {
                let ens_key = format!("ens:{}", format_expr_concise(&call_expr));
                if !can_hoist || self.seen_top_axioms.insert(ens_key) {
                    let mut entry = Expr::Bool(true);
                    for c in pre {
                        let p = self.go(&c, None)?;
                        entry = conj(entry, p.value);
                    }
                    let mut exit = Expr::Bool(true);
                    for c in post {
                        let p = self.go(&c, None)?;
                        exit = conj(exit, conj(p.assume, p.value));
                    }
                    let ax = implies(entry, exit);
                    if can_hoist {
                        self.top_axioms.push(ax);
                    } else {
                        part.assume = conj(part.assume, ax);
                    }
                }
            }
            return Some(part);
        }

        let mut part = Part::pure(call_expr.clone());
        let mut entry = Expr::Bool(true);
        for c in pre {
            let p = self.go(&c, None)?;
            part.safe = conj(part.safe, conj(p.safe, p.value.clone()));
            part.assume = conj(part.assume, p.assume);
            entry = conj(entry, p.value);
        }

        let def_key = format!("def:{}", format_expr_concise(&call_expr));
        if !can_hoist || self.seen_top_axioms.insert(def_key) {
            let map = param_map(f.params.iter().map(|p| &p.name), args);
            let prev_in_uf_def = self.in_uf_def;
            let fresh_before = self.fresh.len();
            self.in_uf_def = true;
            self.stack.push((f.name.as_str(), map.clone()));

            let def_body = subst_expr(&f.body, &map);
            let def_ax = self.defining_axiom_for(&call_expr, &def_body);

            let mut exit = Expr::Bool(true);
            let mut post_ok = true;
            for c in post {
                if let Some(p) = self.go(&c, None) {
                    if p.safe != Expr::Bool(true) {
                        post_ok = false;
                        break;
                    }
                    exit = conj(exit, conj(p.assume, p.value));
                } else {
                    post_ok = false;
                    break;
                }
            }

            self.stack.pop();
            self.in_uf_def = prev_in_uf_def;

            let def_ax = def_ax?;
            if !post_ok || self.fresh.len() != fresh_before {
                return None;
            }
            let full_ax = implies(entry, conj(def_ax, exit));
            if can_hoist {
                self.top_axioms.push(full_ax);
            } else {
                part.assume = conj(part.assume, full_ax);
            }
        }
        Some(part)
    }

    /// Builds a one-step defining equation `lhs == body`, splitting pure top-level `if..fi`
    /// branches into guarded implications `G_i => (lhs == body_i)`.
    fn defining_axiom_for(&mut self, lhs: &Expr, body: &Expr) -> Option<Expr> {
        match body {
            Expr::IfFi { branches } => {
                if branches.is_empty() {
                    return None;
                }
                let mut acc = Expr::Bool(true);
                for br in branches {
                    let g = self.go(&br.guard, None)?;
                    if g.safe != Expr::Bool(true) {
                        return None;
                    }
                    let b_ax = match &br.body {
                        GclBody::Expr(e) => self.defining_axiom_for(lhs, e)?,
                        GclBody::Abort | GclBody::Skip | GclBody::Updates(_) => return None,
                    };
                    acc = conj(acc, conj(g.assume, implies(g.value, b_ax)));
                }
                Some(acc)
            }
            Expr::LetIn { name, value, body } => {
                let v = self.go(value, None)?;
                if v.safe != Expr::Bool(true) {
                    return None;
                }
                let had_var = !self.bound_vars.insert(name.clone());
                let b_ax = self.defining_axiom_for(lhs, body);
                if !had_var {
                    self.bound_vars.remove(name);
                }
                let b_ax = b_ax?;
                Some(conj(
                    v.assume,
                    Expr::LetIn {
                        name: name.clone(),
                        value: Box::new(v.value),
                        body: Box::new(b_ax),
                    },
                ))
            }
            other => {
                let p = self.go(other, None)?;
                if p.safe != Expr::Bool(true) {
                    return None;
                }
                Some(conj(p.assume, bin(BinOp::Eq, lhs.clone(), p.value)))
            }
        }
    }

    fn fresh_var(&mut self, what: &str, ty: &TypeExpr) -> Expr {
        // `-` cannot appear in a bil identifier, so these never clash with program names.
        let name = format!("{}-{}", what, self.fresh.len() + 1);
        self.fresh.push((name.clone(), ty.clone()));
        Expr::Var(name)
    }

    /// Contract checks of a call: `f`'s requires and a refined spec's, then (on exit) its ensures
    /// and the spec's, each with parameters (and `result`) substituted.
    fn contract(&self, f: &FnDecl, args: &[Expr], result: &Expr) -> (Vec<Expr>, Vec<Expr>) {
        let map = param_map(f.params.iter().map(|p| &p.name), args);
        let spec = f
            .refines
            .as_deref()
            .and_then(|s| self.specs.get(s).copied());
        let spec_map = spec
            .map(|s| param_map(s.params.iter().map(|p| &p.name), args))
            .unwrap_or_default();
        let with_result = |m: &BTreeMap<String, Expr>| {
            let mut m = m.clone();
            m.insert("result".into(), result.clone());
            m
        };
        let mut pre = Vec::new();
        let mut post = Vec::new();
        if let Some(req) = &f.requires {
            pre.push(subst_expr(req, &map));
        }
        if let Some(sreq) = spec.and_then(|s| s.requires.as_ref()) {
            pre.push(subst_expr(sreq, &spec_map));
        }
        if let Some(ens) = &f.ensures {
            post.push(subst_expr(ens, &with_result(&map)));
        }
        if let Some(sens) = spec.and_then(|s| s.ensures.as_ref()) {
            post.push(subst_expr(sens, &with_result(&spec_map)));
        }
        (pre, post)
    }

    /// Unfolds `checks` in order, each one required to hold.
    fn check_all(&mut self, checks: Vec<Expr>, part: &mut Part) -> Option<()> {
        for c in checks {
            let p = self.go(&c, None)?;
            part.safe = conj(part.safe.clone(), conj(p.safe, p.value));
            part.assume = conj(part.assume.clone(), p.assume);
        }
        Some(())
    }

    /// Unfolds one call of `f` on already-unfolded `args`, in the order `eval.rs` checks it:
    /// requires, refined spec requires, body, ensures, refined spec ensures.
    fn unfold_call(&mut self, f: &'a FnDecl, args: &[Expr]) -> Option<Part> {
        let map = param_map(f.params.iter().map(|p| &p.name), args);
        self.stack.push((f.name.as_str(), map.clone()));
        let mut part = Part::pure(Expr::Bool(true));
        let (pre, _) = self.contract(f, args, &Expr::Bool(true));
        self.check_all(pre, &mut part)?;
        let body = self.go(&subst_expr(&f.body, &map), Some(&f.ret_ty))?;
        part.safe = conj(part.safe, body.safe);
        part.assume = conj(part.assume, body.assume);
        let (_, post) = self.contract(f, args, &body.value);
        self.check_all(post, &mut part)?;
        self.stack.pop();
        part.value = body.value;
        Some(part)
    }

    /// Replaces a recursive call of `f` by a fresh value satisfying `f`'s ensures, after checking
    /// its requires and that `f`'s variant decreases from the enclosing activation of `f`.
    fn abstract_call(&mut self, f: &'a FnDecl, args: &[Expr]) -> Option<Part> {
        let variant = f.variant.as_ref()?;
        let outer = &self.stack.iter().rev().find(|(n, _)| *n == f.name)?.1;
        let before = subst_expr(variant, outer);
        let after = subst_expr(variant, &param_map(f.params.iter().map(|p| &p.name), args));
        let decreases = conj(
            bin(BinOp::Le, Expr::Int(0), before.clone()),
            bin(BinOp::Lt, after, before),
        );

        let result = self.fresh_var(&format!("ret-{}", f.name), &f.ret_ty);
        let (mut pre, post) = self.contract(f, args, &result);
        pre.push(decreases);
        let mut part = Part::pure(result);
        let mut entry = Expr::Bool(true);
        for c in pre {
            let p = self.go(&c, None)?;
            part.safe = conj(part.safe, conj(p.safe, p.value.clone()));
            part.assume = conj(part.assume, p.assume);
            entry = conj(entry, p.value);
        }
        // The ensures is assumed, not checked: the callee's own obligation proves it.
        let mut exit = Expr::Bool(true);
        for c in post {
            let p = self.go(&c, None)?;
            exit = conj(exit, conj(p.assume, p.value));
        }
        part.assume = conj(part.assume, implies(entry, exit));
        Some(part)
    }
}

fn param_map<'n>(names: impl Iterator<Item = &'n String>, args: &[Expr]) -> BTreeMap<String, Expr> {
    names.cloned().zip(args.iter().cloned()).collect()
}

fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
    Expr::Binary {
        op,
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn conj(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Bool(true), _) => b,
        (_, Expr::Bool(true)) => a,
        _ => bin(BinOp::And, a, b),
    }
}

fn implies(a: Expr, b: Expr) -> Expr {
    if b == Expr::Bool(true) || a == Expr::Bool(true) {
        return b;
    }
    if let Expr::Binary {
        op: BinOp::Implies,
        left,
        right,
    } = b
    {
        return bin(BinOp::Implies, conj(a, *left), *right);
    }
    bin(BinOp::Implies, a, b)
}

fn disj(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Bool(false), _) => b,
        (_, Expr::Bool(false)) => a,
        _ => bin(BinOp::Or, a, b),
    }
}

fn not(a: Expr) -> Expr {
    Expr::Unary {
        op: UnaryOp::Not,
        expr: Box::new(a),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn program(src: &str) -> Program {
        crate::parse_source(src).expect("parse")
    }

    #[test]
    fn unfolds_call_and_adds_contract_checks() {
        let p = program(
            "fn dbl(x: Int) -> Int requires x >= 0 ensures result >= x = x + x\n\
             fn quad(y: Int) -> Int requires y >= 0 ensures result >= 0 = dbl(dbl(y))\n",
        );
        let vc = Expr::Call {
            func: "quad".into(),
            args: vec![Expr::Var("n".into())],
        };
        let out = crate::expr_utils::format_expr_concise(&unfold_user_calls(&p, &vc).unwrap().expr);
        assert!(!out.contains("dbl(") && !out.contains("quad("), "{out}");
        assert!(out.contains("n >= 0"), "callee requires must be checked: {out}");
    }

    #[test]
    fn recursion_is_not_unfolded() {
        let p = program("fn f(x: Int) -> Int = f(x)\n");
        let vc = Expr::Call {
            func: "f".into(),
            args: vec![Expr::Int(1)],
        };
        assert_eq!(unfold_user_calls(&p, &vc), None);
    }

    #[test]
    fn checks_after_short_circuit_are_guarded() {
        let p = program("fn pos(x: Int) -> Bool requires x > 0 = x > 0\n");
        // `b && pos(x)` only calls `pos` when `b` holds.
        let vc = bin(
            BinOp::And,
            Expr::Var("b".into()),
            Expr::Call {
                func: "pos".into(),
                args: vec![Expr::Var("x".into())],
            },
        );
        let out = unfold_user_calls(&p, &vc).unwrap();
        let s = crate::expr_utils::format_expr_concise(&out.expr);
        assert!(s.contains("b => "), "{s}");
    }

    #[test]
    fn recursive_call_uses_contract_only_with_a_variant() {
        let body = "if n == 0 -> 0 [] n > 0 -> f(n - 1) fi";
        let call = Expr::Call {
            func: "f".into(),
            args: vec![Expr::Var("m".into())],
        };
        let without = program(&format!(
            "fn f(n: Int) -> Int requires n >= 0 ensures result >= 0 = {body}\n"
        ));
        assert_eq!(unfold_user_calls(&without, &call), None);

        let with = program(&format!(
            "fn f(n: Int) -> Int requires n >= 0 ensures result >= 0 variant n = {body}\n"
        ));
        let out = unfold_user_calls(&with, &call).unwrap();
        let names: Vec<&str> = out.fresh.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["if-1", "ret-f-2"]);
        let s = crate::expr_utils::format_expr_concise(&out.expr);
        // The variant check compares the inner call with the unfolded activation.
        assert!(s.contains("(0 <= m)") && s.contains("((m - 1) < m)"), "{s}");
    }
}

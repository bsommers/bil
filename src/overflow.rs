//! `--int64` overflow safety (`SOL-204`, `docs/SEMANTICS.md` 1.3).
//!
//! The other obligations reason over unbounded SMT `Int`. These say that every `i64` operation the
//! runtime would perform, contract checks included, stays in range (and does not divide by zero),
//! so an overflow is a counterexample and never an excluded model. They are ordinary
//! verification conditions, so the bounded checker and every prover see the same formula.

use std::collections::BTreeMap;

use crate::ast::*;
use crate::expr_utils::subst_expr;
use crate::ontology::OntologyRegistry;

/// One condition and the loop state variables it is quantified over (besides the parameters).
pub(crate) type SafetyVc = (Vec<Param>, Expr);

fn truth() -> Expr {
    Expr::Bool(true)
}

fn bin(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr::Binary {
        op,
        left: Box::new(left),
        right: Box::new(right),
    }
}

fn and(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (Expr::Bool(true), x) | (x, Expr::Bool(true)) => x,
        (a, b) => bin(BinOp::And, a, b),
    }
}

fn all(items: impl IntoIterator<Item = Expr>) -> Expr {
    items.into_iter().fold(truth(), and)
}

fn implies(a: Expr, b: Expr) -> Expr {
    match (a, b) {
        (_, Expr::Bool(true)) => truth(),
        (Expr::Bool(true), b) => b,
        (a, b) => bin(BinOp::Implies, a, b),
    }
}

fn let_in(name: &str, value: Expr, body: Expr) -> Expr {
    if body == truth() {
        return body;
    }
    Expr::LetIn {
        name: name.to_string(),
        value: Box::new(value),
        body: Box::new(body),
    }
}

fn in_range(e: Expr) -> Expr {
    and(
        bin(BinOp::Ge, e.clone(), Expr::Int(i64::MIN)),
        bin(BinOp::Le, e, Expr::Int(i64::MAX)),
    )
}

fn is_int(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(n) if n == "Int" || n == "Integer")
}

/// The range assumption for what a condition is quantified over: `Int` variables and the `Int`
/// fields of concept-typed ones.
pub(crate) fn assume_ranges<'a>(
    params: impl IntoIterator<Item = &'a Param>,
    ontology: &OntologyRegistry,
    vc: Expr,
) -> Expr {
    let mut ranges = Vec::new();
    for p in params {
        let var = Expr::Var(p.name.clone());
        if is_int(&p.ty) {
            ranges.push(in_range(var));
            continue;
        }
        let TypeExpr::Named(n) = &p.ty else { continue };
        for (field, ty) in ontology.concepts.get(n).iter().flat_map(|c| &c.all_fields) {
            if is_int(ty) {
                ranges.push(in_range(Expr::FieldAccess {
                    base: Box::new(var.clone()),
                    field: field.clone(),
                }));
            }
        }
    }
    implies(all(ranges), vc)
}

/// The condition under which evaluating `e` raises no arithmetic error. `None` when this cannot
/// be expressed, which leaves the function unproved.
fn safe(e: &Expr) -> Option<Expr> {
    let list = |es: &[Expr]| -> Option<Expr> {
        Some(all(es.iter().map(safe).collect::<Option<Vec<_>>>()?))
    };
    Some(match e {
        Expr::Int(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Var(_) | Expr::Placeholder => truth(),
        Expr::Float(_) => return None,
        Expr::Unary { op, expr } => match op {
            UnaryOp::Not => safe(expr)?,
            UnaryOp::Neg => and(
                safe(expr)?,
                bin(BinOp::Neq, (**expr).clone(), Expr::Int(i64::MIN)),
            ),
        },
        Expr::Binary { op, left, right } => {
            let (a, b) = ((**left).clone(), (**right).clone());
            let (sa, sb) = (safe(left)?, safe(right)?);
            match op {
                // Short-circuit operators evaluate the right side only sometimes.
                BinOp::And | BinOp::Implies => and(sa, implies(a, sb)),
                BinOp::Or => {
                    if sb == truth() {
                        sa
                    } else {
                        and(sa, bin(BinOp::Or, a, sb))
                    }
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul => {
                    all([sa, sb, in_range(bin(*op, a, b))])
                }
                BinOp::Div | BinOp::Mod => {
                    let min_by_minus_one = and(
                        bin(BinOp::Eq, a, Expr::Int(i64::MIN)),
                        bin(BinOp::Eq, b.clone(), Expr::Int(-1)),
                    );
                    all([
                        sa,
                        sb,
                        bin(BinOp::Neq, b, Expr::Int(0)),
                        Expr::Unary {
                            op: UnaryOp::Not,
                            expr: Box::new(min_by_minus_one),
                        },
                    ])
                }
                BinOp::Pipe => return None,
                _ => and(sa, sb),
            }
        }
        Expr::Quantifier { domain, body, .. } => {
            if safe(body)? != truth() {
                return None;
            }
            safe(domain)?
        }
        Expr::IfFi { branches } => {
            let mut parts = Vec::new();
            for br in branches {
                let body = match &br.body {
                    GclBody::Expr(e) => safe(e)?,
                    GclBody::Updates(ups) => all(ups
                        .iter()
                        .map(|(_, e)| safe(e))
                        .collect::<Option<Vec<_>>>()?),
                    GclBody::Skip | GclBody::Abort => truth(),
                };
                parts.push(safe(&br.guard)?);
                parts.push(implies(br.guard.clone(), body));
            }
            all(parts)
        }
        // Loops are handled by `conditions`; one nested in an expression has no state here.
        Expr::DoOd { .. } => return None,
        Expr::Match { scrutinee, arms } => {
            let mut safe_arms = Vec::with_capacity(arms.len());
            let mut trivial = true;
            for arm in arms {
                let body = safe(&arm.body)?;
                trivial &= body == truth();
                safe_arms.push(MatchArm {
                    pattern: arm.pattern.clone(),
                    body,
                });
            }
            let arms_safe = if trivial {
                truth()
            } else {
                Expr::Match {
                    scrutinee: scrutinee.clone(),
                    arms: safe_arms,
                }
            };
            and(safe(scrutinee)?, arms_safe)
        }
        Expr::RecordInit { fields, .. } => all(fields
            .iter()
            .map(|(_, e)| safe(e))
            .collect::<Option<Vec<_>>>()?),
        Expr::RecordWith { base, updates } => and(
            safe(base)?,
            all(updates
                .iter()
                .map(|(_, e)| safe(e))
                .collect::<Option<Vec<_>>>()?),
        ),
        Expr::FieldAccess { base, .. } => safe(base)?,
        Expr::Call { func, args } => {
            let args_safe = list(args)?;
            match (func.as_str(), args.as_slice()) {
                ("abs", [a]) => and(args_safe, bin(BinOp::Neq, a.clone(), Expr::Int(i64::MIN))),
                ("abs" | "sum" | "rat" | "num" | "den", _) => return None,
                _ => args_safe,
            }
        }
        Expr::List(items) => list(items)?,
        Expr::LetIn { name, value, body } => {
            and(safe(value)?, let_in(name, (**value).clone(), safe(body)?))
        }
    })
}

/// Evaluates `bindings` in order, then `inner` in their scope.
fn under(bindings: &[(String, Expr)], inner: Expr) -> Option<Expr> {
    let mut out = inner;
    for (name, value) in bindings.iter().rev() {
        out = and(safe(value)?, let_in(name, value.clone(), out));
    }
    Some(out)
}

/// Safety of each `(requires, ensures)` contract once `result` is `value`.
fn ensures_safe(contracts: &[(Expr, Expr)], value: &Expr) -> Option<Expr> {
    let mut parts = Vec::new();
    for (_, ens) in contracts {
        parts.push(safe(ens)?);
    }
    Some(let_in("result", value.clone(), all(parts)))
}

/// The overflow conditions of one function. `contracts` holds its `(requires, ensures)` pair and
/// that of the spec it refines, all of which the runtime evaluates. `state` gives the types of a
/// top-level loop's variables.
pub(crate) fn conditions(
    f: &FnDecl,
    contracts: &[(Expr, Expr)],
    state: &[Param],
) -> Option<Vec<SafetyVc>> {
    let pre = f.requires.clone().unwrap_or_else(truth);
    let mut pre_safe = Vec::new();
    for (req, _) in contracts {
        pre_safe.push(safe(req)?);
    }
    let pre_safe = all(pre_safe);

    let mut lets = Vec::new();
    let mut body = &f.body;
    while let Expr::LetIn {
        name,
        value,
        body: rest,
    } = body
    {
        lets.push((name.clone(), (**value).clone()));
        body = rest;
    }

    let mut out: Vec<SafetyVc> = Vec::new();
    let mut push = |params: Vec<Param>, vc: Expr| {
        if vc != truth() {
            out.push((params, vc));
        }
    };

    // A top-level `if..fi` is split by branch, like the other obligations: the SMT encoding
    // cannot always bind a whole `if..fi` to `result`.
    if let Expr::IfFi { branches } = body {
        let mut guards_safe = Vec::new();
        for br in branches {
            guards_safe.push(safe(&br.guard)?);
        }
        let entry = under(&lets, all(guards_safe))?;
        push(Vec::new(), and(pre_safe, implies(pre.clone(), entry)));
        for br in branches {
            let GclBody::Expr(value) = &br.body else {
                continue;
            };
            let run = and(safe(value)?, ensures_safe(contracts, value)?);
            let taken = under(&lets, implies(br.guard.clone(), run))?;
            push(Vec::new(), implies(pre.clone(), taken));
        }
        return Some(out);
    }

    let Expr::DoOd {
        inits,
        invariant,
        variant,
        branches,
        then_expr,
    } = body
    else {
        let run = and(
            safe(&f.body)?,
            ensures_safe(contracts, &f.body)?,
        );
        push(Vec::new(), and(pre_safe, implies(pre, run)));
        return Some(out);
    };

    let inv = invariant.as_deref().cloned().unwrap_or_else(truth);
    let inv_safe = safe(&inv)?;
    let variant_safe = match variant {
        Some(v) => safe(v)?,
        None => truth(),
    };

    // Entry: the bindings, the initialisers in order, then the first invariant check.
    let mut init_chain = lets.clone();
    init_chain.extend(inits.iter().cloned());
    let entry = under(&init_chain, inv_safe.clone())?;
    push(Vec::new(), and(pre_safe, implies(pre.clone(), entry)));

    let default_var = inits.first().map(|(n, _)| n.clone());
    // At the loop head a loop variable shadows a binding of the same name, and premises that
    // mention the other bindings need them in scope.
    lets.retain(|(n, _)| !state.iter().any(|p| &p.name == n));
    let scoped = |e: Expr| {
        lets.iter()
            .rev()
            .fold(e, |acc, (n, v)| let_in(n, v.clone(), acc))
    };
    let at_head = and(pre.clone(), inv);
    let mut guards_safe = Vec::new();
    for br in branches {
        guards_safe.push(safe(&br.guard)?);
    }
    let guards_safe = all(guards_safe);
    push(
        state.to_vec(),
        implies(scoped(at_head.clone()), under(&lets, guards_safe)?),
    );

    for br in branches {
        let updates: Vec<(String, Expr)> = match &br.body {
            GclBody::Updates(ups) => ups.clone(),
            GclBody::Expr(e) => default_var
                .iter()
                .map(|v| (v.clone(), e.clone()))
                .collect(),
            GclBody::Skip | GclBody::Abort => Vec::new(),
        };
        let map: BTreeMap<String, Expr> = updates.iter().cloned().collect();
        let mut update_safe = Vec::new();
        for (_, e) in &updates {
            update_safe.push(safe(e)?);
        }
        // The invariant and variant are re-evaluated on the state the branch produces.
        let step = all([
            variant_safe.clone(),
            all(update_safe),
            subst_expr(&inv_safe, &map),
            subst_expr(&variant_safe, &map),
        ]);
        push(
            state.to_vec(),
            implies(
                scoped(and(at_head.clone(), br.guard.clone())),
                under(&lets, step)?,
            ),
        );
    }

    let exit = branches.iter().fold(at_head, |acc, br| {
        and(
            acc,
            Expr::Unary {
                op: UnaryOp::Not,
                expr: Box::new(br.guard.clone()),
            },
        )
    });
    let finish = and(safe(then_expr)?, ensures_safe(contracts, then_expr)?);
    push(state.to_vec(), implies(scoped(exit), under(&lets, finish)?));
    Some(out)
}

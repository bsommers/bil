use crate::ast::*;
use crate::ontology::OntologyRegistry;
use std::collections::{BTreeMap, BTreeSet};

/// Emits Verus (`verus! { ... }`) Rust verification code from a checked `.bil` program.
/// Bridges OntoLogic concepts/axioms, Dijkstra GCL (`if..fi`, `do..od`), `spec`/`refines`,
/// and `system` state machines directly to Verus's `spec fn`, `proof`, and `exec fn` model.
pub fn emit_verus_rust(program: &Program, ontology: &OntologyRegistry) -> String {
    VerusEmitter::new(program, ontology).emit_program(program)
}

struct VerusEmitter<'a> {
    ontology: &'a OntologyRegistry,
    adts: BTreeMap<String, &'a AdtDecl>,
    /// User fns with a spec twin (`spec_<name>`), mapped to which params are `Int` (the twin
    /// takes `int`, so spec-context call sites cast those arguments).
    spec_twins: BTreeMap<String, Vec<bool>>,
    /// The enclosing fn's `requires`, restated on its loops: Verus does not carry preconditions into `while` invariants.
    fn_requires: Option<String>,
    /// Names of user-declared `fn`s, which shadow the built-in `max`/`min`/`abs` helpers.
    user_fns: Vec<String>,
    /// Variant name -> owning enum, so `Soak` is emitted as `Phase::Soak` (Rust has no bare variants).
    variant_owner: BTreeMap<String, String>,
    /// Variant name -> payload type expressions, for pattern binding type inference.
    variant_payloads: BTreeMap<String, Vec<TypeExpr>>,
    /// Return types of user `fn` and `spec` declarations.
    fn_ret_types: BTreeMap<String, TypeExpr>,
    /// Scoped lexical type bindings for active parameters, `let`s, loop vars, and pattern vars.
    var_types: BTreeMap<String, TypeExpr>,
}

impl<'a> VerusEmitter<'a> {
    fn new(program: &'a Program, ontology: &'a OntologyRegistry) -> Self {
        let mut adts = BTreeMap::new();
        let mut user_fns = Vec::new();
        let mut variant_owner = BTreeMap::new();
        let mut variant_payloads = BTreeMap::new();
        let mut fn_ret_types = BTreeMap::new();

        for item in &program.items {
            match item {
                Item::TypeDecl(adt) => {
                    adts.insert(adt.name.clone(), adt);
                    for v in &adt.variants {
                        variant_owner.insert(v.name.clone(), adt.name.clone());
                        variant_payloads.insert(v.name.clone(), v.payload.clone());
                    }
                }
                Item::FnDecl(f) => {
                    user_fns.push(f.name.clone());
                    fn_ret_types.insert(f.name.clone(), f.ret_ty.clone());
                }
                Item::Spec(sp) => {
                    fn_ret_types.insert(sp.name.clone(), sp.ret_ty.clone());
                }
                _ => {}
            }
        }

        let mut emitter = Self {
            ontology,
            adts,
            spec_twins: BTreeMap::new(),
            fn_requires: None,
            user_fns,
            variant_owner,
            variant_payloads,
            fn_ret_types,
            var_types: BTreeMap::new(),
        };

        for item in &program.items {
            if let Item::FnDecl(f) = item {
                if emitter.has_spec_twin(f) {
                    emitter.spec_twins.insert(
                        f.name.clone(),
                        f.params.iter().map(|p| is_int_ty(&p.ty)).collect(),
                    );
                }
            } else if let Item::Let(l) = item {
                if let Some(ty) = l.ty.clone().or_else(|| emitter.infer_type_expr(&l.value)) {
                    emitter.var_types.insert(l.name.clone(), ty);
                }
            }
        }
        emitter
    }

    fn with_bindings<R>(
        &mut self,
        bindings: Vec<(String, TypeExpr)>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let saved = self.var_types.clone();
        for (k, v) in bindings {
            self.var_types.insert(k, v);
        }
        let res = f(self);
        self.var_types = saved;
        res
    }

    fn qualify_variant(&self, name: &str) -> String {
        match self.variant_owner.get(name) {
            Some(owner) => format!("{owner}::{name}"),
            None => name.to_string(),
        }
    }

    fn is_copy_ty(&self, ty: &TypeExpr, visiting: &mut BTreeSet<String>) -> bool {
        match ty {
            TypeExpr::Named(n) => match n.as_str() {
                "Int" | "Integer" | "Float" | "Double" | "Bool" | "Boolean" | "Unit" => true,
                "String" | "Str" => false,
                other => {
                    if !visiting.insert(other.to_string()) {
                        return true;
                    }
                    let res = if let Some(cinfo) = self.ontology.concepts.get(other) {
                        cinfo
                            .all_fields
                            .values()
                            .all(|ft| self.is_copy_ty(ft, visiting))
                    } else if let Some(adt) = self.adts.get(other) {
                        adt.variants
                            .iter()
                            .all(|v| v.payload.iter().all(|pt| self.is_copy_ty(pt, visiting)))
                    } else {
                        false
                    };
                    visiting.remove(other);
                    res
                }
            },
            TypeExpr::List(_) | TypeExpr::Map(_, _) => false,
            TypeExpr::Fn(_, _) => true,
        }
    }

    fn is_structural_ty(&self, ty: &TypeExpr, visiting: &mut BTreeSet<String>) -> bool {
        match ty {
            TypeExpr::Named(n) => match n.as_str() {
                "Int" | "Integer" | "Bool" | "Boolean" | "Unit" => true,
                "String" | "Str" | "Float" | "Double" => false,
                other => {
                    if !visiting.insert(other.to_string()) {
                        return true;
                    }
                    let res = if let Some(cinfo) = self.ontology.concepts.get(other) {
                        cinfo
                            .all_fields
                            .values()
                            .all(|ft| self.is_structural_ty(ft, visiting))
                    } else if let Some(adt) = self.adts.get(other) {
                        adt.variants.iter().all(|v| {
                            v.payload
                                .iter()
                                .all(|pt| self.is_structural_ty(pt, visiting))
                        })
                    } else {
                        false
                    };
                    visiting.remove(other);
                    res
                }
            },
            TypeExpr::List(_) | TypeExpr::Map(_, _) | TypeExpr::Fn(_, _) => false,
        }
    }

    fn derives_for(&self, name: &str) -> String {
        let ty = TypeExpr::Named(name.to_string());
        let structural = self.is_structural_ty(&ty, &mut BTreeSet::new());
        let copy = self.is_copy_ty(&ty, &mut BTreeSet::new());
        let mut traits = vec!["PartialEq", "Eq"];
        if structural {
            traits.push("Structural");
        }
        traits.push("Clone");
        if copy {
            traits.push("Copy");
        }
        traits.join(", ")
    }

    fn has_spec_twin(&self, f: &FnDecl) -> bool {
        if mentions_collection(&f.ret_ty) || f.params.iter().any(|p| mentions_collection(&p.ty)) {
            return false;
        }
        expr_supports_spec_twin(&f.body)
    }

    fn emit_program(&mut self, program: &Program) -> String {
        let mut out = String::new();
        out.push_str(
            "// Auto-generated by `bil emit-verus` — Verus Provably Correct Rust Backend\n",
        );
        out.push_str("use vstd::prelude::*;\n\n");
        out.push_str("verus! {\n\n");

        // 1. Emit OntoLogic Concepts as Rust structs with inherited fields
        for (cname, cinfo) in &self.ontology.concepts {
            let derives = self.derives_for(cname);
            out.push_str(&format!("#[derive({derives})]\n"));
            out.push_str(&format!("pub struct {} {{\n", cname));
            for (fname, fty) in &cinfo.all_fields {
                out.push_str(&format!("    pub {}: {},\n", fname, verus_type(fty)));
            }
            out.push_str("}\n\n");
        }

        // 2. Emit Algebraic Data Types (ADTs)
        for item in &program.items {
            if let Item::TypeDecl(adt) = item {
                let derives = self.derives_for(&adt.name);
                out.push_str(&format!("#[derive({derives})]\n"));
                out.push_str(&format!("pub enum {} {{\n", adt.name));
                for v in &adt.variants {
                    if v.payload.is_empty() {
                        out.push_str(&format!("    {},\n", v.name));
                    } else {
                        let p: Vec<String> = v.payload.iter().map(verus_type).collect();
                        out.push_str(&format!("    {}({}),\n", v.name, p.join(", ")));
                    }
                }
                out.push_str("}\n\n");
            }
        }

        // Built-in numeric helpers the `.bil` expression language provides; skipped when user-defined.
        // Spec contexts call `spec_*` (unbounded int); exec bodies call the i64 exec fns.
        let builtins = [
            (
                "max",
                "pub open spec fn spec_max(a: int, b: int) -> int {\n    if a >= b { a } else { b }\n}\n\n\
                 pub fn max(a: i64, b: i64) -> (r: i64)\n    ensures r == spec_max(a as int, b as int),\n{\n    if a >= b { a } else { b }\n}\n\n",
            ),
            (
                "min",
                "pub open spec fn spec_min(a: int, b: int) -> int {\n    if a <= b { a } else { b }\n}\n\n\
                 pub fn min(a: i64, b: i64) -> (r: i64)\n    ensures r == spec_min(a as int, b as int),\n{\n    if a <= b { a } else { b }\n}\n\n",
            ),
            (
                "abs",
                "pub open spec fn spec_abs(a: int) -> int {\n    if a >= 0 { a } else { -a }\n}\n\n\
                 pub fn abs(a: i64) -> (r: i64)\n    requires a > i64::MIN,\n    ensures r == spec_abs(a as int),\n{\n    if a >= 0 { a } else { -a }\n}\n\n",
            ),
        ];
        for (name, src) in builtins {
            if !self.user_fns.iter().any(|u| u == name) {
                out.push_str(src);
            }
        }

        // 3. Emit OntoLogic Axioms as Verus `open spec fn` predicates
        for item in &program.items {
            if let Item::Axiom(ax) = item {
                match &ax.formula {
                    Expr::Quantifier {
                        kind: QuantifierKind::Forall,
                        var,
                        domain,
                        body,
                    } => {
                        let dom_ty = match &**domain {
                            Expr::Var(c) if self.ontology.concepts.contains_key(c) => c.clone(),
                            _ => "Int".to_string(),
                        };
                        let rust_dom_ty = if dom_ty == "Int" {
                            "i64".to_string()
                        } else {
                            dom_ty.clone()
                        };
                        let body_s = self
                            .with_bindings(vec![(var.clone(), TypeExpr::Named(dom_ty))], |this| {
                                this.verus_expr(body, true)
                            });
                        out.push_str(&format!(
                            "pub open spec fn axiom_{}({}: {}) -> bool {{\n    {}\n}}\n\n",
                            ax.name, var, rust_dom_ty, body_s
                        ));
                    }
                    other => {
                        out.push_str(&format!(
                            "pub open spec fn axiom_{}() -> bool {{\n    {}\n}}\n\n",
                            ax.name,
                            self.verus_expr(other, true)
                        ));
                    }
                }
            }
        }

        // 4. Emit Abstract Specifications (`spec`) as Verus `open spec fn` contracts
        for item in &program.items {
            if let Item::Spec(sp) = item {
                let mut params: Vec<String> = sp
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, verus_type(&p.ty)))
                    .collect();
                params.push(format!("result: {}", verus_type(&sp.ret_ty)));

                let mut bindings: Vec<(String, TypeExpr)> = sp
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect();
                bindings.push(("result".into(), sp.ret_ty.clone()));

                let (req, ens) = self.with_bindings(bindings, |this| {
                    let req = sp
                        .requires
                        .as_ref()
                        .map(|e| this.verus_expr(e, true))
                        .unwrap_or_else(|| "true".into());
                    let ens = sp
                        .ensures
                        .as_ref()
                        .map(|e| this.verus_expr(e, true))
                        .unwrap_or_else(|| "true".into());
                    (req, ens)
                });

                out.push_str(&format!(
                    "pub open spec fn {}_contract({}) -> bool {{\n    ({}) ==> ({})\n}}\n\n",
                    sp.name,
                    params.join(", "),
                    req,
                    ens
                ));
            }
        }

        // 4b. Emit Verus Ghost Proof Lemmas (`proof`) as `pub proof fn`
        for item in &program.items {
            if let Item::Proof(pr) = item {
                let params: Vec<String> = pr
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, verus_type(&p.ty)))
                    .collect();
                let bindings: Vec<(String, TypeExpr)> = pr
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect();
                self.with_bindings(bindings, |this| {
                    out.push_str(&format!(
                        "pub proof fn {}({})\n",
                        pr.name,
                        params.join(", ")
                    ));
                    if let Some(req) = &pr.requires {
                        out.push_str(&format!(
                            "    requires\n        {},\n",
                            this.verus_expr(req, true)
                        ));
                    }
                    out.push_str(&format!(
                        "    ensures\n        {},\n",
                        this.verus_expr(&pr.ensures, true)
                    ));
                    if let Some(body) = &pr.body {
                        out.push_str(&format!(
                            "{{\n    assert({});\n}}\n\n",
                            this.verus_expr(body, true)
                        ));
                    } else {
                        out.push_str("{\n}\n\n");
                    }
                });
            }
        }

        // 5. Emit Verified Functions (`fn`) with `requires`, `ensures`, `refines`, and GCL bodies
        for item in &program.items {
            if let Item::FnDecl(f) = item {
                let params: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, verus_type(&p.ty)))
                    .collect();
                let mut fn_bindings: Vec<(String, TypeExpr)> = f
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect();
                fn_bindings.push(("result".into(), f.ret_ty.clone()));

                let has_twin = self.has_spec_twin(f);
                if has_twin {
                    let tparams: Vec<String> = f
                        .params
                        .iter()
                        .map(|p| format!("{}: {}", p.name, spec_ty(&p.ty)))
                        .collect();
                    let body_str = self.with_bindings(fn_bindings.clone(), |this| {
                        let s = this.verus_expr(&f.body, true);
                        if is_int_ty(&f.ret_ty) {
                            format!("({s}) as int")
                        } else {
                            s
                        }
                    });
                    out.push_str(&format!(
                        "pub open spec fn spec_{}({}) -> {} {{\n    {}\n}}\n\n",
                        f.name,
                        tparams.join(", "),
                        spec_ty(&f.ret_ty),
                        body_str
                    ));
                }

                out.push_str(&format!(
                    "pub fn {}({}) -> (result: {})\n",
                    f.name,
                    params.join(", "),
                    verus_type(&f.ret_ty)
                ));
                self.with_bindings(fn_bindings, |this| {
                    this.fn_requires = f.requires.as_ref().map(|q| this.verus_expr(q, true));
                    if let Some(req_s) = &this.fn_requires {
                        out.push_str(&format!("    requires\n        {},\n", req_s));
                    }
                    let mut ensures_clauses = Vec::new();
                    if let Some(ens) = &f.ensures {
                        ensures_clauses.push(this.verus_expr(ens, true));
                    }
                    if has_twin {
                        let args: Vec<String> = f
                            .params
                            .iter()
                            .map(|p| {
                                if is_int_ty(&p.ty) {
                                    format!("{} as int", p.name)
                                } else {
                                    p.name.clone()
                                }
                            })
                            .collect();
                        ensures_clauses.push(format!(
                            "result == spec_{}({})",
                            f.name,
                            args.join(", ")
                        ));
                    }
                    if let Some(spec_name) = &f.refines {
                        let mut call_args: Vec<String> =
                            f.params.iter().map(|p| p.name.clone()).collect();
                        call_args.push("result".into());
                        ensures_clauses.push(format!(
                            "{}_contract({})",
                            spec_name,
                            call_args.join(", ")
                        ));
                    }
                    if !ensures_clauses.is_empty() {
                        out.push_str("    ensures\n");
                        for c in ensures_clauses {
                            out.push_str(&format!("        {},\n", c));
                        }
                    }
                    if let Some(var) = &f.variant {
                        out.push_str(&format!(
                            "    decreases\n        {},\n",
                            this.verus_expr(var, true)
                        ));
                    }
                    out.push_str("{\n");
                    out.push_str(&this.verus_fn_body(&f.body, 1));
                    this.fn_requires = None;
                    out.push_str("}\n\n");
                });
            }
        }

        // 6. Emit Concurrent / Nondeterministic `system` Blocks as Verus State-Machine Invariant Structs
        for item in &program.items {
            if let Item::System(sys) = item {
                out.push_str(&format!("pub struct {}State {{\n", sys.name));
                for st in &sys.states {
                    out.push_str(&format!("    pub {}: {},\n", st.name, verus_type(&st.ty)));
                }
                out.push_str("}\n\n");

                let state_bindings: Vec<(String, TypeExpr)> = sys
                    .states
                    .iter()
                    .map(|st| (st.name.clone(), st.ty.clone()))
                    .collect();

                self.with_bindings(state_bindings, |this| {
                    out.push_str(&format!("impl {}State {{\n", sys.name));
                    // Emit Lock / State Invariant predicate (`inv`)
                    out.push_str("    pub open spec fn invariant(&self) -> bool {\n");
                    if sys.invariants.is_empty() {
                        out.push_str("        true\n");
                    } else {
                        let invs: Vec<String> = sys
                            .invariants
                            .iter()
                            .map(|i| {
                                format!(
                                    "({}) /* {} */",
                                    this.verus_self_expr(&i.formula, &sys.states),
                                    i.name
                                )
                            })
                            .collect();
                        out.push_str(&format!("        {}\n", invs.join("\n        && ")));
                    }
                    out.push_str("    }\n\n");

                    // Initializer proving invariant holds initially
                    out.push_str(
                        "    pub fn init() -> (s: Self)\n        ensures s.invariant(),\n    {\n",
                    );
                    out.push_str("        Self {\n");
                    for st in &sys.states {
                        out.push_str(&format!(
                            "            {}: {},\n",
                            st.name,
                            this.verus_expr(&st.init, false)
                        ));
                    }
                    out.push_str("        }\n    }\n");

                    // One step per guarded transition. Updates are simultaneous: every right-hand side
                    // is evaluated on the pre-state before any field is assigned.
                    for (i, tr) in sys.transitions.iter().enumerate() {
                        out.push_str(&format!("\n    pub fn step_{i}(&mut self)\n"));
                        out.push_str("        requires\n            old(self).invariant(),\n");
                        out.push_str(&format!(
                            "            {},\n",
                            this.verus_state_expr(&tr.guard, &sys.states, "old(self)", true)
                        ));
                        out.push_str("        ensures\n            final(self).invariant(),\n");
                        for st in &sys.states {
                            match tr.updates.iter().find(|(v, _)| *v == st.name) {
                                Some((_, e)) => out.push_str(&format!(
                                    "            final(self).{} == {},\n",
                                    st.name,
                                    this.verus_state_expr(e, &sys.states, "old(self)", true)
                                )),
                                None => out.push_str(&format!(
                                    "            final(self).{n} == old(self).{n},\n",
                                    n = st.name
                                )),
                            }
                        }
                        out.push_str("    {\n");
                        for (j, (_, e)) in tr.updates.iter().enumerate() {
                            out.push_str(&format!(
                                "        let _n{j} = {};\n",
                                this.verus_state_expr(e, &sys.states, "self", false)
                            ));
                        }
                        for (j, (v, _)) in tr.updates.iter().enumerate() {
                            out.push_str(&format!("        self.{v} = _n{j};\n"));
                        }
                        out.push_str("    }\n");
                    }

                    // Transition relation: some branch is enabled in `pre` and `post` is its simultaneous update.
                    out.push_str(&format!(
                        "\n    pub open spec fn next(pre: {n}State, post: {n}State) -> bool {{\n",
                        n = sys.name
                    ));
                    if sys.transitions.is_empty() {
                        out.push_str("        false\n");
                    } else {
                        let branches: Vec<String> = sys
                            .transitions
                            .iter()
                            .map(|tr| {
                                let mut parts = vec![this.verus_state_expr(
                                    &tr.guard,
                                    &sys.states,
                                    "pre",
                                    true,
                                )];
                                for st in &sys.states {
                                    let rhs = match tr.updates.iter().find(|(v, _)| *v == st.name) {
                                        Some((_, e)) => {
                                            this.verus_state_expr(e, &sys.states, "pre", true)
                                        }
                                        None => format!("pre.{}", st.name),
                                    };
                                    parts.push(format!("post.{} == {}", st.name, rhs));
                                }
                                format!("({})", parts.join(" && "))
                            })
                            .collect();
                        out.push_str(&format!("        {}\n", branches.join("\n        || ")));
                    }
                    out.push_str("    }\n");
                    out.push_str("}\n\n");
                });
            }
        }

        out.push_str("} // verus!\n");
        out
    }

    fn infer_type_expr(&mut self, expr: &Expr) -> Option<TypeExpr> {
        match expr {
            Expr::Int(_) => Some(TypeExpr::Named("Int".into())),
            Expr::Float(_) => Some(TypeExpr::Named("Float".into())),
            Expr::Bool(_) => Some(TypeExpr::Named("Bool".into())),
            Expr::Str(_) => Some(TypeExpr::Named("String".into())),
            Expr::Placeholder => None,
            Expr::Var(v) => {
                if let Some(ty) = self.var_types.get(v) {
                    return Some(ty.clone());
                }
                for prefix in ["self.", "old(self).", "pre.", "post."] {
                    if let Some(stripped) = v.strip_prefix(prefix) {
                        if let Some(ty) = self.var_types.get(stripped) {
                            return Some(ty.clone());
                        }
                    }
                }
                None
            }
            Expr::Unary { expr: inner, .. } => self.infer_type_expr(inner),
            Expr::Binary { op, left, right } => match op {
                BinOp::Implies
                | BinOp::Iff
                | BinOp::And
                | BinOp::Or
                | BinOp::Eq
                | BinOp::Neq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In => Some(TypeExpr::Named("Bool".into())),
                BinOp::Mod => Some(TypeExpr::Named("Int".into())),
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => self
                    .infer_type_expr(left)
                    .or_else(|| self.infer_type_expr(right)),
                BinOp::Range | BinOp::RangeInc => {
                    Some(TypeExpr::List(Box::new(TypeExpr::Named("Int".into()))))
                }
                BinOp::Pipe => None,
            },
            Expr::Quantifier { kind, domain, .. } => match kind {
                QuantifierKind::Forall | QuantifierKind::Exists => {
                    Some(TypeExpr::Named("Bool".into()))
                }
                QuantifierKind::Choose => match &**domain {
                    Expr::Var(c) if self.ontology.concepts.contains_key(c) => {
                        Some(TypeExpr::Named(c.clone()))
                    }
                    _ => self.infer_type_expr(domain).and_then(|t| match t {
                        TypeExpr::List(inner) => Some(*inner),
                        _ => None,
                    }),
                },
            },
            Expr::RecordInit { concept, .. } => Some(TypeExpr::Named(concept.clone())),
            Expr::RecordWith { base, .. } => self.infer_type_expr(base),
            Expr::FieldAccess { base, field } => {
                let cname = self.infer_concept_name(base)?;
                self.ontology
                    .concepts
                    .get(&cname)?
                    .all_fields
                    .get(field)
                    .cloned()
            }
            Expr::Call { func, .. } => {
                if matches!(func.as_str(), "max" | "min" | "abs" | "count")
                    && !self.user_fns.iter().any(|u| u == func)
                {
                    return Some(TypeExpr::Named("Int".into()));
                }
                if let Some(ty) = self.fn_ret_types.get(func) {
                    return Some(ty.clone());
                }
                self.variant_owner
                    .get(func)
                    .map(|owner| TypeExpr::Named(owner.clone()))
            }
            Expr::LetIn { name, value, body } => {
                let vty = self.infer_type_expr(value);
                let bindings = vty.into_iter().map(|t| (name.clone(), t)).collect();
                self.with_bindings(bindings, |this| this.infer_type_expr(body))
            }
            Expr::IfFi { branches } => {
                for br in branches {
                    if let GclBody::Expr(e) = &br.body {
                        if let Some(t) = self.infer_type_expr(e) {
                            return Some(t);
                        }
                    }
                }
                None
            }
            Expr::Match { scrutinee, arms } => {
                let scr_ty = self.infer_type_expr(scrutinee);
                for arm in arms {
                    let bindings = self.pattern_bindings(&arm.pattern, scr_ty.as_ref());
                    if let Some(t) =
                        self.with_bindings(bindings, |this| this.infer_type_expr(&arm.body))
                    {
                        return Some(t);
                    }
                }
                None
            }
            Expr::DoOd {
                inits, then_expr, ..
            } => {
                let mut bindings = Vec::new();
                for (vname, iexpr) in inits {
                    if let Some(t) = self.infer_type_expr(iexpr) {
                        bindings.push((vname.clone(), t));
                    }
                }
                self.with_bindings(bindings, |this| this.infer_type_expr(then_expr))
            }
            Expr::List(items) => {
                let elem = items
                    .iter()
                    .find_map(|e| self.infer_type_expr(e))
                    .unwrap_or_else(|| TypeExpr::Named("Int".into()));
                Some(TypeExpr::List(Box::new(elem)))
            }
        }
    }

    fn infer_concept_name(&mut self, expr: &Expr) -> Option<String> {
        match self.infer_type_expr(expr) {
            Some(TypeExpr::Named(c)) if self.ontology.concepts.contains_key(&c) => Some(c),
            _ => None,
        }
    }

    fn pattern_bindings(
        &self,
        pat: &Pattern,
        scr_ty: Option<&TypeExpr>,
    ) -> Vec<(String, TypeExpr)> {
        match pat {
            Pattern::Var(v) => scr_ty
                .map(|t| vec![(v.clone(), t.clone())])
                .unwrap_or_default(),
            Pattern::Variant(vname, bindings) => {
                let Some(payloads) = self.variant_payloads.get(vname) else {
                    return Vec::new();
                };
                bindings
                    .iter()
                    .zip(payloads.iter())
                    .filter(|(b, _)| b.as_str() != "_")
                    .map(|(b, ty)| (b.clone(), ty.clone()))
                    .collect()
            }
            Pattern::Wildcard | Pattern::Int(_) | Pattern::Bool(_) | Pattern::Str(_) => Vec::new(),
        }
    }

    /// `v := e` as a Rust statement. `v := v with {..}` updates the fields in place (via temporaries,
    /// so every right-hand side sees the old value): Verus gives `clone()` no spec, losing the fields.
    fn assign_stmt(&mut self, pad: &str, v: &str, ue: &Expr) -> String {
        if let Expr::RecordWith { base, updates } = ue {
            if matches!(&**base, Expr::Var(b) if b == v) {
                let mut out = String::new();
                for (i, (_, e)) in updates.iter().enumerate() {
                    out.push_str(&format!(
                        "{pad}let _u{i} = {};\n",
                        self.verus_expr(e, false)
                    ));
                }
                for (i, (k, _)) in updates.iter().enumerate() {
                    out.push_str(&format!("{pad}{v}.{k} = _u{i};\n"));
                }
                return out;
            }
        }
        format!("{pad}{v} = {};\n", self.verus_expr(ue, false))
    }

    fn verus_fn_body(&mut self, expr: &Expr, indent: usize) -> String {
        let pad = "    ".repeat(indent);
        match expr {
            Expr::IfFi { branches } => self.emit_iffi_body(branches, indent),
            Expr::DoOd {
                inits,
                invariant,
                variant,
                branches,
                then_expr,
            } => self.emit_dood_body(
                inits,
                invariant.as_deref(),
                variant.as_deref(),
                branches,
                then_expr,
                indent,
            ),
            other => format!("{}{}\n", pad, self.verus_expr(other, false)),
        }
    }

    fn emit_iffi_body(&mut self, branches: &[GuardedBranch], indent: usize) -> String {
        let pad = "    ".repeat(indent);
        if branches.is_empty() {
            return format!(
                "{pad}compile_error!(\"bil emit-verus: empty `if .. fi` expression\")\n"
            );
        }
        let mut out = String::new();
        // Emit Dijkstra guard totality proof assertion
        let guards: Vec<String> = branches
            .iter()
            .map(|b| format!("({})", self.verus_expr(&b.guard, true)))
            .collect();
        out.push_str(&format!(
            "{}proof {{ assert({}); }} // GCL Guard Totality (BB)\n",
            pad,
            guards.join(" || ")
        ));
        if branches.len() == 1 {
            let br = &branches[0];
            match &br.body {
                GclBody::Expr(e) => {
                    out.push_str(&format!("{}{}\n", pad, self.verus_expr(e, false)));
                }
                GclBody::Updates(ups) => {
                    for (v, ue) in ups {
                        out.push_str(&self.assign_stmt(&pad, v, ue));
                    }
                }
                GclBody::Skip => out.push_str(&format!("{}()\n", pad)),
                GclBody::Abort => {
                    out.push_str(&format!(
                        "{}proof {{ assert(false); }}\n{}unreached()\n",
                        pad, pad
                    ));
                }
            }
            return out;
        }
        let has_value_branch = branches.iter().any(|b| matches!(b.body, GclBody::Expr(_)));
        for (idx, br) in branches.iter().enumerate() {
            let kw = if idx == 0 {
                format!("if {}", self.verus_expr(&br.guard, false))
            } else if idx + 1 == branches.len() {
                "else".to_string()
            } else {
                format!("else if {}", self.verus_expr(&br.guard, false))
            };
            out.push_str(&format!("{}{} {{\n", pad, kw));
            match &br.body {
                GclBody::Expr(e) => {
                    out.push_str(&format!("{}    {}\n", pad, self.verus_expr(e, false)));
                }
                GclBody::Updates(ups) => {
                    for (v, ue) in ups {
                        out.push_str(&self.assign_stmt(&format!("{}    ", pad), v, ue));
                    }
                }
                GclBody::Skip => out.push_str(&format!("{}    ()\n", pad)),
                GclBody::Abort => {
                    out.push_str(&format!("{}    proof {{ assert(false); }}\n", pad));
                    if has_value_branch {
                        out.push_str(&format!("{}    unreached()\n", pad));
                    }
                }
            }
            out.push_str(&format!("{}}}\n", pad));
        }
        out
    }

    fn emit_dood_body(
        &mut self,
        inits: &[(String, Expr)],
        invariant: Option<&Expr>,
        variant: Option<&Expr>,
        branches: &[GuardedBranch],
        then_expr: &Expr,
        indent: usize,
    ) -> String {
        let pad = "    ".repeat(indent);
        let mut out = String::new();
        let mut loop_bindings = Vec::new();
        for (vname, iexpr) in inits {
            if let Some(ty) = self.infer_type_expr(iexpr) {
                loop_bindings.push((vname.clone(), ty));
            }
            // `.bil` integer literals are `Int`; a suffix keeps invariants like `ticks + rem` inferable.
            let init = match iexpr {
                Expr::Int(v) => format!("{v}i64"),
                other => self.verus_expr(other, false),
            };
            out.push_str(&format!("{}let mut {} = {};\n", pad, vname, init));
        }

        self.with_bindings(loop_bindings, |this| {
            let bb: Vec<String> = branches
                .iter()
                .map(|b| format!("({})", this.verus_expr(&b.guard, false)))
                .collect();
            out.push_str(&format!("{}while {}\n", pad, bb.join(" || ")));
            let mut invs: Vec<String> =
                invariant.iter().map(|i| this.verus_expr(i, true)).collect();
            invs.extend(this.fn_requires.clone());
            if !invs.is_empty() {
                out.push_str(&format!("{}    invariant\n", pad));
                for i in invs {
                    out.push_str(&format!("{}        {},\n", pad, i));
                }
            }
            if let Some(var_e) = variant {
                out.push_str(&format!(
                    "{}    decreases\n{}        {},\n",
                    pad,
                    pad,
                    this.verus_expr(var_e, true)
                ));
            }
            out.push_str(&format!("{}{{\n", pad));
            for (idx, br) in branches.iter().enumerate() {
                let kw = if idx == 0 { "if" } else { "else if" };
                out.push_str(&format!(
                    "{}    {} {} {{\n",
                    pad,
                    kw,
                    this.verus_expr(&br.guard, false)
                ));
                match &br.body {
                    GclBody::Updates(ups) => {
                        for (v, ue) in ups {
                            out.push_str(&this.assign_stmt(&format!("{}        ", pad), v, ue));
                        }
                    }
                    GclBody::Expr(e) => {
                        let first_var = &inits[0].0;
                        out.push_str(&format!(
                            "{}        {} = {};\n",
                            pad,
                            first_var,
                            this.verus_expr(e, false)
                        ));
                    }
                    GclBody::Skip => {}
                    GclBody::Abort => {
                        out.push_str(&format!("{}        proof {{ assert(false); }}\n", pad));
                    }
                }
                out.push_str(&format!("{}    }}\n", pad));
            }
            out.push_str(&format!("{}}}\n", pad));
            out.push_str(&format!("{}{}\n", pad, this.verus_expr(then_expr, false)));
        });
        out
    }

    fn emit_record_with(
        &mut self,
        base: &Expr,
        updates: &[(String, Expr)],
        in_spec: bool,
    ) -> String {
        if updates.is_empty() {
            return self.verus_expr(base, in_spec);
        }
        let cname = self.infer_concept_name(base).or_else(|| {
            let mut matches = self.ontology.concepts.iter().filter(|(_, cinfo)| {
                updates
                    .iter()
                    .all(|(k, _)| cinfo.all_fields.contains_key(k))
            });
            let first = matches.next().map(|(name, _)| name.clone());
            if matches.next().is_none() {
                first
            } else {
                None
            }
        });
        let Some(cname) = cname else {
            return "compile_error!(\"bil emit-verus: cannot determine concept type for `with` update\")".into();
        };
        let all_fields = self.ontology.concepts[&cname].all_fields.clone();
        let all_covered = all_fields
            .keys()
            .all(|k| updates.iter().any(|(uk, _)| uk == k));

        if in_spec {
            let fs: Vec<String> = updates
                .iter()
                .map(|(k, v)| {
                    let vs = self.verus_expr(v, true);
                    if all_fields.get(k).is_some_and(is_int_ty) {
                        format!("{k}: ({vs}) as i64")
                    } else {
                        format!("{k}: {vs}")
                    }
                })
                .collect();
            if all_covered {
                format!("({cname} {{ {} }})", fs.join(", "))
            } else {
                let b = self.verus_expr(base, true);
                format!("({cname} {{ {}, ..{b} }})", fs.join(", "))
            }
        } else {
            let mut stmts = Vec::with_capacity(updates.len());
            let mut fields = Vec::with_capacity(updates.len());
            for (i, (k, v)) in updates.iter().enumerate() {
                let vs = self.verus_expr(v, false);
                stmts.push(format!("let _u{i} = {vs};"));
                fields.push(format!("{k}: _u{i}"));
            }
            if all_covered {
                format!(
                    "{{ {} {cname} {{ {} }} }}",
                    stmts.join(" "),
                    fields.join(", ")
                )
            } else {
                let b = self.verus_expr(base, false);
                format!(
                    "{{ {} {cname} {{ {}, ..{b} }} }}",
                    stmts.join(" "),
                    fields.join(", ")
                )
            }
        }
    }

    fn emit_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        expr: &Expr,
        in_spec: bool,
    ) -> String {
        if arms.is_empty() {
            return "compile_error!(\"bil emit-verus: empty `match` expression\")".into();
        }
        let scr_ty = self.infer_type_expr(scrutinee);
        let res_is_int = in_spec && self.infer_type_expr(expr).as_ref().is_some_and(is_int_ty);
        let scr_s = self.verus_expr(scrutinee, in_spec);
        let use_if_chain = arms.iter().any(|a| {
            matches!(a.pattern, Pattern::Str(_))
                || (in_spec && matches!(a.pattern, Pattern::Int(_)))
        });

        let wrap_arm = |body: String| -> String {
            if res_is_int {
                format!("({body}) as int")
            } else {
                body
            }
        };

        if use_if_chain {
            let mut out = format!("{{ let _scr = {scr_s}; ");
            let mut terminated = false;
            for (idx, arm) in arms.iter().enumerate() {
                let bindings = self.pattern_bindings(&arm.pattern, scr_ty.as_ref());
                let body_s = wrap_arm(
                    self.with_bindings(bindings, |this| this.verus_expr(&arm.body, in_spec)),
                );
                let kw = if idx == 0 { "if" } else { "else if" };
                match &arm.pattern {
                    Pattern::Str(s) => {
                        let cond = if in_spec {
                            format!("_scr@ == {s:?}@")
                        } else {
                            format!("_scr.as_str() == {s:?}")
                        };
                        out.push_str(&format!("{kw} {cond} {{ {body_s} }} "));
                    }
                    Pattern::Int(n) => {
                        out.push_str(&format!("{kw} _scr == {n} {{ {body_s} }} "));
                    }
                    Pattern::Bool(b) => {
                        out.push_str(&format!("{kw} _scr == {b} {{ {body_s} }} "));
                    }
                    Pattern::Wildcard => {
                        if idx == 0 {
                            out.push_str(&format!("{body_s} "));
                        } else {
                            out.push_str(&format!("else {{ {body_s} }} "));
                        }
                        terminated = true;
                        break;
                    }
                    Pattern::Var(v) => {
                        if idx == 0 {
                            out.push_str(&format!("{{ let {v} = _scr; {body_s} }} "));
                        } else {
                            out.push_str(&format!("else {{ let {v} = _scr; {body_s} }} "));
                        }
                        terminated = true;
                        break;
                    }
                    Pattern::Variant(..) => {
                        return "compile_error!(\"bil emit-verus: variant pattern cannot mix with string or spec-int patterns\")".into();
                    }
                }
            }
            if !terminated {
                if in_spec {
                    out.push_str("else { arbitrary() } ");
                } else {
                    out.push_str("else { proof { assert(false); } unreached() } ");
                }
            }
            out.push('}');
            return out;
        }

        let mut rendered_arms = Vec::with_capacity(arms.len() + 1);
        let mut has_catchall = false;
        let mut has_int_pat = false;
        for arm in arms {
            let bindings = self.pattern_bindings(&arm.pattern, scr_ty.as_ref());
            let body_s =
                wrap_arm(self.with_bindings(bindings, |this| this.verus_expr(&arm.body, in_spec)));
            let pat_s = match &arm.pattern {
                Pattern::Wildcard => {
                    has_catchall = true;
                    "_".to_string()
                }
                Pattern::Var(v) => {
                    has_catchall = true;
                    v.clone()
                }
                Pattern::Int(n) => {
                    has_int_pat = true;
                    n.to_string()
                }
                Pattern::Bool(b) => b.to_string(),
                Pattern::Variant(vname, bs) => {
                    let qual = self.qualify_variant(vname);
                    if bs.is_empty() {
                        qual
                    } else {
                        format!("{qual}({})", bs.join(", "))
                    }
                }
                Pattern::Str(_) => unreachable!("handled by if-chain branch"),
            };
            rendered_arms.push(format!("{pat_s} => {body_s},"));
        }
        if !in_spec && has_int_pat && !has_catchall {
            rendered_arms.push("_ => { proof { assert(false); } unreached() },".into());
        }
        format!("match {scr_s} {{ {} }}", rendered_arms.join(" "))
    }

    fn verus_expr(&mut self, expr: &Expr, in_spec: bool) -> String {
        match expr {
            Expr::Int(v) => v.to_string(),
            Expr::Float(v) => crate::expr_utils::format_float(*v),
            Expr::Bool(v) => v.to_string(),
            Expr::Str(s) => {
                if in_spec {
                    "compile_error!(\"bil emit-verus: String literal cannot be constructed in spec context\")".into()
                } else {
                    format!("{:?}.to_string()", s)
                }
            }
            Expr::Var(v) => self.qualify_variant(v),
            Expr::Placeholder => {
                "compile_error!(\"bil emit-verus: placeholder `_` is not supported in Verus codegen\")".into()
            }
            Expr::Unary { op, expr: inner } => match op {
                UnaryOp::Not => format!("!({})", self.verus_expr(inner, in_spec)),
                UnaryOp::Neg => format!("-({})", self.verus_expr(inner, in_spec)),
            },
            // Spec code cannot build a `String`; compare views (`Seq<char>`) against the literal instead.
            Expr::Binary {
                op: op @ (BinOp::Eq | BinOp::Neq),
                left,
                right,
            } if in_spec && (matches!(**left, Expr::Str(_)) || matches!(**right, Expr::Str(_))) => {
                let mut view = |e: &Expr| match e {
                    Expr::Str(s) => format!("{:?}@", s),
                    other => format!("{}@", self.verus_expr(other, in_spec)),
                };
                let lv = view(left);
                let rv = view(right);
                let op_str = if matches!(op, BinOp::Eq) { "==" } else { "!=" };
                format!("({lv} {op_str} {rv})")
            }
            Expr::Binary { op, left, right } => match op {
                BinOp::Implies => {
                    let l = self.verus_expr(left, in_spec);
                    let r = self.verus_expr(right, in_spec);
                    if in_spec {
                        format!("({l} ==> {r})")
                    } else {
                        format!("(!({l}) || ({r}))")
                    }
                }
                BinOp::Iff => {
                    let l = self.verus_expr(left, in_spec);
                    let r = self.verus_expr(right, in_spec);
                    if in_spec {
                        format!("({l} <==> {r})")
                    } else {
                        format!("(({l}) == ({r}))")
                    }
                }
                BinOp::In => match &**right {
                    Expr::Binary {
                        op: rop @ (BinOp::Range | BinOp::RangeInc),
                        left: lo,
                        right: hi,
                    } => {
                        let l = self.verus_expr(left, in_spec);
                        let lo_s = self.verus_expr(lo, in_spec);
                        let hi_s = self.verus_expr(hi, in_spec);
                        let cmp = if matches!(rop, BinOp::Range) { "<" } else { "<=" };
                        format!("(({lo_s}) <= ({l}) && ({l}) {cmp} ({hi_s}))")
                    }
                    _ if in_spec => {
                        let r = self.verus_expr(right, true);
                        if matches!(&**right, Expr::List(_)) {
                            let l = match &**left {
                                Expr::Int(v) => format!("{v}int"),
                                _ if self.infer_type_expr(left).as_ref().is_some_and(is_int_ty) => {
                                    format!("({}) as int", self.verus_expr(left, true))
                                }
                                _ => self.verus_expr(left, true),
                            };
                            format!("({r}).contains({l})")
                        } else {
                            let l = match &**left {
                                Expr::Int(v) => format!("{v}i64"),
                                _ => self.verus_expr(left, true),
                            };
                            format!("({r})@.contains({l})")
                        }
                    }
                    _ => {
                        "compile_error!(\"bil emit-verus: `in` membership on non-range list is not supported in exec context\")".into()
                    }
                },
                BinOp::Range | BinOp::RangeInc => {
                    "compile_error!(\"bil emit-verus: standalone range expression is not supported in Verus codegen\")".into()
                }
                BinOp::Pipe => {
                    "compile_error!(\"bil emit-verus: pipeline operator `|>` is not supported in Verus codegen\")".into()
                }
                BinOp::And
                | BinOp::Or
                | BinOp::Eq
                | BinOp::Neq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod => {
                    let l = self.verus_expr(left, in_spec);
                    let r = self.verus_expr(right, in_spec);
                    let op_str = match op {
                        BinOp::And => "&&",
                        BinOp::Or => "||",
                        BinOp::Eq => "==",
                        BinOp::Neq => "!=",
                        BinOp::Lt => "<",
                        BinOp::Le => "<=",
                        BinOp::Gt => ">",
                        BinOp::Ge => ">=",
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        BinOp::Mul => "*",
                        BinOp::Div => "/",
                        BinOp::Mod => "%",
                        _ => unreachable!(),
                    };
                    format!("({} {} {})", l, op_str, r)
                }
            },
            Expr::Quantifier {
                kind,
                var,
                domain,
                body,
            } => {
                let q = match kind {
                    QuantifierKind::Forall => "forall",
                    QuantifierKind::Exists => "exists",
                    QuantifierKind::Choose => "choose",
                };
                match &**domain {
                    Expr::Binary {
                        op: rop @ (BinOp::Range | BinOp::RangeInc),
                        left,
                        right,
                    } => {
                        let lo = self.verus_expr(left, true);
                        let hi = self.verus_expr(right, true);
                        let body_s = self.with_bindings(
                            vec![(var.clone(), TypeExpr::Named("Int".into()))],
                            |this| this.verus_expr(body, true),
                        );
                        let upper_cmp = if matches!(rop, BinOp::Range) { "<" } else { "<=" };
                        let conn = match kind {
                            QuantifierKind::Forall => "==>",
                            QuantifierKind::Exists | QuantifierKind::Choose => "&&",
                        };
                        format!(
                            "{q}|{var}: int| ({lo} <= {var} && {var} {upper_cmp} {hi}) {conn} ({body_s})"
                        )
                    }
                    _ => {
                        let (dom_ty, rust_dom_ty) = match &**domain {
                            Expr::Var(c) if self.ontology.concepts.contains_key(c) => {
                                (TypeExpr::Named(c.clone()), c.clone())
                            }
                            _ => (TypeExpr::Named("Int".into()), "i64".to_string()),
                        };
                        let body_s = self.with_bindings(vec![(var.clone(), dom_ty)], |this| {
                            this.verus_expr(body, true)
                        });
                        format!("{q}|{var}: {rust_dom_ty}| {body_s}")
                    }
                }
            }
            Expr::FieldAccess { base, field } => {
                format!("{}.{}", self.verus_expr(base, in_spec), field)
            }
            Expr::RecordInit { concept, fields } => {
                let all_fields = self
                    .ontology
                    .concepts
                    .get(concept)
                    .map(|c| c.all_fields.clone())
                    .unwrap_or_default();
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| {
                        let vs = self.verus_expr(v, in_spec);
                        if in_spec && all_fields.get(k).is_some_and(is_int_ty) {
                            format!("{k}: ({vs}) as i64")
                        } else {
                            format!("{k}: {vs}")
                        }
                    })
                    .collect();
                format!("{} {{ {} }}", concept, fs.join(", "))
            }
            Expr::RecordWith { base, updates } => self.emit_record_with(base, updates, in_spec),
            Expr::Call { func, args } => {
                let twin = in_spec
                    .then(|| self.spec_twins.get(func).cloned())
                    .flatten();
                if let Some(int_params) = twin {
                    let a: Vec<String> = args
                        .iter()
                        .zip(int_params.iter().chain(std::iter::repeat(&false)))
                        .map(|(x, is_int)| {
                            let e = self.verus_expr(x, true);
                            if *is_int {
                                format!("({e}) as int")
                            } else {
                                e
                            }
                        })
                        .collect();
                    return format!("spec_{func}({})", a.join(", "));
                }
                let a: Vec<String> = args.iter().map(|x| self.verus_expr(x, in_spec)).collect();
                let builtin = matches!(func.as_str(), "max" | "min" | "abs")
                    && !self.user_fns.iter().any(|u| u == func);
                if builtin && in_spec {
                    format!("spec_{}({})", func, a.join(", "))
                } else {
                    format!("{}({})", self.qualify_variant(func), a.join(", "))
                }
            }
            Expr::IfFi { branches } => {
                if branches.is_empty() {
                    return "compile_error!(\"bil emit-verus: empty `if .. fi` expression\")".into();
                }
                if in_spec {
                    if !branches.iter().all(|b| matches!(b.body, GclBody::Expr(_))) {
                        return "compile_error!(\"bil emit-verus: imperative `if .. fi` branch is not supported in spec context\")".into();
                    }
                    let res_is_int = self.infer_type_expr(expr).as_ref().is_some_and(is_int_ty);
                    let mut out = String::new();
                    for (i, b) in branches.iter().enumerate() {
                        let GclBody::Expr(e) = &b.body else { unreachable!() };
                        let raw = self.verus_expr(e, true);
                        let val = if res_is_int { format!("({raw}) as int") } else { raw };
                        if i + 1 == branches.len() {
                            out.push_str(&if i == 0 {
                                val
                            } else {
                                format!("else {{ {val} }}")
                            });
                        } else {
                            let kw = if i == 0 { "if" } else { "else if" };
                            out.push_str(&format!(
                                "{kw} {} {{ {val} }} ",
                                self.verus_expr(&b.guard, true)
                            ));
                        }
                    }
                    format!("({out})")
                } else {
                    let body = self.emit_iffi_body(branches, 1);
                    format!("{{\n{body}}}")
                }
            }
            Expr::DoOd {
                inits,
                invariant,
                variant,
                branches,
                then_expr,
            } => {
                if in_spec {
                    "compile_error!(\"bil emit-verus: `do .. od` loop is not supported in spec context\")".into()
                } else {
                    let body = self.emit_dood_body(
                        inits,
                        invariant.as_deref(),
                        variant.as_deref(),
                        branches,
                        then_expr,
                        1,
                    );
                    format!("{{\n{body}}}")
                }
            }
            Expr::Match { scrutinee, arms } => self.emit_match(scrutinee, arms, expr, in_spec),
            Expr::List(items) => {
                if in_spec {
                    if items.is_empty() {
                        "Seq::empty()".into()
                    } else {
                        let es: Vec<String> = items
                            .iter()
                            .map(|i| match i {
                                Expr::Int(v) => format!("{v}int"),
                                other => self.verus_expr(other, true),
                            })
                            .collect();
                        format!("seq![{}]", es.join(", "))
                    }
                } else if items.is_empty() {
                    "Vec::new()".into()
                } else {
                    let es: Vec<String> = items
                        .iter()
                        .map(|i| match i {
                            Expr::Int(v) => format!("{v}i64"),
                            other => self.verus_expr(other, false),
                        })
                        .collect();
                    format!("vec![{}]", es.join(", "))
                }
            }
            Expr::LetIn { name, value, body } => {
                let val_s = if !in_spec {
                    match &**value {
                        Expr::Int(v) => format!("{v}i64"),
                        other => self.verus_expr(other, false),
                    }
                } else {
                    self.verus_expr(value, true)
                };
                let bindings = self
                    .infer_type_expr(value)
                    .into_iter()
                    .map(|t| (name.clone(), t))
                    .collect();
                let body_s = self.with_bindings(bindings, |this| this.verus_expr(body, in_spec));
                format!("{{ let {name} = {val_s}; {body_s} }}")
            }
        }
    }

    fn verus_self_expr(&mut self, expr: &Expr, states: &[StateVarDecl]) -> String {
        self.verus_state_expr(expr, states, "self", true)
    }

    /// `expr` with every state variable read as a field of `base` (`self`, `old(self)`).
    fn verus_state_expr(
        &mut self,
        expr: &Expr,
        states: &[StateVarDecl],
        base: &str,
        in_spec: bool,
    ) -> String {
        let mut map = BTreeMap::new();
        for st in states {
            map.insert(st.name.clone(), Expr::Var(format!("{base}.{}", st.name)));
        }
        let substituted = crate::expr_utils::subst_expr(expr, &map);
        self.verus_expr(&substituted, in_spec)
    }
}

fn is_int_ty(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(n) if n == "Int" || n == "Integer")
}

/// Spec-context type of a twin's parameter/result: `Int` is unbounded `int`.
fn spec_ty(ty: &TypeExpr) -> String {
    if is_int_ty(ty) {
        "int".into()
    } else {
        verus_type(ty)
    }
}

fn mentions_collection(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(_) => false,
        TypeExpr::List(_) | TypeExpr::Map(_, _) => true,
        TypeExpr::Fn(a, r) => a.iter().any(mentions_collection) || mentions_collection(r),
    }
}

/// Returns true when `expr` can be lowered cleanly into a `pub open spec fn spec_<name>`.
fn expr_supports_spec_twin(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Var(_) => true,
        Expr::Str(_) | Expr::Placeholder | Expr::DoOd { .. } | Expr::List(_) => false,
        Expr::Unary { expr: inner, .. } => expr_supports_spec_twin(inner),
        Expr::Binary {
            op: BinOp::Eq | BinOp::Neq,
            left,
            right,
        } if matches!(**left, Expr::Str(_)) || matches!(**right, Expr::Str(_)) => {
            (matches!(**left, Expr::Str(_)) || expr_supports_spec_twin(left))
                && (matches!(**right, Expr::Str(_)) || expr_supports_spec_twin(right))
        }
        Expr::Binary { op, left, right } => match op {
            BinOp::Range | BinOp::RangeInc | BinOp::Pipe => false,
            BinOp::In => {
                expr_supports_spec_twin(left)
                    && matches!(
                        &**right,
                        Expr::Binary {
                            op: BinOp::Range | BinOp::RangeInc,
                            ..
                        }
                    )
            }
            _ => expr_supports_spec_twin(left) && expr_supports_spec_twin(right),
        },
        Expr::Quantifier { domain, body, .. } => {
            let dom_ok = match &**domain {
                Expr::Binary {
                    op: BinOp::Range | BinOp::RangeInc,
                    left,
                    right,
                } => expr_supports_spec_twin(left) && expr_supports_spec_twin(right),
                Expr::Var(_) => true,
                _ => false,
            };
            dom_ok && expr_supports_spec_twin(body)
        }
        Expr::IfFi { branches } => branches.iter().all(|b| {
            expr_supports_spec_twin(&b.guard)
                && matches!(&b.body, GclBody::Expr(e) if expr_supports_spec_twin(e))
        }),
        Expr::Match { scrutinee, arms } => {
            expr_supports_spec_twin(scrutinee)
                && arms.iter().all(|a| expr_supports_spec_twin(&a.body))
        }
        Expr::RecordInit { fields, .. } => fields.iter().all(|(_, e)| expr_supports_spec_twin(e)),
        Expr::RecordWith { base, updates } => {
            expr_supports_spec_twin(base) && updates.iter().all(|(_, e)| expr_supports_spec_twin(e))
        }
        Expr::FieldAccess { base, .. } => expr_supports_spec_twin(base),
        Expr::Call { args, .. } => args.iter().all(expr_supports_spec_twin),
        Expr::LetIn { value, body, .. } => {
            expr_supports_spec_twin(value) && expr_supports_spec_twin(body)
        }
    }
}

fn verus_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Integer" => "i64".into(),
            "Float" | "Double" => "f64".into(),
            "Bool" | "Boolean" => "bool".into(),
            "String" | "Str" => "String".into(),
            "Unit" => "()".into(),
            other => other.to_string(),
        },
        TypeExpr::List(inner) => format!("Vec<{}>", verus_type(inner)),
        TypeExpr::Map(k, v) => format!(
            "std::collections::BTreeMap<{}, {}>",
            verus_type(k),
            verus_type(v)
        ),
        TypeExpr::Fn(args, ret) => {
            let a: Vec<String> = args.iter().map(verus_type).collect();
            format!("fn({}) -> {}", a.join(", "), verus_type(ret))
        }
    }
}

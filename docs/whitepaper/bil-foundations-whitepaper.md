# Bounded Invariant Logic (`bil`): Formal Foundations, Verification Architecture, and Comparative Critique

**Document Class:** Technical & Foundational Whitepaper  
**Target Version:** `bil` v0.8.1 (Apache-2.0)  
**Companion Artifact:** [`docs/whitepaper/bil-white-paper.html`](./bil-white-paper.html) (*Bounded Invariant Logic in Practice*, fourteen domain case studies)  
**Primary Specifications:** [`docs/SEMANTICS.md`](../SEMANTICS.md), [`docs/ARCHITECTURE_AND_VERUS.md`](../ARCHITECTURE_AND_VERUS.md), [`docs/SOLVER-CONSIDERATIONS.md`](../SOLVER-CONSIDERATIONS.md), [`docs/SOLVER-MEASUREMENT.md`](../SOLVER-MEASUREMENT.md)

---

## Abstract

Safety-critical and distributed systems routinely fail at the seams between artifacts: a domain ontology defines invariants in one formalism, a protocol specification checks concurrency in a second, an algorithm is implemented in a third, and an auditing or telemetry pipeline runs in a fourth. **Bounded Invariant Logic (`bil`)** is a statically typed formal modeling, verification, and executable data language implemented in pure Rust (~20.5 KLOC across 30 source files, with only two direct crate dependencies: `serde` and `serde_json`) that unifies these layers within a single source file and a three-level intermediate representation (`HIR -> VIR -> LIR`).

This paper presents the computer science, mathematical logic, and compiler engineering behind `bil`. First, it traces `bil`'s formal lineage across Dijkstra's Guarded Command Language (GCL) and weakest preconditions, Morgan's Refinement Calculus, Floyd–Hoare deductive verification with ghost stratification, Basic Formal Ontology (BFO) / Common Logic concept taxonomies, Hindley–Milner type inference with directional nominal subtyping, reactive transition systems with LTL weak-fairness model checking and discrete-time deadlines, SMT-LIB2 verification backed by an in-repo decision procedure (`bil-smt`) and an LCF-style `z3` proof certificate checker (`proof_check.rs`), and deductive Rust refinement export (`bil emit-verus`). Second, it identifies the engineering workloads where `bil` delivers leverage, grounded in verified measurements across 14 domain models (147/147 proof obligations proved, 16 reactive systems totaling 518 states and 14 liveness properties, 11/11 seeded bugs caught). Third, it steelmans the strongest objections from formal-methods researchers, programming-language designers, and systems engineers—explicitly delineating `bil`'s Trusted Computing Base (TCB) and out-of-scope boundaries. Fourth, it conducts a critical comparison against TLA+, Dafny, Verus (plus Kani and Prusti), Lean 4 / Rocq / Isabelle, Alloy, SPARK Ada / Frama-C, F\*, and Why3. Finally, it synthesizes why `bil`'s architectural synthesis—co-located multi-modal verification, epistemic honesty by construction, defense-in-depth over solver trust, and measured pragmatism—occupies a distinct and durable niche in formal methods.

---

## Table of Contents

1. [Motivation: The Four-Way Split in Formal Engineering](#1-motivation-the-four-way-split-in-formal-engineering)
2. [Formal Lineage, Logic, and Mathematical Foundations](#2-formal-lineage-logic-and-mathematical-foundations)
   - [2.1 Dijkstra's Guarded Command Language and Weakest Preconditions](#21-dijkstras-guarded-command-language-and-weakest-preconditions)
   - [2.2 Morgan's Refinement Calculus and Deductive Recursion](#22-morgans-refinement-calculus-and-deductive-recursion)
   - [2.3 Floyd–Hoare Logic, Ghost Code, and Non-Circular Lemma Ordering](#23-floydhoare-logic-ghost-code-and-non-circular-lemma-ordering)
   - [2.4 First-Order Logic, OntoLogic Taxonomies, and Open- vs. Closed-World Semantics](#24-first-order-logic-ontologic-taxonomies-and-open--vs-closed-world-semantics)
   - [2.5 Hindley–Milner Type Inference with Directional Nominal Subtyping](#25-hindleymilner-type-inference-with-directional-nominal-subtyping)
   - [2.6 Reactive State Machines, Explicit-State BFS, LTL Fairness, Timed Guards, and BMC](#26-reactive-state-machines-explicit-state-bfs-ltl-fairness-timed-guards-and-bmc)
3. [Compiler, Solver, and Proof-Checking Architecture](#3-compiler-solver-and-proof-checking-architecture)
   - [3.1 The Three-Level IR (`HIR -> VIR -> LIR`) and Ghost Erasure](#31-the-three-level-ir-hir---vir---lir-and-ghost-erasure)
   - [3.2 Triple-Backend Operational Parity and Arithmetic Semantics](#32-triple-backend-operational-parity-and-arithmetic-semantics)
   - [3.3 External SMT-LIB2 Bridge and Concrete Counterexample Recovery](#33-external-smt-lib2-bridge-and-concrete-counterexample-recovery)
   - [3.4 Measured Solver Independence: The In-Repo `bil-smt` Decision Procedure](#34-measured-solver-independence-the-in-repo-bil-smt-decision-procedure)
   - [3.5 Shrinking Solver Trust: LCF-Style `z3` Proof Certificate Checking (`proof_check.rs`)](#35-shrinking-solver-trust-lcf-style-z3-proof-certificate-checking-proof_checkrs)
   - [3.6 Refinement Export to Verus (`bil emit-verus`)](#36-refinement-export-to-verus-bil-emit-verus)
4. [Where `bil` Excels: Engineering Workloads and Empirical Evidence](#4-where-bil-excels-engineering-workloads-and-empirical-evidence)
5. [Anticipating the Critics: Steelmanned Objections and Defensible Positions](#5-anticipating-the-critics-steelmanned-objections-and-defensible-positions)
   - [5.1 "Why Build a New Language Instead of Using Dafny, Verus, TLA+, Lean 4, or SPARK?"](#51-why-build-a-new-language-instead-of-using-dafny-verus-tla-lean-4-or-spark)
   - [5.2 "Isn't Combining OntoLogic, GCL, FOL, LTL, VM/AOT, and Verus Emission Kitchen-Sink Design?"](#52-isnt-combining-ontologic-gcl-fol-ltl-vmaot-and-verus-emission-kitchen-sink-design)
   - [5.3 "Isn't an In-Repo Solver (`bil-smt`) Redundant with Z3 or Doomed to Incompleteness?"](#53-isnt-an-in-repo-solver-bil-smt-redundant-with-z3-or-doomed-to-incompleteness)
   - [5.4 "What Is the Trusted Computing Base, and Why Keep Bounded Sampling Beside SMT?"](#54-what-is-the-trusted-computing-base-and-why-keep-bounded-sampling-beside-smt)
   - [5.5 "What About State-Space Explosion, LTL-to-Verus Gaps, `Int` vs. `i64`, Nonlinear Math, and Ecosystem Maturity?"](#55-what-about-state-space-explosion-ltl-to-verus-gaps-int-vs-i64-nonlinear-math-and-ecosystem-maturity)
   - [5.6 Explicit Boundary Ledger: What `bil` Proves Today vs. Out of Scope](#56-explicit-boundary-ledger-what-bil-proves-today-vs-out-of-scope)
6. [Critical Analysis: `bil` Against Established Formal Languages and Tools](#6-critical-analysis-bil-against-established-formal-languages-and-tools)
   - [6.1 Comparative Matrix](#61-comparative-matrix)
   - [6.2 Tool-by-Tool Technical Comparison](#62-tool-by-tool-technical-comparison)
7. [Synthesis: Why `bil` Occupies a Singular Place in Formal Methods](#7-synthesis-why-bil-occupies-a-singular-place-in-formal-methods)
8. [References](#8-references)

---

## 1. Motivation: The Four-Way Split in Formal Engineering

Post-incident investigations across medical devices, chemical process safety, and cryptographic protocols repeatedly uncover a shared defect class: logic errors in state transitions, alarm latching, voting rules, and protocol ordering that existed in the design before a single line of production code ran (see the primary sources cataloged in [`docs/whitepaper/CITATIONS.md`](./CITATIONS.md), including FDA infusion-pump recall analyses, the U.S. Chemical Safety Board T2 Laboratories investigation, and the SMACK/SKIP-TLS/FREAK state-machine analyses). Formal methods have proven capable of catching these defects early—most visibly in industrial protocol model checking at Amazon Web Services [Newcombe et al., 2015].

Yet in routine engineering practice, formal assurance fractures across four disconnected silos:

1. **Domain taxonomies and policy axioms** live in ontology languages (OWL, Common Logic / CLIF, OntoLogic `.logic` files) or database schemas, detached from control flow and arithmetic contracts.
2. **Concurrent protocols and supervisory state machines** live in model checkers (TLA+/TLC, SPIN/Promela, UPPAAL), disconnected from the helper functions and data pipelines that consume real telemetry.
3. **Verified algorithms and arithmetic bounds** live in deductive verifiers (Dafny, Why3, Verus, SPARK, Frama-C), which prove sequential or functional contracts well but rarely offer built-in LTL fairness model checking or taxonomic reasoning.
4. **Executable data pipelines and controllers** live in general-purpose languages where `if/else` silently masks uncovered guard cases, loops lack machine-checked termination measures, and runtime data can quietly violate domain axioms.

Because each artifact lives in a separate syntax, type system, and tool, **drift is the default state**: updating a safety interlock in a protocol model does not update the voting function or the compliance audit pipeline, and relaxing a data schema does not re-verify the supervisory invariants.

`bil` (**Bounded Invariant Logic**) was designed to collapse these four silos onto one statically typed language core while preserving clean phase separation inside the compiler. Rather than asking one solver engine to do everything, `bil` puts **ontology (`concept`, `axiom`), abstract specification (`spec`, `proof`), guarded computation (`fn`, `if … fi`, `do … od`, `|>` pipelines), and reactive concurrency (`system`, `clock`, `deadline`, `temporal`)** in one source file and routes each semantic fragment to the mathematical engine best suited to decide it—then erases all proof-only constructs before execution or emits deductive Verus Rust for downstream systems integration.

---

## 2. Formal Lineage, Logic, and Mathematical Foundations

`bil` does not invent an exotic new logic. Its contribution lies in how it composes six well-studied formalisms from fifty years of computer science so that they share one term language, one type discipline, and one unambiguous semantics ([`docs/SEMANTICS.md`](../SEMANTICS.md)).

### 2.1 Dijkstra's Guarded Command Language and Weakest Preconditions

The computational core of `bil` descends directly from Edsger W. Dijkstra's **Guarded Command Language (GCL)** [Dijkstra, 1975, 1976]. In conventional imperative languages, `if / else if / else` encodes an implicit sequential priority and a catch-all fallback that routinely hides omitted corner cases. GCL replaces this with two symmetric constructs that make completeness and nondeterminism explicit:

1. **Guarded Alternative (`if G₁ -> S₁ [] … [] Gₙ -> Sₙ fi`, ASCII `[]` or Unicode `▯`)**:
   - Let $BB \equiv \bigvee_{i=1}^{n} G_i$ denote guard totality.
   - Operationally, all guards $G_i$ are evaluated in the pre-state. If the enabled set $E = \{i \mid \llbracket G_i \rrbracket = \text{true}\}$ is empty, execution aborts deterministically (`if..fi aborted: no guard satisfied (¬BB)`). If $|E| > 1$, an enabled branch is chosen nondeterministically (via a seeded `Xorshift64*` PRNG at runtime, [`src/eval.rs`](../../src/eval.rs)).
   - Axiomatically, nondeterminism is **demonic**: a postcondition $Q$ holds only if *at least one* guard is enabled and *every* enabled branch establishes $Q$:
     $$\text{wp}(\texttt{if } \talloblong_{i=1}^n G_i \rightarrow S_i \texttt{ fi}, Q) \equiv \left(\bigvee_{i=1}^{n} G_i\right) \wedge \bigwedge_{i=1}^{n} \left(G_i \Rightarrow \text{wp}(S_i, Q)\right)$$
   - In [`src/wp.rs`](../../src/wp.rs), `bil verify` decomposes this into an explicit guard-totality obligation ($P \Rightarrow \bigvee_i G_i$) plus one branch obligation per guarded arm ($P \wedge G_i \Rightarrow \text{wp}(S_i, Q)$). Overlapping guards—such as `a <= b -> a [] b <= a -> b` in [`examples/gcd_refinement.bil`](../../examples/gcd_refinement.bil)—are treated as a modeling feature: whichever enabled branch runs, the contract must hold.

2. **Guarded Repetition (`do v₁ = e₁, … invariant I variant V : G₁ -> S₁ [] … od then e_exit`)**:
   - Total correctness is decomposed into Dijkstra's classic **five proof obligations** ([`docs/SEMANTICS.md`](../SEMANTICS.md) §3.2):
     1. **Initialization**: $\text{Pre} \Rightarrow I[\vec{v} \mapsto \vec{e}_0]$
     2. **Preservation**: $\forall i.\; (I \wedge G_i) \Rightarrow \text{wp}(S_i, I)$
     3. **Variant Non-Negativity**: $\forall i.\; (I \wedge G_i) \Rightarrow V \ge 0$
     4. **Variant Strict Decrease**: $\forall i.\; (I \wedge G_i) \Rightarrow \text{wp}(S_i, V < V_0)$
     5. **Exit Postcondition**: $(I \wedge \neg BB) \Rightarrow \text{Post}[\texttt{result} \mapsto e_{\text{exit}}]$
   - Capture-avoiding substitution with alpha-renaming (`subst_expr` in [`src/expr_utils.rs`](../../src/expr_utils.rs)) covers `let`, quantifiers, `match` pattern binders, and `do … od` loop variables so variable capture cannot silently corrupt a weakest precondition.

### 2.2 Morgan's Refinement Calculus and Deductive Recursion

From Carroll Morgan's **Refinement Calculus** [Morgan, 1990, 1994] and Back & von Wright's lattice-theoretic formulation [Back & von Wright, 1998], `bil` adopts explicit **specification statements (`spec`)** and **refinement (`refines` / `⊑`)**. A `spec` declares an abstract input/output contract (`requires P`, `ensures Q`) with no executable body. A concrete function declaring `fn f(…) refines s` must satisfy the classic refinement law:
- Weakening the precondition: $P_{\text{spec}} \Rightarrow P_{\text{impl}}$
- Strengthening the postcondition: $(P_{\text{spec}} \wedge Q_{\text{impl}}) \Rightarrow Q_{\text{spec}}$ (and the implementation body satisfies $Q_{\text{impl}}$ under $P_{\text{impl}}$)

Complementing iterative loops, `bil` v0.7.0 introduced **interprocedural call unfolding and inductive recursion** ([`src/unfold.rs`](../../src/unfold.rs), [`docs/SEMANTICS.md`](../SEMANTICS.md) §3.3):
- **Non-recursive user function calls** (up to nesting depth 16) are unfolded into the callee's body inside the verification condition, while simultaneously asserting the callee's `requires` and `ensures` (and any refined `spec` contract) guarded by enclosing short-circuit connectives (`&&`, `||`, `=>`). Consequently, a miswired call that violates a helper's precondition is refuted symbolically—as demonstrated by the seeded 2-out-of-3 voter wiring fault `reactor_trip_shared_input.bil`.
- **Recursive functions** declaring a `variant V` (an integer bound expression) are proved by **well-founded induction on $V$**. Outside an activation of $f$, $f(\vec{a})$ unfolds into $f$'s body; at an inner recursive call $f(\vec{b})$, the call is abstracted to a fresh variable $r$ with two coupled obligations:
  - **Checked**: $P[\vec{x} \mapsto \vec{b}] \wedge 0 \le V[\vec{x} \mapsto \vec{a}] \wedge V[\vec{x} \mapsto \vec{b}] < V[\vec{x} \mapsto \vec{a}]$
  - **Assumed for $r$**: $(\text{check holds}) \Rightarrow Q[\vec{x} \mapsto \vec{b}, \texttt{result} \mapsto r]$
- Crucially, the induction hypothesis is *guarded by the check that discharges it*, preventing a failing precondition or non-decreasing variant from manufacturing a vacuous assumption. Functions with recursion but no `variant` are never silently assumed sound; they remain outside SMT encoding and fall back to `BOUNDED` status (which exits `1` unless `--allow-bounded` is passed). In [`examples/recursive_contracts.bil`](../../examples/recursive_contracts.bil), Gauss's sum `sum_to(n)` ($2 \cdot \text{result} = n(n+1)$) and exponential bound `pow2(k)` ($\text{result} \ge k + 1$) are proved inductively by `z3` via this rule.

### 2.3 Floyd–Hoare Logic, Ghost Code, and Non-Circular Lemma Ordering

From Robert Floyd's inductive assertions [Floyd, 1967], C. A. R. Hoare's axiomatic basis [Hoare, 1969], and modern ghost-code disciplines (Why3 [Filliâtre, Gondelman & Paskevich, 2016] and Verus [Lattuada et al., 2023]), `bil` enforces strict stratification between **ghost** (`axiom`, `spec`, `proof`, `requires`, `ensures`, `invariant`, `variant`) and **executable** (`fn`, `let`, `assert`, `|>` pipelines) code.

Two soundness invariants enforced in [`src/wp.rs`](../../src/wp.rs) and [`src/smt.rs`](../../src/smt.rs) (hardened in Milestone 3, `v0.3.0`) prevent classic deductive verification pitfalls:
- **Non-circular lemma ordering**: `proof` lemmas are discharged strictly in declaration order; a lemma may assume only *previously proved* lemmas, never itself or later declarations.
- **Vacuous axiom detection**: During `bil verify`, `verify_program_with_prover` (`src/wp.rs`) automatically runs `check_ontology_consistency` whenever axioms are present and withholds inconsistent axioms from verification conditions rather than letting `false => Q` certify broken code (in addition to explicit `bil solve` consistency checks).

### 2.4 First-Order Logic, OntoLogic Taxonomies, and Open- vs. Closed-World Semantics

Unlike most program verifiers, `bil` treats **domain ontology** as a first-class language construct influenced by **Basic Formal Ontology (BFO)** [ISO/IEC 21838-2] and **Common Logic / CLIF** [ISO/IEC 24707] (via the OntoLogic `.logic` S-expression format, importable with `bil import-ontologic` in [`src/ontology.rs`](../../src/ontology.rs)).

- **`concept` hierarchies (`Child <: Parent`)** declare structured domain entities with inherited fields. [`src/ontology.rs`](../../src/ontology.rs) validates the inheritance graph as a strict DAG (rejecting cycles and undefined parents at check time) and supports SMT-backed taxonomic subsumption checking (`bil solve --subsumes Child Parent`).
- **Static contradiction linting** (`check_formula_contradictions` in [`src/ontology.rs`](../../src/ontology.rs)) detects immediate propositional contradictions ($P \wedge \neg P$) and pairwise contradictory numeric bounds ($x > 100 \wedge x < 50$) before a solver is even invoked.
- **Explicit Open-World vs. Closed-World Duality** ([`docs/SEMANTICS.md`](../SEMANTICS.md) §2): First-order quantification over concepts (`forall x in Concept : P(x)`, `exists x in Concept : P(x)`) has a deliberate, documented dual interpretation:
  - In **SMT verification (`bil solve`, `bil verify`)**, quantification uses the **Open-World Assumption (OWA)**: concepts are encoded as unary predicates `is_Concept` over an uninterpreted sort `Entity` with reflexive/transitive `subClassOf` axioms, so `(forall ((x Entity)) (=> (is_Concept x) P(x)))` must hold across *all* admissible models of the ontology.
  - In **runtime execution (`bil run`, `bil vm`, `bil build`)**, quantification uses the **Closed-World Assumption (CWA)**: it evaluates strictly over the finite set of `ConceptInstance` values materialized in the runtime store (respecting transitive `<:` inheritance), enforcing domain axioms like `SeparationOfDuties` over live operational records.
  - In **bounded cross-checking (`bil verify`)**, `wp.rs` synthesizes finite witnesses combining boundary integers ($c-1, c, c+1$), ADT variants, lists, and homogeneous/skewed multi-field `ConceptInstance` combinations.

Making the OWA/CWA boundary explicit avoids a notorious confusion in knowledge-representation tooling where users assume database-style closed-world checks constitute mathematical proof, or conversely assume open-world ontology axioms execute automatically on live records.

### 2.5 Hindley–Milner Type Inference with Directional Nominal Subtyping

`bil`'s type checker ([`src/types.rs`](../../src/types.rs), 1,192 LOC) combines **Damas–Milner / Algorithm W type inference** [Damas & Milner, 1982] with **nominal `concept` subtyping (`<:`)** [Cardelli, 1988] and **algebraic data types (ADTs)**:

- **Directional subtyping (`actual <: expected`)**: Hardened in Milestone 5 (`v0.5.0`), unification distinguishes subtype directionality rather than collapsing subtyping into symmetric equality. Function types are contravariant in parameter types and covariant in return types.
- **Least-upper-bound joining (`join_types`)**: Lists, `if … fi` / `match` branches, equality comparisons (`==`/`!=`), and membership (`in`) compute their joined type via the ontology registry's `common_ancestor`.
- **Operator constraints**: Arithmetic and relational operators enforce strict type constraints (`%` requires `Int`; `-`, `*`, `/`, `<`, `<=`, `>`, `>=` require `Int | Float`; `+` accepts `Int | Float | String`).
- **ADT exhaustiveness & subexpression spans**: Pattern `match` expressions require exhaustive coverage over ADT variants, and since `v0.6.0` every expression node's source span is tracked (`Program::expr_spans`) so type diagnostics pinpoint the exact offending operator or subexpression rather than the enclosing declaration header.

### 2.6 Reactive State Machines, Explicit-State BFS, LTL Fairness, Timed Guards, and BMC

To verify concurrent protocols, interlocks, and supervisory controllers without leaving the language, `bil` incorporates a reactive state-machine construct (`system`) drawing on **Owicki–Gries / Lamport transition systems** [Owicki & Gries, 1976; Lamport, 1994, 2002], **Pnueli's Linear Temporal Logic (LTL)** [Pnueli, 1977], and **SPIN/Promela explicit-state exploration** [Holzmann, 1997]:

- **Explicit-state BFS (`src/model_check.rs`, 1,044 LOC)**:
  - Each `system` declares typed `state` variables with initializers, safety `invariant`s, optional termination `variant`s, optional `terminal` predicates, `temporal` properties, and nondeterministically interleaved guarded `transition`s with simultaneous variable updates.
  - Breadth-first exploration guarantees that any safety or deadlock ($\neg BB$ in a non-terminal state) counterexample is a **shortest-path trace**.
  - States are hashed using an injective length-prefixed canonical encoder (`encode_value_canonical`) preventing delimiter-injection hash collisions across strings, nested lists, records, and ADT variants.
  - Parent-pointer trace reconstruction uses $O(1)$ metadata per visited state. If `--max-states N` is hit, exploration records `complete = false` (`truncated_at = Some(N)`) and tracks `truncated_frontier` states so unexpanded frontier nodes are **never** falsely reported as deadlocks or liveness failures.

- **LTL Temporal Properties & Weak Fairness (Justice)**:
  - `bil` supports `always(P)` ($\Box P$), `eventually(Q)` ($\Diamond Q$), and response `P ~> Q` / `leads_to(P, Q)` ($\Box(P \Rightarrow \Diamond Q)$).
  - For liveness properties, `model_check.rs` precomputes `q_holds` once and runs **Tarjan's Strongly Connected Components (SCC) algorithm** [Tarjan, 1972] over the reachable $\neg Q$ subgraph.
  - A cycle $C$ inside $\neg Q$ is reported as a genuine liveness violation (rendered as a stem-plus-cycle **fair lasso counterexample**) if and only if it satisfies **Weak Fairness (Justice)**: no transition $t$ that exits $C$ is continuously enabled at every state $s \in C$. This filters out unrealistic scheduler starvation while catching genuine environmental or design livelocks—as demonstrated by the seeded cobot and infusion-pump liveness bugs.

- **Discrete-Time Guards (`clock` / `deadline`, `src/timed.rs`, 305 LOC)**:
  - Real supervisory controllers run on periodic scan cycles (e.g., `clock scan period 1ms`, `deadline CutOnDetect: detected => !lamp within 3ms in phase == Soak`).
  - Rather than adding a separate timed-automaton engine, `bil::timed` lowers every deadline immediately after parsing into ordinary state and safety invariants using $n = \lceil W / P \rceil$ scans (rejecting $W < P$ and checking against overflow):
    - Pending latch flag: `__run_D <- (__run_D || (G && L)) && !R` (phase guard $G$ starts the timer but a phase change never cancels an already running deadline).
    - Consecutive pending scan counter: `__t_D <- if pending then __t_D + 1 else 0`.
    - Three synthesized invariants:
      - `Deadline_D`: `__t_D >= n => R` (response meets deadline).
      - `Latch_D`: `__run_D => (L || R)` (latched fault cannot silently vanish before response).
      - `Stall_D`: `pending => (some transition guard is enabled)` (deadlocking or terminating with a pending deadline cannot freeze the scan counter below $n$ to pass vacuously).
  - Because lowering produces an ordinary `system`, **explicit-state `model-check`, symbolic `model-check --bmc`, and `bil emit-verus` all verify deadlines automatically** with zero duplicated semantics.

- **Symbolic Bounded Model Checking (`model-check --bmc k`)** [Biere et al., 1999]:
  - Unrolls the `Int`/`Bool` transition relation up to depth $k$ in SMT-LIB2 (`emit_symbolic_bmc_smt2`), checking whether any safety invariant (including lowered `Deadline_`/`Latch_`/`Stall_` invariants) can be falsified in $\le k$ steps.
  - Systems containing state variables or expressions outside the `Int`/`Bool` BMC encoder subset fail closed with `BMC not applicable to system …` and exit code `1` rather than printing an empty success.

---

## 3. Compiler, Solver, and Proof-Checking Architecture

### 3.1 The Three-Level IR (`HIR -> VIR -> LIR`) and Ghost Erasure

Because a single surface AST cannot cleanly serve ontology reasoning, weakest-precondition VC generation, and low-overhead native compilation simultaneously, `bil` lowers programs through a **three-level intermediate representation** (`src/ir/`, inspectable via `bil dump-ir --level hir|vir|lir|all`):

```mermaid
flowchart TD
    SRC["Surface .bil Source (dual ASCII/Unicode)"] --> PARSE["Lexer + Pratt Parser (src/lexer.rs, src/parser.rs)"]
    PARSE --> TIMED["Timed Guard Lowering (src/timed.rs: Deadline_/Latch_/Stall_)"]
    TIMED --> CHK["OntoLogic DAG + Contradiction Lint + HM Subtyping (src/ontology.rs, src/types.rs)"]
    CHK --> HIR["Level 1: HIR (src/ir/hir.rs) — Flattened concepts, desugared |>, resolved types"]
    HIR --> VIR["Level 2: VIR (src/ir/vir.rs) — Stratified Spec / Proof / Exec modes"]
    VIR -->|Ghost & Proof Path| VERIFY["WP VC Gen + Unfolding (src/wp.rs, src/unfold.rs)"]
    VERIFY --> SMT["SMT Bridge (src/smt.rs): z3 (+ proof_check.rs) | cvc5 | vampire | bil-smt"]
    VERIFY --> SAMP["Bounded Cross-Check Sampler (IPOG pairwise, 10k budget)"]
    VIR -->|Reactive Path| MC["Explicit-State BFS + LTL Tarjan SCC + Symbolic BMC (src/model_check.rs)"]
    VIR -->|Deductive Rust Path| VERUS["Verus Emitter (src/verus.rs -> verus! step_i / next)"]
    HIR -->|Ghost Erasure| LIR["Level 3: LIR (src/ir/lir.rs) — Ghost annotations stripped, asserts kept"]
    LIR --> VM["Bytecode VM (src/vm.rs)"]
    LIR --> AOT["Native ELF AOT via rustc (src/codegen.rs + runtime_prelude.rs)"]
    TIMED --> EVAL["Tree-Walk Evaluator (src/eval.rs)"]
```

- **Level 1 — `HIR` (`src/ir/hir.rs`, 671 LOC)**: Flattens `concept` inheritance layouts (`Child <: Parent`), desugars `|>` pipelines and `_` partial-application placeholders into explicit `PipeStage` nodes, and attaches resolved `Type` annotations to every expression and declaration.
- **Level 2 — `VIR` (`src/ir/vir.rs`, 121 LOC)**: Stratifies items into `VirMode::Spec` (`axiom`, `spec`), `VirMode::Proof` (purely generated verification conditions decoupled from solver execution), and `VirMode::Exec` (functions and transition systems).
- **Level 3 — `LIR` (`src/ir/lir.rs`, 274 LOC)**: Performs **ghost erasure** (`lower_with_ghost_erasure`), stripping `axiom`, `spec`, `proof`, `requires`, `ensures`, `refines`, `invariant`, and `variant` annotations while preserving top-level `assert` statements and recording `erased_ghost_count`. Lowered GCL constructs (`GuardedSelect`, `GuardedLoop`) carry zero runtime proof overhead.

### 3.2 Triple-Backend Operational Parity and Arithmetic Semantics

`bil` executes programs through three independent backends:
1. **Tree-Walk Evaluator (`bil run`, `src/eval.rs`, 929 LOC)** with `--seed N` and `--trace`.
2. **Register/Stack Bytecode VM (`bil vm`, `src/vm.rs`, 892 LOC)** executing ghost-erased `LIR` with `--seed N` and `--dump-bytecode`.
3. **Standalone Native ELF AOT Compiler (`bil build`, `src/codegen.rs`, 905 LOC + `src/runtime_prelude.rs`, 239 LOC)** emitting self-contained Rust compiled via `rustc -O` with **zero external runtime crate dependencies** (only Rust `std`), including a runtime concept instance store for `is_a` and `choose`.

All three backends share one operational semantics module (`src/semantics.rs`, 138 LOC) verified by a **3-way differential equivalence suite** (`tests/differential.rs`):
- **Checked 64-bit signed arithmetic (`i64`)**: `checked_add`, `checked_sub`, `checked_mul`, `checked_neg` raise deterministic runtime errors on overflow (including `-i64::MIN` and `i64::MIN / -1`) rather than wrapping silently or diverging between debug and release profiles.
- **Euclidean division and modulus**: `checked_div_euclid` and `checked_rem_euclid` enforce $a = b \cdot q + r$ with $0 \le r < |b|$ (e.g., `(-7) / 3 == -3`, `(-7) % 3 == 2`), matching SMT-LIB2 `(div (- 7) 3)` and `(mod (- 7) 3)` exactly—avoiding the truncating-toward-zero mismatch between Rust `/` and SMT-LIB2 `div`.
- **Identical deterministic PRNG and resource bounds**: All three backends use `Xorshift64*` seeded by `--seed` for nondeterministic GCL branch selection, and enforce uniform safety bounds: `MAX_CALL_DEPTH = 64`, `100,000` iterations per `do … od` loop, `100,000`-element cap on materialized integer ranges (`..`, `..=`), `DEFAULT_VM_MAX_STEPS = 1_000_000`, `MAX_PARSE_DEPTH = 128`, and `MAX_SOURCE_BYTES = 16 MiB` (`src/cli.rs`).

### 3.3 External SMT-LIB2 Bridge and Concrete Counterexample Recovery

`src/smt.rs` (1,245 LOC) implements a clean `SolverBackend` abstraction (`ProcessSolver`, `MockSolver`) driving external `z3`, `cvc5`, or `vampire` binaries (located via `BIL_<NAME>_PATH`, `BIL_SOLVER_DIR`, `~/.local/bin`, then `PATH`) or the in-repo `bil-smt` engine:
- **Incremental batching & caching**: Multi-obligation `if … fi` and `do … od` functions share one incremental `(push 1)` / `(pop 1)` solver session (`run_smt_incremental_batch_with_prover`) with an in-memory `SMT_CACHE`.
- **Hardened subprocess execution**: The SMT-LIB2 script is written on a dedicated thread while stdout/stderr are drained non-blockingly under a hard wall-clock timeout (`BIL_SOLVER_TIMEOUT_MS`); hung solvers are killed and reported as `Unknown` rather than deadlocking on 64 KiB OS pipe buffers.
- **Strict sort mapping**: `map_type_to_smt_opt` rejects unsupported non-nullary parameter sorts by returning `None` rather than unsoundly erasing them to `Int`.
- **Concrete counterexample extraction**: When a refutation query returns `sat`, `attach_model` re-runs with `(get-model)` and renders concrete parameter bindings (e.g., `Counterexample: { x = 37 }`) in the exact same format as the bounded sampler.

### 3.4 Measured Solver Independence: The In-Repo `bil-smt` Decision Procedure

Before writing a single line of solver code, the `bil` project ran an explicit **architecture analysis and measurement gate** ([`docs/SOLVER-CONSIDERATIONS.md`](../SOLVER-CONSIDERATIONS.md), [`docs/SOLVER-MEASUREMENT.md`](../SOLVER-MEASUREMENT.md), Roadmap 8.1.1). The analysis explicitly ruled out building a general SMT solver (Option E: 12–24+ months of heuristic tuning, undecidable quantified arithmetic, and acute soundness-bug risk) and instead asked an empirical question: *what logical fragment do `bil`'s real domain models actually emit?*

Instrumenting `BIL_Z3_PATH` across all 14 `examples/domains/*.bil` files (`36` SMT-LIB2 scripts, `149` `check-sat` calls, `136` `push` commands) yielded a striking result:

| SMT-LIB2 Feature | Measured Occurrences | Scripts Using It (of 36) |
| :--- | ---: | ---: |
| `Int` | 237 | 34 |
| `Bool` | 46 | 24 |
| `declare-sort` (always `Entity`) | 36 | 36 |
| `declare-fun` with arguments (over `Entity`) | 94 | 24 |
| `forall` (59 of 59 binders over `Entity`) | 29 | 13 |
| `ite` | 19 | 2 |
| `*` (100% linear: at least one constant operand) | 93 | 8 |
| `div` / `mod` (only `div` by the constants 5 and 10; 0 `mod`) | 13 | 3 |
| `String` (only in `declare-fun` signatures; never asserted) | 18 | 12 |
| `Real`, `exists`, `Array`, `datatype`, `define-fun`, nonlinear `*` | **0** | **0** |

Every single domain-model query fell inside a clean, **decidable** many-sorted fragment. Based on that measurement, Milestone 8 (`v0.8.0`) implemented **`bil-smt`** (`src/bil_smt.rs`, 3,599 LOC, pure Rust, zero extra dependencies):

1. **Exact Fragment Gate (`OutOfFragment`)**: Accepts only `Int`, `Bool`, `String` (equality/disequality/`ite`), and at most one uninterpreted sort `Entity`; linear integer arithmetic (`+`, `-`, constant `*`, positive-constant Euclidean `div`/`mod`, `abs`, comparisons); Boolean connectives, `ite`, `let`; uninterpreted functions `(Entity … Entity) -> Int|Bool|String` (never returning `Entity`); and universal quantifiers `(forall ((x Entity) …) body)` with no `exists` and no `forall` over `Int`. Anything outside this fragment is **rejected immediately with `Verdict::Unknown`** (`outside bil-smt fragment: …`)—never guessed.
2. **Finite Herbrand Instantiation**: Because no function symbol constructs new `Entity` values and no `exists` over `Entity` occurs, the Herbrand universe of `Entity` is finite (a many-sorted analogue of the Bernays–Schönfinkel / Effectively Propositional class). Instantiating every `(forall ((x Entity)) body)` over the declared `Entity` constants (or one fresh witness constant when none are declared) is **equisatisfiable** and eliminates all quantifiers cleanly into `QF_UFLIA`.
3. **Ackermannization + DPLL(T) + Exact `i128` Fourier–Motzkin / Omega Elimination**: Uninterpreted functions over `Entity` are eliminated via Ackermann congruence constraints [Ackermann, 1954], yielding pure `QF_LIA` decided by DPLL(T) [Nieuwenhuis, Oliveras & Tinelli, 2006] coupled with bound propagation and exact `i128` Fourier–Motzkin / Omega integer elimination [Pugh, 1991].
4. **Independent Model Verification**: Every candidate `sat` model is independently evaluated against the original unreduced assertions before `bil-smt` returns `Verdict::Consistent` and emits `(get-model)` values.
5. **Repo-Wide Differential Soundness Gate**: `src/bil_smt.rs` contains an automated differential test (`repo_wide_soundness_gate_matches_z3_on_all_examples_and_tests`) that runs every SMT query generated across `examples/`, `examples/domains/`, `examples/domains/seeded_bugs/`, and inline test suites through both `bil-smt` and `z3`, asserting **zero soundness disagreements** (and 100% exact `sat`/`unsat` agreement on every in-fragment query).

Under `--prover auto`, `bil` uses an installed external solver (`z3`, `cvc5`, `vampire`) when present and falls back automatically to `bil-smt` when none is found, labelling proofs `PROVED (by bil-smt)`. In `tests/domain_examples.rs`, with all external solver environment variables and `PATH` poisoned to `/nonexistent`, `bil-smt` alone proves all **147/147** obligations across the 14 domain models, passes ontology consistency and subsumption (`bil solve`), proves symbolic BMC on applicable systems, and catches all **11/11** seeded bugs (including concrete `get-model` counterexample values for `reactor_trip_shared_input.bil`).

### 3.5 Shrinking Solver Trust: LCF-Style `z3` Proof Certificate Checking (`proof_check.rs`)

Even mature industrial SMT solvers occasionally suffer soundness bugs—a wrong `unsat` makes a verifier print `PROVED` for a false contract. Adopting the **LCF principle** [Milner, 1972]—separate untrusted proof *search* from a small, independent proof *checker*—Milestone 8.2 (`v0.8.1`) added **`src/proof_check.rs`** (1,557 LOC).

Whenever `z3` returns `unsat` (`Verdict::Inconsistent`)—whether on a single query or an incremental `(push 1)`/`(pop 1)` batch in `verify`, `solve --subsumes`, or `model-check --bmc`—`src/smt.rs` re-runs `z3` with `(set-option :produce-proofs true)` and `(get-proof)` and validates the emitted natural-deduction / resolution proof DAG in `check_z3_proof` before accepting `PROVED`:

- **Premise & Root Integrity**: `asserted` leaves must carry zero subproofs and `(asserted false)` is rejected unless `(assert false)` actually appeared in the input script; the root proof node must conclude `false` with **zero undischarged hypotheses**. Any missing, malformed, or unverified proof certificate downgrades `z3`'s `unsat` to `Verdict::Unknown`—never silently accepting an unchecked proof.
- **Semantically Checked Propositional, Equality & Congruence Rules**: Validates hypothesis tracking and `lemma` discharge, `mp`/`mp~`, `unit-resolution`, `and-elim`, `not-or-elim`, `true-axiom`, `iff-true`, `iff-false`, propositional and `ite` branch `def-axiom` tautologies, and equality/congruence (`refl`, `symm`, `commutativity`, `trans`/`trans*`, recursive `monotonicity`).
- **Independently Re-Proved Arithmetic Theory Lemmas (`(_ th-lemma arith …)`)**: Rather than trusting Z3's simplex/Farkas arithmetic engine as a black box, `verify_arith_th_lemma` negates the lemma conclusion against its sub-proof premises, propagates tight constant bounds ($x \ge c \wedge x \le c \Rightarrow x = c$), injects Euclidean `div`/`mod` range axioms, splits negated equalities, and independently proves linear integer unsatisfiability via **GCD-tightened `i128` Fourier–Motzkin elimination**.
- **Current Checker Scope Boundary (Honest Accounting)**: Unlike a full ITP proof-reconstruction kernel, `src/proof_check.rs` does *not* yet check full input-assertion membership for arbitrary non-`false` `asserted` leaves, and currently validates structural well-formedness (rather than full semantic re-derivation) for `rewrite`, `nnf-*`/`iff~`/`quant-intro`/`elim-unused`, `quant-inst`, the general `(or …)` clausification fallback in `def-axiom`, and non-`arith` `th-lemma` steps. Thus Phase 8.2 substantially shrinks trust in Z3's arithmetic and resolution core while leaving full assertion-set and rewrite-rule verification as future hardening.

### 3.6 Refinement Export to Verus (`bil emit-verus`)

`bil` treats [Verus](https://github.com/verus-lang/verus) [Lattuada et al., 2023] both as an architectural inspiration (`Spec`/`Proof`/`Exec` mode stratification) and as a **downward deductive compilation target** (`src/verus.rs`, 727 LOC). `bil emit-verus` translates a `.bil` program into self-contained `verus! { … }` Rust:

- `concept` definitions and ADTs become Rust `struct`/`enum` types; `spec` and `proof` become Verus `spec fn` and `proof fn`; pure executable `fn`s receive `spec_<name>` twins linked by `ensures result == spec_<name>(…)` plus `decreases` clauses from `variant`.
- Each `system` emits:
  - A `<Name>State` struct and `pub open spec fn invariant(&self) -> bool` (including lowered `Deadline_`/`Latch_`/`Stall_` invariants for timed systems).
  - `pub fn init() -> (s: Self)` proving `ensures s.invariant()`.
  - One `pub fn step_<i>(&mut self)` per guarded transition proving $\{I \wedge g_i\}\; u_i\; \{I \wedge \text{post}_i\}$ with simultaneous update semantics (evaluating all RHS expressions on the pre-state before mutating fields).
  - A `pub open spec fn next(pre: <Name>State, post: <Name>State) -> bool` transition relation over which downstream hand-written Rust implementations can prove refinement.

Verified against pinned Verus `0.2026.10.26.d17fbd0` (`scripts/VERUS_VERSION`) in `tests/verus_emit.rs`:
- All **14/14** domain models in `examples/domains/` emit Verus Rust that compiles and verifies with **0 errors** (`ALLOWLIST` is empty).
- Of the **11** seeded bugs in `examples/domains/seeded_bugs/`, Verus rejects all **6** inductive transition-system safety bugs (`bms_fault_always_opens`, `mqtt_unordered_transport`, `reactor_slow_sis`, `spe_late_cutoff`, `spe_overtemp_only_in_soak`, `spe_slow_thermal_loop`) with `"postcondition not satisfied"`, while the remaining **5** are explicitly documented as outside `step_<i>` safety refinement (2 LTL liveness bugs; 3 non-inductive/non-transition-system bugs: `cyber_noncompliant_grant`, `reactor_trip_shared_input`, and `tls_early_finished`, which lacks the inductive helper invariant `FinishedHasCert` needed for one-step preservation and is caught by `bil model-check`).

---

## 4. Where `bil` Excels: Engineering Workloads and Empirical Evidence

`bil` is not intended to replace general-purpose systems languages or interactive mathematical proof assistants. It is engineered for **six concrete workloads** where unifying domain rules, contracts, state machines, and executable data pipelines yields disproportionate verification leverage:

1. **Safety-Critical Supervisory Logic, Interlocks, and Protocol Modeling**:
   - Across the 14 domain models in `examples/domains/` (covering semiconductor SE-gated SPE annealing, IEC 61511 exothermic reactor 2oo3 SIS, ISO/TS 15066 cobot speed-and-separation monitoring, surgical teleoperation virtual fixtures, FDA GPCA infusion pumps, ISO 13851/13855 hydraulic press guarding, MQTT 3.1.1 QoS 2 + NAMUR NE 43 telemetry, fixed-point anti-windup PI control, NASA Safeguard-style geofencing, ISO 15622 ACC, fly-by-wire envelope protection, BMS contactor weld/precharge sequencing, MUTCD traffic preemption + Generalized Railroad Crossing, and zero-trust TLS/lockout/SoD policies), live `bil` v0.8.1 execution produces:
     - **147 / 147** proof obligations `PROVED` (**0** left to bounded sampling) under both proof-checked `z3` and standalone `bil-smt`.
     - **16** reactive `system` models exhaustively explored (**518** reachable states total, including **368** states for the timed `SpeAnneal` controller) and **14** LTL temporal properties proved under weak fairness.
     - **11 / 11** one-line seeded bugs—each modeled on a documented industrial failure mode—caught with concrete counterexamples, shortest-path traces, or fair lassos.
     - **3 / 3** execution backends (`run`, `vm`, `build`) producing identical runtime output.

2. **Specification–Implementation Co-Evolution Without Drift**:
   - In `cybersecurity_zero_trust.bil`, the token-bucket functions (`refill`, `spend`), the `LoginLockout` and `ClientHandshake` state machines, the `SeparationOfDuties` FOL axiom over `Grant`, and the `|>` audit pipeline over `AccessRequest` records live in 116 lines of one file. Changing a field name, tightening a threshold, or dropping a guard immediately triggers type checking, WP proof, model checking, and pipeline regression in one pass (`bil all`).

3. **Zero-External-Solver CI Verification for Linear + Ontological Domain Models**:
   - Because `bil-smt` decides the exact linear-arithmetic + finite-`Entity` fragment measured across all 14 domain models, organizations with strict air-gapped or supply-chain-constrained CI environments can run `bil check`, `bil solve`, `bil verify`, `bil model-check`, `bil model-check --bmc`, `bil run`, and `bil vm` from a single pure-Rust binary with **2 direct crate dependencies** and **0 external C++ solver binaries**.

4. **Rapid, Multi-Modal Counterexample Discovery (Human & Agentic Loops)**:
   - Formal verification fails in practice when error feedback is opaque. `bil` pairs four complementary diagnostic surfaces:
     - Concrete parameter witnesses from boundary-guided + IPOG pairwise sampling (`SAMPLE_BUDGET = 10,000`) and SMT `(get-model)` assignments (`Counterexample: { t1 = …, t2 = …, t3 = … }`).
     - Shortest-path BFS state traces for safety invariants, deadlocks, and timed deadlines (`Deadline_`, `Latch_`, `Stall_`).
     - Fair lasso traces (prefix + cycle) exposing subtle environmental vs. controller liveness boundaries.
     - Machine-readable `--json` output and exact subexpression source spans (`Line:Col`), supporting automated CI gates and agentic verification loops.

5. **Bridging High-Level Design Models to Verus-Verified Rust**:
   - Writing raw `verus!` state-machine specs and inductive invariants from scratch is high-friction when the protocol itself is still evolving. `bil` lets teams iterate on the protocol with instant explicit-state BFS and LTL liveness checks, identify the necessary inductive helper invariants (such as `FinishedHasCert` in `ClientHandshake`), and then emit verified `step_<i>` and `next` Rust skeletons via `bil emit-verus` as the contract boundary for hand-written systems Rust.

6. **Auditable, Pedagogical, and Research-Grade Formal Methods**:
   - At `20,511` lines of pure Rust across 30 readable modules (with `130` tests, `12` integration test suites, `3` `cargo-fuzz` targets, and a local CI gate `scripts/ci.sh` enforcing `clippy -D warnings`, a `78%` line-coverage floor [measured at `80.7%` in v0.6.0], pinned Verus verification, and `cargo audit` with `0` advisories), a single engineer or graduate seminar can read the entire pipeline—from Pratt parser and Algorithm W to Tarjan SCC, Ackermannization, Fourier–Motzkin elimination, and LCF proof checking.

---

## 5. Anticipating the Critics: Steelmanned Objections and Defensible Positions

A credible formal-methods tool must survive the harshest scrutiny from verification researchers, language designers, and practicing safety engineers. Below are the five strongest objections to `bil`, stated in their most forceful form, followed by an intellectually honest engineering defense.

### 5.1 "Why Build a New Language Instead of Using Dafny, Verus, TLA+, Lean 4, or SPARK?"

**The Objection.** Building a new language splits community attention, lacks mature IDE tooling and libraries, and duplicates decades of engineering already invested in Dafny, Verus, TLA+, Lean 4, and SPARK. Why not write domain ontologies in OWL, protocols in TLA+, and implementations directly in Verus or Dafny?

**The Defense.** That multi-tool workflow is precisely the status quo that causes **semantic seam drift**. In practice, teams using TLA+ for design and Rust/Verus or C/SPARK for implementation maintain two completely unrelated type systems, state representations, and arithmetic conventions; the translation between them is manual, unaudited, and decays on the first sprint after release. None of the established single-paradigm tools natively unify:
1. BFO/CLIF-style nominal `concept` hierarchies with open-world SMT subsumption and closed-world runtime enforcement,
2. Dijkstra's demonic `if … fi` / `do … od` GCL with refinement (`refines`),
3. Explicit-state BFS + Tarjan-SCC weak-fairness LTL model checking + discrete scan-cycle `clock`/`deadline` lowering, and
4. Ghost-erased executable `|>` data pipelines *plus* deductive Verus `step_<i>`/`next` code generation.

`bil` is not trying to displace Verus for writing a verified Linux kernel page allocator, nor Lean 4 for formalizing algebraic topology. Rather, `bil` is a **front-end specification, supervisory-modeling, and verification language** that fills the empty space *between* abstract design modelers (TLA+/Alloy) and low-level verified systems code (Verus/SPARK)—and explicitly *exports* to Verus instead of competing with it on low-level systems Rust.

### 5.2 "Isn't Combining OntoLogic, GCL, FOL, LTL, VM/AOT, and Verus Emission Kitchen-Sink Design?"

**The Objection.** Combining six paradigms in a ~20.5 KLOC codebase risks becoming a shallow jack-of-all-trades where features interact poorly, corner cases multiply, and every subsystem is weaker than a dedicated tool.

**The Defense.** This criticism is fair *if* the features are bolted onto a monolithic AST with ad-hoc semantics. `bil` avoids kitchen-sink entanglement through three strict architectural boundaries:

1. **One Shared Core, Strict IR Stratification**: Every surface feature lowers through `HIR -> VIR -> LIR` ([`src/ir/`](../../src/ir/)). Timed guards (`src/timed.rs`) do not introduce a fourth verifier—they desugar *once* after parsing into plain `system` state and invariants, so BFS, BMC, and Verus all inherit timed semantics automatically. Ghost constructs (`axiom`, `spec`, `proof`, `requires`, `ensures`, `invariant`, `variant`) vanish completely at `LIR`, so `vm.rs` and `codegen.rs` never know they existed.
2. **Shared Semantic Primitives**: Arithmetic (`src/semantics.rs`), substitution/free-variable utilities (`src/expr_utils.rs`), and builtins (`src/builtins.rs`) are centralized rather than re-implemented per backend, and operational equivalence across `eval`, `vm`, and native AOT is locked down by `tests/differential.rs`.
3. **Deliberate Scope Discipline**: Every feature earns its keep in the 14 real-world domain models: `concept` + `axiom` model domain invariants and separation of duties; `fn` + GCL prove control laws, voting logic, and rate limiters; `system` + `clock`/`deadline` + `temporal` verify supervisory interlocks and liveness; `|>` pipelines audit concrete wafer/telemetry/request batches; and `emit-verus` carries the inductive safety invariants into Rust.

Where a subsystem *is* narrower than a dedicated tool (for example, discrete-scan time rather than dense-time UPPAAL clocks, or no heap/pointer reasoning), `bil` states that boundary explicitly and fails closed rather than silently approximating.

### 5.3 "Isn't an In-Repo Solver (`bil-smt`) Redundant with Z3 or Doomed to Incompleteness?"

**The Objection.** Writing an SMT solver in 3,599 lines of Rust is classic Not-Invented-Here syndrome: it can never rival Z3 or cvc5 on hard industrial formulas, it will always be incomplete outside a toy fragment, and custom solvers are notorious for subtle soundness bugs.

**The Defense.** This exact objection was analyzed *before* writing `bil-smt` in [`docs/SOLVER-CONSIDERATIONS.md`](../SOLVER-CONSIDERATIONS.md), which explicitly rejected building a general SMT solver ("Option E") for those very reasons. `bil-smt` is neither a Z3 competitor nor a heuristic gamble—it is a **measurement-justified, fragment-complete fallback** ("Option D") built under four strict constraints:

1. **Empirical Justification First**: [`docs/SOLVER-MEASUREMENT.md`](../SOLVER-MEASUREMENT.md) measured every query emitted across all 14 domain models (`36` scripts, `149` `check-sat` calls) and proved empirically that 100% of them lie in `QF_LIA + Bool + ite + uninterpreted Entity + forall Entity`.
2. **Exact Decidability Inside, Fail-Closed Outside**: Within its declared fragment, finite Herbrand instantiation + Ackermannization + DPLL(T) + exact `i128` Fourier–Motzkin/Omega elimination is a **complete decision procedure**, not a heuristic. Outside the fragment (e.g., nonlinear multiplication in `sum_to` of `recursive_contracts.bil`, `forall` over `Int` such as `forall d in 1..=min(a, b)` in `gcd_refinement.bil`, `Real`, or `exists`), `bil-smt` returns `Verdict::Unknown` immediately and defers to `z3`/`cvc5`/`vampire`.
3. **Defense Against Soundness Bugs**: Every `sat` answer is independently model-checked against the raw assertions, and CI runs a repo-wide differential soundness gate comparing `bil-smt` against `z3` across every example, seeded bug, and inline test query.
4. **Operational Payoff**: Users get zero-dependency verification (`PROVED (by bil-smt)`) for the entire 14-model domain suite with no external binaries installed, while keeping `z3` (now independently proof-checked by `proof_check.rs`!) as the default primary solver when present.

### 5.4 "What Is the Trusted Computing Base, and Why Keep Bounded Sampling Beside SMT?"

**The Objection.** Two sharp trust questions arise: (a) what must a user trust when `bil` prints `PROVED`? and (b) doesn't keeping a bounded sampling checker (`src/wp.rs`) alongside SMT invite confusion between testing and mathematical proof?

**The Defense — Explicit TCB Accounting.** Rather than hiding its TCB, `bil` layers and minimizes it depending on the verification mode:

| Verification Path | Trusted Components (TCB) | Removed from TCB |
| :--- | :--- | :--- |
| **`bil verify` (`z3` default, v0.8.1)** | Parser + `timed.rs` + Typechecker + `wp.rs` + `unfold.rs` + `smt.rs` encoder + **`proof_check.rs` (1,557 LOC)** + Z3's internal `rewrite`/`quant-inst`/non-`arith` rules and non-`false` `asserted` leaf matching | **Z3's propositional resolution, congruence, hypothesis-discharge, and `arith` theory-lemma engine** (every `unsat` is checked via `(get-proof)` down to `false` with 0 undischarged hypotheses, spurious `(asserted false)` rejected, and `arith` lemmas re-proved via `i128` Fourier–Motzkin) |
| **`bil verify --prover bil-smt`** | Parser + `timed.rs` + Typechecker + `wp.rs` + `unfold.rs` + `smt.rs` encoder + `bil_smt.rs` (3,599 LOC, differentially gated vs. `z3`) | All external solver binaries and C++ toolchains |
| **`bil model-check` (explicit BFS/LTL)** | Parser + `timed.rs` + Typechecker + `eval.rs` + `model_check.rs` (1,044 LOC) | All SMT solvers (when `complete == true`) |
| **`bil emit-verus` + Verus** | `verus.rs` translation faithfulness + Verus + Z3 (inside Verus) + Rustc | `bil`'s own `wp.rs`, `smt.rs`, `bil_smt.rs`, and `proof_check.rs` (Verus re-proves every safety invariant independently) |

This layered TCB is deliberately strong and explicitly bounded: `proof_check.rs` eliminates blind trust in `z3`'s resolution, congruence, and linear-arithmetic `unsat` steps (while honestly leaving full input-assertion membership and semantic checking of Z3's `rewrite`/`quant-inst` steps as future hardening); `bil-smt` eliminates external solver supply-chain dependence for the decidable domain fragment; and `emit-verus` provides a completely independent third-party deductive check of all emitted contracts and transition systems.

**The Defense — Why Bounded Sampling Exists and Cannot Masquerade as Proof.** `bil` keeps bounded cross-checking (`SAMPLE_BUDGET = 10,000`, constant-guided boundary values $c-1, c, c+1$, IPOG pairwise covering array + fixed-seed `Xorshift64*`) for **two strictly bounded purposes**:
1. **Fast concrete bug-finding and solver sanity cross-checking**: In `ProofObligation::decide_status_sampled` ([`src/wp.rs`](../../src/wp.rs)), a concrete bounded counterexample **always takes precedence** over an inconclusive or erroneous solver output (`Refuted > Proved > BoundedOnly > Unknown`). Even if an SMT encoding were buggy or timed out, a concrete failing assignment immediately refutes the obligation—and checks for `i64` overflow that unbounded SMT `Int` cannot see.
2. **Epistemic honesty enforced by exit code**: Since Milestone 5 (`v0.5.0`), any obligation left at `BOUNDED (N samples)` or `BOUNDED (10000 of M samples)` causes `bil verify` and `bil all` to **exit with status `1`** unless the user explicitly passes `--allow-bounded`. Similarly, `v0.8.1` made `bil solve` and `bil model-check --bmc` exit `1` on `unknown`/`INCONCLUSIVE`/`skipped`. Sampled evidence is structurally incapable of passing a CI proof gate by accident.

### 5.5 "What About State-Space Explosion, LTL-to-Verus Gaps, `Int` vs. `i64`, Nonlinear Math, and Ecosystem Maturity?"

**The Objection.** Even if the architecture is clean, real production engineering hits hard limits:
- Explicit-state BFS suffers exponential state-space explosion on large concurrent systems.
- `bil emit-verus` proves safety invariants (`step_<i>`), *not* LTL liveness (`~>`, `eventually`), and does *not* prove that hand-written production Rust refines `next`.
- SMT reasons over unbounded mathematical integers $\mathbb{Z}$, while `eval`/`vm`/`build` run checked `i64`—creating a soundness gap if overflow occurs on inputs outside the sampler's values.
- Nonlinear integer arithmetic, floating-point (`Real` / IEEE-754) reasoning, and general `do … od` SMT proofs (e.g., `examples/gcd_refinement.bil`, which currently requires `--allow-bounded` in v0.8.1) remain limited.
- `bil` has no industrial package ecosystem and is **not** a qualified tool under IEC 61508, ISO 26262, IEC 62304, or DO-330.

**The Defense.** Every single one of these limitations is real, and `bil`'s position is defensible precisely because it **names them upfront and engineers explicit mitigations where feasible**:

1. **State-Space Explosion**: Explicit BFS is intended for abstracted supervisory state machines (tens to tens of thousands of states, where exhaustive BFS + weak-fairness Tarjan SCC finishes in milliseconds—all 16 domain systems explore 518 states in well under a second). When state spaces grow, `bil` never silently truncates: `--max-states` flags `complete = false` and isolates `truncated_frontier`, while `model-check --bmc k` and inductive `emit-verus` step proofs provide unbounded-state safety verification without state enumeration.
2. **LTL Liveness and Hand-Written Rust Refinement Gap**: Proving fairness-dependent LTL liveness inside a deductive Rust verifier is an open research problem (e.g., Verus's `Anvil` / TLA-style liveness proofs require extensive manual ranking-function and fairness boilerplate). `bil` deliberately splits the burden: `bil model-check` proves LTL liveness on the finite supervisory model, while `bil emit-verus` proves inductive safety over `step_<i>` and emits `pub open spec fn next(pre, post)` as the formal specification boundary for downstream Verus proofs.
3. **Unbounded `Int` vs. Runtime `i64`**: This gap is explicitly documented in [`docs/SEMANTICS.md`](../SEMANTICS.md) §1.2 and mitigated in two complementary ways: (a) all three runtime backends enforce checked `i64` arithmetic that **fails loudly** on overflow rather than wrapping silently, and (b) `bil emit-verus` maps spec integers to `int` and exec integers to `i64`, forcing **Verus to prove overflow freedom on the exec side** (which is why domain functions like `refill` carry explicit range preconditions in `examples/domains/cybersecurity_zero_trust.bil`).
4. **Nonlinear Arithmetic, Floats, and `do … od` SMT Coverage**: `bil-smt` refuses nonlinear queries cleanly (`Unknown`); `z3` handles nonlinear integer polynomials where decidable (e.g., `2 * result == n * (n + 1)` in `examples/recursive_contracts.bil`), while floating-point verification is intentionally out of scope (fixed-point integer scaling is the standard practice for PLC/controller models). Unbounded SMT verification of `do … od` loops with recursive pure functions in invariants and `emit-verus` completeness for `RecordWith`/`let`/`match`/`List` are explicitly tracked as **Milestone 9 (`v0.9.0`)** in [`.planning/ROADMAP.md`](../../.planning/ROADMAP.md)—not swept under the rug.
5. **Tool Qualification & Ecosystem**: `bil` explicitly states that its models demonstrate method, not certification credit under IEC 61508 / ISO 26262 / IEC 62304 / DO-330, and that numeric constants in `examples/domains/` are illustrative parameters traced to graded sources rather than compliance claims.

### 5.6 Explicit Boundary Ledger: What `bil` Proves Today vs. Out of Scope

| Property / Capability | Status in `bil` v0.8.1 | Verification Engine & Guarantee |
| :--- | :--- | :--- |
| OntoLogic DAG acyclicity, directional HM subtyping, ADT exhaustiveness | **Proved statically** | `src/ontology.rs`, `src/types.rs` (`bil check`) |
| Static propositional & numeric-bound axiom contradictions | **Detected statically** | `check_formula_contradictions` (`bil check`) |
| Open-world ontology consistency & concept subsumption | **Proved (unbounded)** | `z3` (proof-checked) / `cvc5` / `vampire` / `bil-smt` (`bil solve`) |
| Straight-line & `if … fi` WP contracts, non-recursive call unfolding ($\le 16$ deep) | **Proved (unbounded)** | `wp.rs` + `unfold.rs` + SMT (`PROVED`, 147/147 on domain suite) |
| Recursive `fn` contracts with `variant` (well-founded induction) | **Proved (unbounded)** | `unfold.rs` (fresh `declare-const` + guarded IH) + `z3` (proof-checked); linear recursive contracts (`pow2`) also lie in `bil-smt`'s fragment, while nonlinear ones (`sum_to` using `n * (n + 1)`) return `Unknown` from `bil-smt` |
| `do … od` five-point total-correctness obligations | **Partial in v0.8.1** | Linear/non-recursive loops proved in SMT; recursive invariants (`gcd_refinement.bil`) currently `BOUNDED` (exit 1 unless `--allow-bounded`); Milestone 9.1 target |
| Finite-state `system` safety invariants, deadlock freedom, `variant` progress | **Proved exhaustively** | `model_check.rs` BFS (when `complete == true`; `truncated_frontier` isolated otherwise) |
| LTL `always`, `eventually`, `P ~> Q` under Weak Fairness (Justice) | **Proved exhaustively** | `model_check.rs` Tarjan SCC over $\neg Q$ subgraph (14/14 on domain suite) |
| Discrete scan-cycle timing (`clock` / `deadline`) | **Proved** | `timed.rs` lowers to `Deadline_`/`Latch_`/`Stall_` checked by BFS, BMC, and Verus |
| Symbolic bounded safety up to depth $k$ (`--bmc k`) | **Proved up to $k$** | `Int`/`Bool` systems only (4/14 domain files); non-`Int`/`Bool` exits `1` |
| Inductive `system` safety & `i64` overflow freedom in Verus Rust | **Proved independently** | `bil emit-verus` + Verus `0.2026.10.26.d17fbd0` (14/14 domain models; 6/6 seeded safety bugs rejected) |
| Dense/continuous real-time & hybrid plant dynamics | **Out of scope** | Discretized bands/scans only; requires UPPAAL / KeYmaera X / SpaceEx |
| Heap pointers, aliasing, ownership, lock-free memory models | **Out of scope** | Value-oriented language; delegate low-level Rust implementation to Verus |
| IEEE-754 floating-point error bounds | **Out of scope** | Use fixed-point `Int` scaling in verified contracts |
| LTL liveness inside Verus, or hand-written Rust refining `next` | **Out of scope** | Liveness stays in `model-check`; hand-written Rust refinement is user follow-on |
| DO-330 / IEC 61508 / ISO 26262 tool qualification | **Out of scope** | Research/engineering method demonstration, not certified qualification evidence |

---

## 6. Critical Analysis: `bil` Against Established Formal Languages and Tools

A rigorous evaluation must compare `bil` against the major families of formal verification tools on equal technical footing, crediting each competitor where it genuinely dominates and showing precisely where `bil` adds orthogonal value.

### 6.1 Comparative Matrix

| Tool / Language | Primary Paradigm | Logic & Solver Backend | TCB & Proof Checking | Concurrency & Temporal Logic | Execution & Codegen Story | Where It Beats `bil` | Where `bil` Excels or Complements It |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`bil` (v0.8.1)** | Unified ontology + GCL + contracts + reactive `system` + `\|>` pipelines | FOL + GCL WP + LTL; `z3`/`cvc5`/`vampire` + pure-Rust `bil-smt` | Small (~20.5 KLOC Rust); in-repo `z3` proof checker (`proof_check.rs`); Verus independent check | Explicit BFS + Tarjan-SCC LTL (`~>`, `eventually`) with weak fairness + discrete `clock`/`deadline` + `--bmc` | Interpreter, ghost-erased bytecode VM, standalone native ELF (`rustc`), Verus Rust emission | — | Single-file unification of ontology, contracts, LTL model checking, executable pipelines, and Verus emission; zero-solver fallback (`bil-smt`) |
| **TLA+ (TLC / Apalache / TLAPS)** [Lamport, 2002; Konnov et al., 2019] | Untyped set-theoretic temporal state-machine specification | Temporal Logic of Actions (ZF set theory); TLC explicit BFS, Apalache symbolic SMT, TLAPS multi-prover | TLC/Apalache trust JVM/Z3; TLAPS checks proofs via Zenon/Isabelle/SMT | Gold-standard stutter-invariant TLA, arbitrary LTL, weak & strong fairness, refinement mappings | Specification only (no native executable backend; manual translation to production code) | Far richer temporal expressiveness (strong fairness, stutter invariance, refinement proofs in TLAPS, symbolic Apalache over sets/records); proven industrial scale (AWS) | Static HM + nominal subtyping, built-in ontology & executable `\|>` pipelines, GCL algorithm refinement, native execution, and direct `emit-verus` Rust bridge |
| **Dafny** [Leino, 2010] | Verification-aware imperative/OO/functional programming language | Boogie IVL $\to$ Z3 (FOL + LIA/NIA + arrays/sets/seqs + dynamic frames) | Large (Dafny compiler + Boogie + Z3; no default proof-certificate checking) | Sequential focus (concurrency requires encoding transition systems manually as ghost state machines) | Production compilation to C#, Java, Go, Python, JavaScript, Rust | Vastly richer data structures (sets, multisets, maps, arrays, mutable heap with dynamic frames), mature IDE/LSP, automatic induction heuristics, production multi-target compiler | Native `system` explicit-state BFS & weak-fairness LTL liveness, built-in OntoLogic taxonomy/subsumption, `z3` proof checking (`proof_check.rs`), zero-external-solver `bil-smt` |
| **Verus** (+ **Kani**, **Prusti**) [Lattuada et al., 2023] | Deductive Rust verification (linear ghost types); Kani = CBMC BMC; Prusti = Viper separation logic | Verus: Rust $\to$ VIR $\to$ Z3; Kani: Rust MIR $\to$ CBMC bit-vector SAT/SMT; Prusti: Rust $\to$ Viper/Z3 | Verus: Rustc + Verus VIR + Z3; Kani: CBMC + SAT/SMT; Prusti: Viper + Z3 | Verus: tokenized state machines (user-proved); Kani: sequential/bounded UB; no built-in explicit LTL fairness checker | Compiles directly to production zero-cost systems Rust (unsafe, lifetimes, concurrency, bit-exact types) | Proves real production Rust (memory safety, ownership, bit-exact arithmetic, hypervisors & OS kernels such as AWS Nitro Isolation Engine); Kani checks real Rust UB | Rapid design-time BFS & LTL liveness exploration, timed deadlines, ontologies, and generating verified Verus `step_<i>`/`next` scaffolding automatically (`emit-verus`) |
| **Lean 4 / Rocq (Coq) / Isabelle/HOL** [Moura & Ullrich, 2021] | Interactive theorem provers (dependent type theory / HOL) | CIC / Martin-Löf DTT (Lean 4, Rocq) or HOL (Isabelle); tactic engines + hammers | **Gold-standard tiny trusted kernel** (LCF-style; external independent checkers exist) | Encodable as libraries (e.g., Iris separation logic, TLA embeddings), no built-in push-button BFS/LTL | Lean 4 compiles to C natively; Rocq/Isabelle extract to OCaml/Haskell/C (CompCert, seL4) | Unmatched mathematical expressiveness (higher-order logic, dependent types, arbitrary inductive proofs, `mathlib`, CompCert, seL4) and strongest possible kernel TCB | Push-button automation without interactive tactic programming; built-in explicit-state LTL model checking, concrete counterexample sampling, and low barrier for control/protocol engineers |
| **Alloy** [Jackson, 2002, 2012] | Relational structural & behavioral modeling | First-order relational logic + transitive closure + Alloy 6 LTL; Kodkod/Pardinus $\to$ SAT/SMV | Trusts Alloy analyzer + Kodkod + SAT/nuXmv; bounded-scope by design | Alloy 6 supports mutable relations and LTL bounded/symbolic model checking | Modeling & visualization only (no execution or code generation) | Expressive relational calculus (transitive closure, graphical instance visualizer) for structural architecture and data-model exploration | Unbounded deductive SMT proofs (`PROVED`, not scope-bounded), GCL algorithms with `variant`s, native execution, and Verus Rust generation |
| **SPARK Ada / Frama-C** | Industrial safety-critical verification for Ada and C | SPARK: GNATprove $\to$ Why3 $\to$ Alt-Ergo/Z3/CVC5; Frama-C: WP (Why3/SMT) + Eva (abstract interpretation) | Mature industrial TCB; **certifiable / qualifiable** toolchains (DO-178C, ISO 26262, EN 50128) | SPARK Ravenscar tasking / data-race freedom; Frama-C sequential C focus; no built-in LTL fairness checker | Direct production Ada/C binaries for avionics, rail, nuclear, automotive ECUs | Decades of industrial certification pedigree, bit-exact fixed/floating-point & C memory-model verification, commercial support | Concise high-level supervisory modeling, OntoLogic taxonomies, explicit-state LTL fairness checking, and lightweight single-binary workflow |
| **F\*** [Swamy et al., 2016] | Dependently typed functional language with algebraic effects & SMT | Dependent types + Dijkstra monads $\to$ Z3 | Large (F\* typechecker + SMT encoding + Z3; proofs generally not independently kernel-checked when SMT-discharged) | Encodable via monadic/separation-logic libraries (Steel/Pulse); no built-in explicit LTL model checker | Extracts to OCaml, F#, and low-level verified C (`KaRaMeL` / Low\*: HACL\*, EverParse) | Full dependent types + effect polymorphism + verified high-speed C extraction deployed in Firefox, Linux, and Windows | Dramatically simpler type discipline (HM + nominal subtyping vs. dependent types), built-in concurrent `system` BFS/LTL model checking, `z3` proof checking, and zero-solver `bil-smt` |
| **Why3** [Filliâtre & Paskevich, 2013] | Multi-prover deductive verification platform (`WhyML`) | Polymorphic FOL + algebraic types + ghost code $\to$ 15+ provers (Alt-Ergo, Z3, CVC5, Vampire, Rocq, Isabelle) | Why3 VC generator + prover sessions (can discharge hard goals in Rocq/Isabelle) | Sequential/imperative `WhyML` (no native concurrent LTL model checker) | Extraction to OCaml and C (subset) | Richest multi-prover orchestration, interactive proof-session persistence, theory library, and fallback from SMT to Rocq/Isabelle | Native reactive `system` BFS/LTL model checking, timed scan deadlines, OntoLogic `.logic` integration, pure-Rust `bil-smt`, and direct Verus Rust emission |

### 6.2 Tool-by-Tool Technical Comparison

#### TLA+ (TLC, Apalache, and TLAPS)
TLA+ [Lamport, 2002] is the benchmark for high-level concurrent and distributed systems specification. Its untyped ZF set theory, stutter-invariant temporal logic, strong and weak fairness, symbolic SMT model checker (Apalache [Konnov et al., 2019]), and interactive proof system (TLAPS) outclass `bil`'s `system` construct in pure distributed-protocol expressiveness—especially for parameterized consensus algorithms (Paxos, Raft) and refinement proofs between abstract and concrete temporal specs.

However, TLA+ is *purely* a specification language: it has no static type system in core TLA+ (Apalache adds optional type annotations), no ontology/subtyping layer, no executable data pipeline or native compiler, and no automated bridge to verified Rust. Teams must manually rewrite TLA+ designs in production languages and hope the implementation stays faithful. `bil` trades TLA+'s full set-theoretic generality for static Hindley–Milner type safety, co-located WP-verified functions and executable `|>` pipelines, and direct `emit-verus` generation of inductive Rust state machines.

#### Dafny
Dafny [Leino, 2010] is the premier verification-aware general-purpose programming language. Its dynamic-frames heap model, rich built-in mathematical collections (`set`, `multiset`, `seq`, `map`), calc-style equational proofs, automatic induction heuristics, and multi-target compilers (C#, Go, Java, Python, JavaScript, Rust) make it far stronger than `bil` for writing large verified imperative or object-oriented programs with mutable heap structures.

Conversely, Dafny has no native explicit-state BFS model checker, no LTL fairness engine, no timed scan-cycle lowering, and no first-class BFO/CLIF ontology layer with open-world subsumption. Moreover, Dafny's verification pipeline trusts Boogie and Z3 without proof-certificate checking and requires an external Z3 binary. `bil` excels where supervisory state-machine exploration (catching fair lassos and shortest-path races) and lightweight domain-axiom verification matter as much as function contracts—and where Z3 proof checking (`proof_check.rs`) or zero-external-solver CI (`bil-smt`) is valued.

#### Verus (and Rust Verification Peers: Kani, Prusti)
Verus [Lattuada et al., 2023] is a breakthrough in deductive systems verification: by encoding ghost `spec`/`proof` code and linear permissions directly in Rust, it verifies real, zero-overhead systems code (page tables, storage engines, hypervisor isolation layers). Its Rust ecosystem peers solve adjacent problems: **Kani** performs bit-precise bounded model checking (via CBMC) on real Rust MIR to find undefined behavior and panics, while **Prusti** translates Rust ownership into Viper separation logic.

All three operate *at the Rust implementation layer*, where developers pay the cognitive cost of lifetimes, ownership, bit-width overflows, and manual inductive strengthening right away—and none of them offer push-button explicit-state LTL liveness model checking. `bil` is explicitly designed as **Verus's upstream partner, not its rival**: teams design, ontology-check, and LTL-verify the supervisory model in `bil`, then run `bil emit-verus` to hand Verus a clean, already-inductive `step_<i>` / `next` Rust contract.

#### Lean 4, Rocq (Coq), and Isabelle/HOL
Interactive theorem provers (ITPs) occupy the summit of mathematical assurance. Lean 4 [Moura & Ullrich, 2021], Rocq (formerly Coq), and Isabelle/HOL have small, battle-tested trusted kernels capable of mechanizing arbitrary higher-order mathematics and landmark verified systems (CompCert, seL4, `mathlib`). When a theorem requires complex induction, real analysis, or a formally certified compiler with minimal TCB, ITPs are irreplaceable.

Their cost is human proof engineering: interactive tactic scripts demand specialized expertise, and ITPs do not natively provide push-button BFS state-space exploration, shortest-path counterexample traces, or fair LTL lasso finding. Interestingly, `bil`'s Phase 8.2 `proof_check.rs` borrows the **LCF kernel philosophy** from this family—checking Z3's `unsat` certificates independently—while preserving push-button SMT automation and instant counterexample feedback for everyday engineering models.

#### Alloy
Alloy [Jackson, 2002, 2012] pioneered lightweight formal methods: relational logic with transitive closure, bounded scope analysis via Kodkod/SAT, and (in Alloy 6) mutable relations with LTL. For exploring complex relational schemas, access-control graphs, and structural invariants with graphical counterexample visualization, Alloy's small-scope hypothesis is remarkably productive.

Alloy's fundamental trade-off is boundedness and non-executability: passing within scope $k$ is not an unbounded proof, arithmetic is limited to small bit-widths, and Alloy models do not execute as production pipelines or compile to Verus Rust. `bil` delivers unbounded SMT proofs (`PROVED`) for arithmetic and open-world ontologies alongside exhaustive state-machine checking and three executable backends.

#### SPARK Ada and Frama-C
SPARK Ada and Frama-C represent the gold standard of **certifiable industrial formal methods** in avionics (DO-178C), automotive (ISO 26262), rail (EN 50128), and nuclear control. SPARK's subset of Ada proves absence of runtime errors (overflow, array bounds, initialization) and functional contracts via Why3/SMT, while Frama-C combines deductive WP with the Eva abstract-interpretation engine over real C code, including floating-point and pointer-aliasing analysis.

`bil` does not compete with SPARK or Frama-C for regulatory tool qualification or verifying legacy C/Ada firmware. Instead, `bil` serves earlier in the engineering lifecycle—and in Rust/data-pipeline environments—where engineers need rapid domain-ontology validation, nondeterministic supervisory LTL model checking, and clean Verus Rust refinement without the ceremony of Ada/C certification suites.

#### F\*
F\* [Swamy et al., 2016] fuses dependent types, Dijkstra monads (effectful weakest-precondition inference), and Z3 automation, powering high-assurance cryptographic and parsing libraries (HACL\*, EverParse) extracted to C via KaRaMeL. Its type system is vastly more expressive than `bil`'s Hindley–Milner core, enabling security-critical proofs over stateful memory and cryptographic protocols.

That power carries steep complexity: diagnosing Z3 quantifier-instantiation failures ("proof brittleness") inside a dependently typed effect system requires deep expertise, and F\* lacks built-in explicit-state LTL model checking and ontology subsumption. `bil` deliberately chooses a simpler, more predictable type system, explicit finite-Herbrand decidability in `bil-smt`, and built-in model checking.

#### Why3
Why3 [Filliâtre & Paskevich, 2013] is perhaps `bil`'s closest spiritual cousin on the deductive side: a clean verification language (`WhyML`) with ghost code, multi-prover dispatch (Alt-Ergo, Z3, CVC5, Vampire, plus interactive ITP fallback), and extraction. Why3's multi-prover session manager and rich standard theory library are significantly more mature than `bil`'s VC dispatcher.

Where `bil` diverges is its **vertical integration beyond sequential VCs**: Why3 does not bundle a reactive `system` BFS/LTL model checker with weak fairness, discrete-time `clock`/`deadline` lowering, BFO/OntoLogic `.logic` import, a pure-Rust zero-dependency decision procedure (`bil-smt`) plus Z3 proof checker, or Verus Rust state-machine emission.

---

## 7. Synthesis: Why `bil` Occupies a Singular Place in Formal Methods

Stripped of hype, what makes `bil`'s architecture genuinely distinctive in the landscape of formal verification is not any single algorithm in isolation—weakest preconditions, Tarjan SCC, Ackermannization, Fourier–Motzkin elimination, and LCF proof checking are all classic, well-understood ideas. What sets `bil` apart is the **compounding effect of five design commitments rarely engineered together in one small, auditable artifact**:

1. **Co-Located Multi-Modal Verification Without Seam Drift.**  
   In `bil`, a domain ontology (`concept`, `axiom`), an abstract specification (`spec`, `proof`), a guarded control law (`fn`, `if … fi`, `do … od`), a concurrent timed state machine (`system`, `clock`, `deadline`, `temporal`), and an executable telemetry audit pipeline (`|>`) inhabit **one typed AST and one `HIR -> VIR -> LIR` compiler spine**. Checking that a wafer-anneal controller obeys Arrhenius kinetics, cuts the lamp within 3 ms, never melts amorphous silicon, and correctly dispositions live wafer measurements does not require synchronizing four brittle scripts across four incompatible tools.

2. **Epistemic Honesty Engineered Into the UX and Exit Codes.**  
   Formal tools erode trust whenever heuristics silently impersonate proofs. `bil` draws hard, machine-enforced lines everywhere:
   - `PROVED` vs. `REFUTED` vs. `BOUNDED` vs. `UNKNOWN`, with **non-zero exit codes (`1`)** on `BOUNDED` (unless `--allow-bounded`), `INCONCLUSIVE` BMC, and `unknown`/`skipped` `solve` verdicts.
   - Explicit separation of **Open-World (SMT)** vs. **Closed-World (Runtime)** ontology quantification.
   - Explicit `complete: false` and `truncated_frontier` tracking on `--max-states` BFS bounds, and fail-closed `BMC not applicable` on non-`Int`/`Bool` systems.
   - Fail-closed `OutOfFragment` rejection in `bil-smt` and fail-closed `Unknown` downgrading in `proof_check.rs`.

3. **Defense-in-Depth Over Solver Trust.**  
   Most automated verifiers treat an external C++ SMT solver as an unexamined oracle. `bil` surrounds solver trust with three independent layers:
   - **Independent Proof Certificate Checking (`src/proof_check.rs`)**: Z3's `unsat` answers are not blindly accepted; their `(get-proof)` refutation DAGs are checked in 1,557 lines of pure Rust—rejecting spurious `(asserted false)`, verifying resolution, congruence, and hypothesis discharge to a `false` root, and independently re-proving `(_ th-lemma arith ...)` lemmas via `i128` Fourier–Motzkin elimination (while explicitly documenting remaining structural-only rules such as `rewrite`, `quant-inst`, and arbitrary `asserted` leaf matching).
   - **Independent Fragment-Complete Decision Procedure (`src/bil_smt.rs`)**: For the measured linear + finite-`Entity` fragment covering all 14 domain models (`147/147` obligations), `bil` can prove every obligation with **zero external solvers installed**, checking every `sat` model against the raw assertions and gating itself differentially against `z3` in CI.
   - **Independent Deductive Re-Verification (`bil emit-verus`)**: Emitted Rust state machines are re-proved from scratch by Verus (`0.2026.10.26.d17fbd0`), verifying inductive safety and `i64` overflow freedom independently of `bil`'s own VC generator.

4. **Measured Pragmatism and Minimalism.**  
   `bil` resists both academic over-generalization and dependency sprawl. Rather than attempting a hopeless general-purpose SMT solver, the project measured its real emitted queries first (`docs/SOLVER-MEASUREMENT.md`), discovered a clean decidable fragment, and implemented an exact decision procedure for it. Rather than importing LLVM C++ FFI or heavy solver bindings, `bil` stays at **20.5 KLOC of pure Rust**, **2 direct dependencies** (`serde`, `serde_json`), **0 runtime crates in native AOT binaries**, and a single local CI script (`scripts/ci.sh`) running clippy, coverage, Verus, and `cargo audit` in seconds.

5. **A Bridge, Not a Walled Garden.**  
   Formal languages often die as isolated islands. `bil` explicitly connects **upstream** to formal ontologies (`bil import-ontologic` for `.logic` files) and **downstream** to production systems verification (`bil emit-verus` emitting `step_<i>` and `next` for Verus Rust) as well as standalone native ELF binaries (`bil build`).

In short, `bil` demonstrates that **rigorous, multi-paradigm formal verification does not have to choose between an untrusted monolithic black box and a fragmented shelf of incompatible tools**. By uniting Dijkstra's guarded commands, ontological first-order logic, fair LTL model checking, measured solver independence, LCF-style proof checking, and Verus refinement inside one disciplined Rust toolchain, `bil` establishes a practical blueprint for high-assurance systems design from first-principles domain model all the way to verified native code.

---

## 8. References

### Computer Science, Logic, and Formal Methods Literature

- **[Ackermann, 1954]** W. Ackermann, *Solvable Cases of the Decision Problem*, Studies in Logic and the Foundations of Mathematics, North-Holland, 1954.
- **[Back & von Wright, 1998]** R.-J. Back and J. von Wright, *Refinement Calculus: A Systematic Introduction*, Springer-Verlag, 1998.
- **[Biere et al., 1999]** A. Biere, A. Cimatti, E. M. Clarke, and Y. Zhu, "Symbolic Model Checking without BDDs," *Tools and Algorithms for the Construction and Analysis of Systems (TACAS)*, LNCS 1579, pp. 193–207, 1999.
- **[Cardelli, 1988]** L. Cardelli, "A Semantics of Multiple Inheritance," *Information and Computation*, 76(2–3):138–164, 1988.
- **[Clarke & Emerson, 1981]** E. M. Clarke and E. A. Emerson, "Design and Synthesis of Synchronization Skeletons Using Branching Time Temporal Logic," *Logic of Programs*, LNCS 131, pp. 52–71, 1981.
- **[Damas & Milner, 1982]** L. Damas and R. Milner, "Principal Type-Schemes for Functional Programs," *Proc. 9th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL)*, pp. 207–212, 1982.
- **[de Moura & Bjørner, 2008]** L. de Moura and N. Bjørner, "Z3: An Efficient SMT Solver," *TACAS 2008*, LNCS 4963, pp. 337–340, 2008.
- **[Dijkstra, 1975]** E. W. Dijkstra, "Guarded Commands, Nondeterminacy and Formal Derivation of Programs," *Communications of the ACM*, 18(8):453–457, 1975.
- **[Dijkstra, 1976]** E. W. Dijkstra, *A Discipline of Programming*, Prentice-Hall, 1976.
- **[Filliâtre & Paskevich, 2013]** J.-C. Filliâtre and A. Paskevich, "Why3 — Where Programs Meet Provers," *European Symposium on Programming (ESOP)*, LNCS 7792, pp. 125–128, 2013.
- **[Filliâtre, Gondelman & Paskevich, 2016]** J.-C. Filliâtre, L. Gondelman, and A. Paskevich, "The Spirit of Ghost Code," *Formal Methods in System Design*, 48(3):152–174, 2016.
- **[Floyd, 1967]** R. W. Floyd, "Assigning Meanings to Programs," *Proceedings of Symposia in Applied Mathematics*, Vol. 19, pp. 19–32, American Mathematical Society, 1967.
- **[Hoare, 1969]** C. A. R. Hoare, "An Axiomatic Basis for Computer Programming," *Communications of the ACM*, 12(10):576–580, 1969.
- **[Holzmann, 1997]** G. J. Holzmann, "The Model Checker SPIN," *IEEE Transactions on Software Engineering*, 23(5):279–295, 1997.
- **[ISO/IEC 21838-2]** ISO/IEC 21838-2:2021, *Information technology — Top-level ontologies (TLO) — Part 2: Basic Formal Ontology (BFO)*.
- **[ISO/IEC 24707]** ISO/IEC 24707:2018, *Information technology — Common Logic (CL) — A framework for a family of logic-based languages* (CLIF syntax).
- **[Jackson, 2002]** D. Jackson, "Alloy: A Lightweight Object Modelling Notation," *ACM Transactions on Software Engineering and Methodology (TOSEM)*, 11(2):256–290, 2002.
- **[Jackson, 2012]** D. Jackson, *Software Abstractions: Logic, Language, and Analysis* (Revised Edition), MIT Press, 2012.
- **[Konnov et al., 2019]** I. Konnov, J. Kukovec, and T.-H. Tran, "TLA+ Model Checking Made Symbolic," *Proc. ACM Program. Lang.* 3(OOPSLA), Art. 123, 2019.
- **[Lamport, 1994]** L. Lamport, "The Temporal Logic of Actions," *ACM Transactions on Programming Languages and Systems (TOPLAS)*, 16(3):872–923, 1994.
- **[Lamport, 2002]** L. Lamport, *Specifying Systems: The TLA+ Language and Tools for Hardware and Software Engineers*, Addison-Wesley, 2002.
- **[Lattuada et al., 2023]** A. Lattuada, T. Hance, C. Cho, M. Brun, I. Subasinghe, Y. Zhou, J. Howell, B. Parno, and C. Hawblitzel, "Verus: Verifying Rust Programs using Linear Ghost Types," *Proc. ACM Program. Lang.* 7(OOPSLA1), Art. 85, 2023.
- **[Leino, 2010]** K. R. M. Leino, "Dafny: An Automatic Program Verifier for Functional Correctness," *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR-16)*, LNCS 6355, pp. 348–370, 2010.
- **[Milner, 1972]** R. Milner, "Logic for Computable Functions: Description of a Machine Implementation," Stanford Artificial Intelligence Project Memo AIM-169, 1972.
- **[Morgan, 1990 / 1994]** C. Morgan, *Programming from Specifications* (2nd Edition), Prentice-Hall, 1994 (1st ed. 1990).
- **[Moura & Ullrich, 2021]** L. de Moura and S. Ullrich, "The Lean 4 Theorem Prover and Programming Language," *Automated Deduction — CADE 28*, LNCS 12699, pp. 625–635, 2021.
- **[Newcombe et al., 2015]** C. Newcombe, T. Rath, F. Zhang, B. Munteanu, M. Brooker, and M. Deardeuff, "How Amazon Web Services Uses Formal Methods," *Communications of the ACM*, 58(4):66–73, 2015.
- **[Nieuwenhuis, Oliveras & Tinelli, 2006]** R. Nieuwenhuis, A. Oliveras, and C. Tinelli, "Solving SAT and SAT Modulo Theories: From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)," *Journal of the ACM*, 53(6):937–977, 2006.
- **[Owicki & Gries, 1976]** S. Owicki and D. Gries, "An Axiomatic Proof Technique for Parallel Programs I," *Acta Informatica*, 6(4):319–340, 1976.
- **[Pnueli, 1977]** A. Pnueli, "The Temporal Logic of Programs," *Proc. 18th Annual Symposium on Foundations of Computer Science (FOCS)*, pp. 46–57, 1977.
- **[Pugh, 1991]** W. Pugh, "The Omega Test: A Fast and Practical Integer Programming Algorithm for Dependence Analysis," *Proc. ACM/IEEE Conference on Supercomputing*, pp. 4–13, 1991.
- **[Queille & Sifakis, 1982]** J.-P. Queille and J. Sifakis, "Specification and Verification of Concurrent Systems in CESAR," *International Symposium on Programming*, LNCS 137, pp. 337–351, 1982.
- **[Swamy et al., 2016]** N. Swamy, C. Hriţcu, C. Keller, A. Rastogi, A. Delignat-Lavaud, S. Forest, K. Bhargavan, C. Fournet, P.-Y. Strub, M. Kohlweiss, J.-K. Zinzindohoue, and S. Zanella-Béguelin, "Dependent Types and Multi-Monadic Effects in F\*," *Proc. 43rd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL)*, pp. 256–270, 2016.
- **[Tarjan, 1972]** R. Tarjan, "Depth-First Search and Linear Graph Algorithms," *SIAM Journal on Computing*, 1(2):146–160, 1972.

### Primary `bil` Repository Artifacts Cited

- [`docs/SEMANTICS.md`](../SEMANTICS.md) — Formal operational, axiomatic, SMT, LTL, timed-guard, and Verus refinement semantics.
- [`docs/ARCHITECTURE_AND_VERUS.md`](../ARCHITECTURE_AND_VERUS.md) — Three-level IR (`HIR -> VIR -> LIR`) and Verus integration architecture.
- [`docs/SOLVER-CONSIDERATIONS.md`](../SOLVER-CONSIDERATIONS.md) — Architectural evaluation of solver options A–G.
- [`docs/SOLVER-MEASUREMENT.md`](../SOLVER-MEASUREMENT.md) — Empirical SMT-LIB2 feature measurement across the 14 domain models (Roadmap 8.1.1).
- [`docs/whitepaper/CITATIONS.md`](./CITATIONS.md) — Qualified tier A–D domain standards, physics, and incident references for `examples/domains/`.
- [`CHANGELOG.md`](../../CHANGELOG.md) and [`.planning/ROADMAP.md`](../../.planning/ROADMAP.md) — Milestone history (`v0.1.0`–`v0.8.1`) and planned Milestone 9 (`v0.9.0`).
- Core verification modules: [`src/ontology.rs`](../../src/ontology.rs), [`src/types.rs`](../../src/types.rs), [`src/timed.rs`](../../src/timed.rs), [`src/wp.rs`](../../src/wp.rs), [`src/unfold.rs`](../../src/unfold.rs), [`src/smt.rs`](../../src/smt.rs), [`src/bil_smt.rs`](../../src/bil_smt.rs), [`src/proof_check.rs`](../../src/proof_check.rs), [`src/model_check.rs`](../../src/model_check.rs), [`src/verus.rs`](../../src/verus.rs), [`src/ir/`](../../src/ir/), [`tests/domain_examples.rs`](../../tests/domain_examples.rs), [`tests/verus_emit.rs`](../../tests/verus_emit.rs), [`tests/differential.rs`](../../tests/differential.rs).

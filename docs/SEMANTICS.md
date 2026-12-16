# `bil` Formal Semantics Reference

This document specifies the operational, axiomatic, and model-theoretic semantics of **Bounded Invariant Logic (`bil`)** across its four execution and verification backends:

1. **Tree-Walk Evaluator (`src/eval.rs`)**
2. **Register/Stack Bytecode Virtual Machine (`src/vm.rs`)**
3. **Standalone Native ELF AOT Compiler (`src/codegen.rs`)**
4. **Dijkstra Weakest-Precondition (`src/wp.rs`) & SMT-LIB2 Bridge (`src/smt.rs`)**

---

## 1. Integer Arithmetic & Overflow Semantics (`src/semantics.rs`)

### 1.1 Runtime Execution (`eval`, `vm`, Native AOT)
All three executable backends enforce identical **64-bit signed two's-complement (`i64`) checked arithmetic** paired with **SMT-LIB2 Euclidean division and modulus**:

- **Checked Addition, Subtraction, Multiplication, and Negation**:
  - `a + b`, `a - b`, `a * b`, and `-a` use `i64::checked_add`, `i64::checked_sub`, `i64::checked_mul`, and `i64::checked_neg`.
  - Any signed 64-bit overflow (including `i64::MIN / -1` and `-i64::MIN`) immediately raises a deterministic `RuntimeError` (`Integer overflow in ...`) rather than wrapping or panicking differently across debug/release profiles.
- **Euclidean Division (`div_euclid_i64`) and Modulus (`mod_euclid_i64`)**:
  - For any $a \in \mathbb{Z}$ and $b \in \mathbb{Z} \setminus \{0\}$, Euclidean division $(q, r) = (a \;\text{div}\; b, a \;\text{mod}\; b)$ satisfies:
    $$a = b \cdot q + r \quad \text{and} \quad 0 \le r < |b|$$
  - Example: `(-7) / 3 == -3` and `(-7) % 3 == 2` (matching SMT-LIB2 `(div (- 7) 3)` and `(mod (- 7) 3)`).

### 1.2 Unbounded SMT-LIB2 `Int` vs. Runtime `i64`
- In SMT-LIB2 (`src/smt.rs`), `Int` denotes mathematical integers $\mathbb{Z}$ without 64-bit upper/lower bounds.
- In bounded counterexample search (`src/wp.rs`), any expression that triggers an `i64` arithmetic overflow or division-by-zero is treated as a **refutation (`Status::Refuted`)** of the verification condition unless precluded by the function's `requires` precondition.

### 1.3 `--int64`: Overflow Is a Verification Failure (`src/overflow.rs`)
`bil verify <file> --int64` (also `bil all`) keeps the obligations of 1.2 and adds `i64 Overflow Safety` obligations for every `fn`. Each states that every operation the runtime performs stays in range: `+ - *` results lie in `[i64::MIN, i64::MAX]`, unary `-` and `abs` are not applied to `i64::MIN`, and `/` and `%` have a non-zero divisor and are not `i64::MIN` by `-1`. The check covers the body and everything the runtime evaluates around it: `requires`, `ensures` (including the refined `spec`), loop initialisers, `invariant`, `variant`, guards and updates. `&&`, `||`, `=>`, guards and `match` arms only require safety on the paths the runtime evaluates.

- **Failure, not exclusion.** A state that overflows is a counterexample to the obligation. It is never removed from the model. In particular `bil` does not use `bilz::Options { int64 }`, which bounds every term globally and so would discard overflowing states; `bil` puts the range conditions in the goal, and `z3`, `bilz` and the bounded checker all see the same formula.
- **Assumptions.** `Int` parameters, `Int` fields of concept-typed parameters, and loop variables are assumed to be `i64` values. The bounded checker skips a sample whose *premise* (`requires`, or the invariant at the loop head) cannot be evaluated, because those are checked where the runtime first evaluates them.
- **Unproved rather than guessed.** `sum`, `rat`/`num`/`den`, `Float` literals, pipelines, and arithmetic inside a quantifier body or a loop nested in an expression are reported `UNKNOWN`.
- **Conservative cases that can fail spuriously.** Values the conditions do not bound (nested concept fields, list elements, results of recursive calls) are treated as unbounded integers. `Rat` arithmetic on record fields is checked against the `i64` range.
- **Not covered.** `system` actions, `proof` lemmas, top-level `let`/`assert`, and `model-check`.
- `--allow-bounded` accepts an overflow obligation that was only sampled, exactly as for other obligations.

### 1.4 In-Repo Decision Procedure (`bil-smt`, `src/bil_smt.rs`)
`bil-smt` is a self-contained decision procedure used when `--prover bil-smt` is selected or when `--prover auto` finds no external `z3`, `cvc5`, or `vampire` binary:
- **Decidable Fragment**: Sorts `Bool`, `Int`, `String`, and uninterpreted `Entity`; linear integer arithmetic (`+`, `-`, `*` by a constant, Euclidean `div` and `mod` by a non-zero constant, `abs`, `< <= > >= = distinct`); boolean connectives, `ite`, and `let`; string and `Entity` equality/disequality; uninterpreted functions `(declare-fun f (Entity ...) Bool|Int)` with `Entity` parameters; and universal quantifiers `(forall ((x Entity) ...) body)` over `Entity` when no declared function returns `Entity` and no `exists` occurs.
- **Finite Herbrand Instantiation & Ackermann Reduction**: Because no function symbol constructs new `Entity` terms and no existential quantifier over `Entity` appears, a universally quantified `Entity` formula is equisatisfiable with its conjunction over the declared `Entity` constants (or a single fresh witness constant when none are declared). Uninterpreted functions over `Entity` are reduced to `QF_LIA` via Ackermann congruence constraints and decided by DPLL(T) + exact Fourier-Motzkin / Omega elimination (`i128`), with every `sat` assignment checked against the original assertions before being reported.
- **Linear Real Arithmetic (`QF_LRA`)**: sort `Real` with decimal literals, `+ - *` (one constant factor), constant division `(/ t c)`, `to_real` of constants, `< <= > >= = distinct`, `ite`, `let`. `Real` atoms are normalized to `sum a_i x_i (<= | <) b` over exact rationals (`i128` numerator/denominator, checked) and decided by Fourier-Motzkin elimination with *no* integer tightening: a combination of a lower and an upper bound is strict iff either side is strict, a ground row `0 < b` / `0 <= b` is checked by the sign of `b`, and negation flips strictness (`!(e <= b)` is `-e < -b`). So `2x = 1` is satisfiable over `Real` but not `Int`, `0 < x < 1` is satisfiable over `Real`, and `x < y /\ y < x` is unsatisfiable. Models assign every variable a rational strictly inside its bounds and print in `z3`'s shape (`1.0`, `(- 1.0)`, `(/ 1.0 2.0)`, `(- (/ 1.0 2.0))`); they are re-evaluated exactly against every assertion before `sat` is reported. Integer and real constants may appear in the same script because the two theories share no variables; arithmetic overflow or the step limit yields `unknown`.
- **Fail-Closed Outside the Fragment**: Any query using nonlinear multiplication (integer or real), division/modulo by a variable, `to_int`/`is_int`, an `Int` variable mixed into a `Real` expression (`to_real n`), a function with a `Real` result, `exists`, or `forall` over `Int` (such as unfolded recursive functions with a `variant`) is rejected with `Verdict::Unknown` (`outside bil-smt fragment: ...`), never a guess.

### 1.5 `z3` Proof Certificate Checking (`src/proof_check.rs`)
Whenever `z3` returns `unsat` (`Verdict::Inconsistent`) for a refutation query or incremental `(push 1)`/`(pop 1)` batch, `src/smt.rs` extracts `z3`'s `(get-proof)` certificate under `(set-option :produce-proofs true)` and checks the proof DAG in `src/proof_check.rs`:
- **Structural & Propositional Rules**: `asserted` (rejecting `(asserted false)` unless `(assert false)` is in the input script), `hypothesis`, `lemma` (hypothesis discharge), `mp`/`mp~`, `unit-resolution`, `and-elim`, `not-or-elim`, `true-axiom`, `iff-true`, `iff-false`, `def-axiom` (propositional and `ite` branch tautologies), and quantifier rules (`quant-inst`, `quant-intro`, `elim-unused`).
- **Equality & Congruence Rules**: `refl`, `symm`, `commutativity`, `trans`/`trans*`, and recursive `monotonicity`.
- **Arithmetic Theory Lemmas (`(_ th-lemma arith ...)`)**: Verified by negating the lemma conclusion against its sub-proof premises, propagating tight single-variable constant bounds (`x >= c /\ x <= c => x = c`), injecting Euclidean `div`/`mod` range axioms, splitting negated equalities, and proving unsatisfiability via GCD-tightened Fourier-Motzkin elimination (`i128`).
- **Root Acceptance Gate**: The root step must conclude `false` with zero undischarged hypotheses; otherwise `Verdict::Inconsistent` is downgraded to `Verdict::Unknown`.

---

## 2. Open-World vs. Closed-World Concept Quantification

`bil` supports First-Order Logic (FOL) quantification over OntoLogic concepts (`forall x in Concept : P(x)` and `exists x in Concept : P(x)`):

| Backend | Semantic Interpretation | Domain of Quantification |
| :--- | :--- | :--- |
| **`bil solve` / `bil verify` (SMT-LIB2)** | **Open-World Assumption (OWA)** | Guarded quantifier relativization over an uninterpreted sort `Entity`: `(forall ((x Entity)) (=> (is_Concept x) P(x)))`. Holds across all possible models of the ontology. |
| **`bil verify` (Bounded Counterexample Finder)** | **Finite Herbrand / Skewed Witness Sampling** | Probes boundary integer constants ($c-1, c, c+1$), homogeneous and skewed multi-field `ConceptInstance` combinations, ADT variants, and subconcepts. |
| **`bil run` / `bil vm` / `bil build` (Runtime)** | **Closed-World Assumption (CWA)** | Quantifies strictly over the finite set of `ConceptInstance` values materialized in the current runtime environment (respecting transitive `<:` subconcept inheritance). |

---

## 3. Guarded Command Language (GCL) & Nondeterminism

### 3.1 Alternative Construct (`if ... fi`)
Given guarded branches $G_1 \rightarrow S_1 \;\talloblong\; \dots \;\talloblong\; G_n \rightarrow S_n$:
- **Guard Totality ($BB$)**: $BB \equiv \bigvee_{i=1}^n G_i$.
- **Operational Semantics**: All guards $G_i$ are evaluated in the pre-state. The set of enabled branches $E = \{i \mid \llbracket G_i \rrbracket = \text{true}\}$ is collected:
  - If $E = \emptyset$, execution **aborts** immediately (`if..fi aborted: no guard satisfied (¬BB)`).
  - If $|E| = 1$, the unique enabled branch executes deterministically.
  - If $|E| > 1$, a branch is selected using the deterministic SplitMix64 PRNG seeded by `--seed <N>`.
- **Weakest Precondition (`wp`)**:
  $$\text{wp}(\texttt{if } \talloblong G_i \rightarrow S_i \texttt{ fi}, Q) \equiv \left(\bigvee_{i=1}^n G_i\right) \wedge \bigwedge_{i=1}^n \left(G_i \Rightarrow \text{wp}(S_i, Q)\right)$$

### 3.2 Repetitive Construct (`do ... od`)
Given loop state initializers $\vec{v} := \vec{e}_0$, invariant $I$, variant $V$, and guarded branches $G_i \rightarrow S_i$:
- **Operational Semantics**: While $BB$ holds, an enabled branch is chosen via the seeded PRNG, the variant $V$ is checked for non-negativity ($V \ge 0$) and strict decrease ($V_{\text{next}} < V_{\text{prev}}$), and state variables $\vec{v}$ are updated simultaneously.
- **Five-Point Total Correctness Proof Obligations**:
  1. **Initialization**: $\text{Pre} \Rightarrow I[\vec{v} \mapsto \vec{e}_0]$
  2. **Preservation**: $\forall i.\; (I \wedge G_i) \Rightarrow \text{wp}(S_i, I)$
  3. **Variant Non-Negativity**: $\forall i.\; (I \wedge G_i) \Rightarrow V \ge 0$
  4. **Variant Strict Decrease**: $\forall i.\; (I \wedge G_i) \Rightarrow \text{wp}(S_i, V < V_0)$
  5. **Exit Postcondition**: $(I \wedge \neg BB) \Rightarrow \text{Post}[\texttt{result} \mapsto e_{\text{then}}]$


### 3.3 Recursive Functions (`fn … variant V`)
A function $f$ with precondition $P$, postcondition $Q$ and variant $V$ is verified modularly. In a Verification Condition, a call $f(\vec{a})$ outside any activation of $f$ is unfolded into $f$'s body. A call $f(\vec{b})$ inside an unfolded activation $f(\vec{a})$ is replaced by a fresh value $r$, with:
- **Checked at the call**: $P[\vec{x} \mapsto \vec{b}] \wedge 0 \le V[\vec{x} \mapsto \vec{a}] \wedge V[\vec{x} \mapsto \vec{b}] < V[\vec{x} \mapsto \vec{a}]$
- **Assumed for $r$**: that check $\Rightarrow Q[\vec{x} \mapsto \vec{b}, \texttt{result} \mapsto r]$

The variant bounds every chain of recursive calls, so the assumption is the induction hypothesis that $f$'s own contract obligation discharges. Without a `variant`, a recursive call is not encoded and its obligation is only bounded-checked. An `if … fi` in a function body gets a fresh value $r$ with $\bigvee_i G_i$ checked and $\bigvee_i G_i \Rightarrow \bigvee_i (G_i \wedge r = E_i)$ assumed, so the obligation must hold for every enabled branch. Every assumption is guarded by the check that makes it satisfiable, so a failed check cannot be hidden by a false hypothesis.

---

## 4. Explicit-State & LTL Model Checking (`src/model_check.rs`)

### 4.1 Canonical State Hashing & Completeness
- States $\sigma : \text{Var} \rightarrow \text{Value}$ are hashed using an injective length-prefixed canonical encoding (`encode_value_canonical`), preventing collisions across strings containing delimiters (`;`, `=`), nested lists, and `ConceptInstance` records.
- If the state space exceeds `--max-states N`, exploration halts and sets `report.complete = false` (`truncated_at = Some(N)`). Frontier states whose outgoing transitions were not expanded are recorded in `truncated_frontier` and are **never** misclassified as terminal deadlocks or liveness violations.

### 4.2 Temporal Logic & Weak Fairness (Justice)
- **`always P` ($\Box P$)**: Verified across all reachable states.
- **`eventually Q` ($\Diamond Q$) and `P ~> Q` ($\Box(P \Rightarrow \Diamond Q)$)**:
  - Verified via **Tarjan Strongly Connected Component (SCC)** decomposition of the $\neg Q$ reachable subgraph combined with **Weak Fairness (Justice)**.
  - A $\neg Q$ cycle $C$ is a genuine liveness violation (lasso counterexample) if and only if no transition $t$ that exits $C$ is continuously enabled across every state $s \in C$.

### 4.3 Timed Guards (`clock` / `deadline`, `src/timed.rs`)
Time is discrete: one transition firing is one scan of the controller. `clock scan period P` declares the scan period, and `deadline D: L => R within W [in G]` requires that once the latch `L` is seen (while the phase guard `G` holds, default always), the response `R` holds within `W`. With $n = \lceil W / P \rceil$ scans, the response must hold in the state after the $n$-th scan counted from the first scan that starts with $L$ true. So $W = P$ is achievable (the very next scan may respond), $W < P$ is rejected, and a $W$ that is not a multiple of $P$ rounds up.

The pass runs right after parsing and lowers each deadline $D$ into ordinary state, so every checker sees a plain system. Reading the pre-state of each scan:
- `__run_D` $\leftarrow (\texttt{run} \vee (G \wedge L)) \wedge \neg R$ — the timer is pending. $G$ is read only to *start* it, so a phase change does not stop a running timer and the bound of the phase that saw the latch keeps applying.
- `__t_D` $\leftarrow$ `__t_D + 1` if pending, else $0$ — consecutive pending scans.
- Invariant `Deadline_D`: `__t_D >= n => R`. Invariant `Latch_D`: `__run_D => (L || R)`, so a latch cleared before the response is a violation.
- Invariant `Stall_D`: pending $\Rightarrow$ some transition guard is enabled. The counter only advances when a transition fires, so a terminal or deadlocked state with the latch set and no response would otherwise freeze it below $n$ and pass.

The `__` prefix is reserved in a system that declares a deadline (no state or update may use it), and a user invariant may not be named `Deadline_D`, `Latch_D` or `Stall_D`.

The latch is a `Bool` state variable declared by the user; setting it while already set changes nothing, which models a latched, synchronous signal that is never lost. Both the explicit-state search and `model-check --bmc` check the lowered invariants. For `--bmc`, the two-branch `if g -> a [] !g -> b fi` that the counter uses is encoded as `ite`; any other `if … fi` is still not encoded. `--bmc` reports `BMC not applicable to system …` and exits 1 for a system it cannot encode, rather than staying silent.

## 5. Verus Refinement of `system` (`bil emit-verus`, `src/verus.rs`)
For a `system` $S$ with invariant $I$ and transitions $t_i$ (guard $g_i$, update $u_i$), the emitted `step_<i>` states $\{I \wedge g_i\}\ u_i\ \{I \wedge post_i\}$ and Verus proves it, so $I$ is inductive over the steps. Together with $I$ holding at initialization, $I$ is a safety invariant of every behaviour of `next`, the disjunction of the transition relations.

Not covered: liveness (LTL `~>`, `eventually`), which needs fairness and is checked only by `model-check`; `axiom`s that are assumed, not proved, so a wrong axiom is a runtime bug outside the transition system; and a proof that hand-written Rust refines `next` (the user's follow-on). Integers are mathematical in the spec and `i64` in the emitted code, so overflow is checked by Verus on the exec side.

---

## 6. Exact Rationals (`Rat`, `src/rat.rs`)

`Rat` is an exact fraction for programs that must not use floating point (for example tax or pricing rules).

- **Representation**: `num/den` as `i128`, always normalized: `den > 0`, `gcd(|num|, den) = 1`, zero is `0/1`. Equality, hashing and `model-check` state keys (`Q:num/den;`) are therefore structural.
- **Construction**: `rat(n: Int, d: Int) -> Rat` normalizes (`rat(2, 4) == rat(1, 2)`, `rat(1, -2) == rat(-1, 2)`); `d == 0` is a runtime error. Only the two-argument form exists. `num(r)` and `den(r)` return the (normalized) numerator and denominator as `Int` and raise a runtime error when the value does not fit `i64`.
- **Operators**: `+ - * /`, unary `-`, `== != < <= > >=`, and `min`, `max`, `abs` act on `Rat x Rat`. `/` is exact division (division by `rat(0, 1)` is a runtime error). Mixing `Int` and `Rat` is a type error; lift explicitly with `rat(n, 1)`. `%`, ranges, `sum` and `|> sum()` are `Int`-only (`sum` over `List<Rat>` is a type error).
- **Checked arithmetic**: every operation is checked in `i128`. Overflow of the numerator/denominator (including `-i128::MIN`) raises a deterministic `RuntimeError` such as `Rational multiplication overflow: a * b`, and division by zero raises `Rational division by zero`. `eval`, `vm` and Native AOT share one implementation (`src/rat.rs` is pasted verbatim into generated programs) and produce identical results and messages. Comparison is exact and cannot overflow.
- **Display**: always `n/d`, including integers (`5/1`, `0/1`), so a `Rat` is never mistaken for an `Int`.
- **SMT**: `Rat` is the SMT sort `Real`; `rat(n, d)` is `(/ (to_real n) (to_real d))` and `/` on `Rat` is Real `/` (never `div`); the other operators map to their Real counterparts and `min`/`max`/`abs` to `ite`/`abs`. As with `Int`, SMT reasoning is over the unbounded mathematical domain (here $\mathbb{R}$, in practice $\mathbb{Q}$) while the runtime is `i128`-bounded: overflow is a runtime error that an SMT proof does not rule out, and `rat(n, 0)` / division by zero are unconstrained total values in SMT but runtime errors. `num` and `den` have no linear encoding, so a VC mentioning them is not encoded (the obligation falls back to bounded sampling, never a wrong SMT query). `bil-smt` has no `Real` support, so `Rat` VCs need `z3` (or `cvc5`); if the `z3` proof certificate checker cannot validate a Real or nonlinear proof the verdict is downgraded to `unknown`.
- **Bounded sampling (`src/wp.rs`)**: `Rat` parameters are sampled at `-1`, `0`, `1/2` and `1`.
- **Verus**: Verus/vstd has no rational type, and mapping `Rat` to `f64` would be unsound, so `bil emit-verus` rejects any program that mentions `Rat`, `rat`, `num` or `den`.

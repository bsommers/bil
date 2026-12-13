---
status: IN PROGRESS — Stage A (Phases 1–2) pushed on `fix/remediation-stage-a`; reconcile with `origin/main` (`af2f157`) then run Stage B (Phases 3–5)
next: `git fetch origin && git checkout fix/remediation-stage-a`
depends: [bil-formal-research]
---

# Checkpoint — BIL Remediation Stage A (Phases 1–2) — 2026-12-12

**Status:** IN PROGRESS — Stage A committed & pushed on branch `fix/remediation-stage-a` (branched from `62ba302`); ready for reconciliation with `origin/main` (`af2f157`) and Stage B (Phases 3–5 in `../bil-formal-research/REMEDIATION-PLAN.md`).

> **Branch & Reconciliation Note:** `origin/main` advanced from `62ba302` to `af2f157` (`v0.9.0`, `Rat` exact rational type, `93fde0f` LRA in `src/proof_check.rs`, `d938ff4` `QF_LRA` in `src/bil_smt.rs`, and `af2f157` `--prover bilz|auto`). Stage A was authored and verified against `62ba302`, so it is pushed on `fix/remediation-stage-a` to keep `origin/main` untouched. When merging/rebasing `fix/remediation-stage-a` onto `af2f157`, preserve `origin/main`'s `Rat` / LRA / `bilz` features alongside Phase 1–2 soundness hardening (in particular, reconcile Phase 1's `Real`/`/` rejection in `proof_check.rs` with `93fde0f`'s LRA verifier!).

## Done (with evidence)

- **`65b37a7` (`fix(proof-check): harden Z3 proof checker to fail closed (Remediation Phase 1)`):**
  - Scoped `ProofEnv.active_assertions` tracking `push`/`pop`, `define-const`/`define-fun`, `let`, `!`, negative numerals, bound-var alpha-normalization, Z3 root `(and P true)` wrapper, and nested vacuous `(and ... true ...)` for `distinct` inside `"asserted"`.
  - Parallel `let` binding save/restore in `eval_proof_node`.
  - Removed blanket `def-axiom` `(or ...)` pass-through; added `is_tseitin_or_clause_tautology` and Pass 1 shared-subterm abstraction in `is_propositional_or_ite_tautology`.
  - Fail-closed verifiers for `(_ th-lemma <non-arith>)`, `proof-bind` (`eval_proof_bind_lambda`), `quant-inst` / `(_ quant-inst ...)`, `rewrite` (`canonical_simplify_ctx` with contextual constant-equality substitution across siblings, `O(n)` propositional structural rules, checked-`i128` polynomial normalizer + integral-domain zero-product check, `verify_arith_lit_conj_equiv`), `iff~`, `quant-intro`, `nnf-pos`/`nnf-neg` (double-negation unwrapping), `elim-unused*`, `pull-quant`/`push-quant`, `der`, `intro-def`/`apply-def`, `sk` (`env.skolems` freshness/injectivity), and `cnf-star` (rejected).
  - Hardened `th-lemma arith` against `Real`/`to_real`/`to_int`/`is_int`/`/`/decimals; checked `i128` arithmetic throughout with `MAX_FM_BRANCHES = 256` / `MAX_FM_INEQS = 4096`, equality deduplication, and min-fill pivot selection; added negative and positive regression tests (`proof_check::tests`, 3/3 passed).
- **`c1cff82` (`fix(bil): remediate timed, wp, model-check, VM/AOT parity, and bil-smt soundness (Remediation Phase 2)`):**
  - **2.1 (`src/timed.rs`, `tests/timed_guards.rs`):** Allow a `system` with `clock` and zero `deadline`s in `lower_system` (`22/22` `timed_guards` passed).
  - **2.2 (`src/wp.rs`, `tests/soundness.rs`):** Explicit `Err(e) => Sample::from_error(env, &e)` on `requires` evaluation in `check_refinement_execution`.
  - **2.3 (`src/model_check.rs`, `src/cli.rs`):** Added `temporal_skipped_reason: Option<String>` on early aborts before LTL, set `verified: complete` for truncated liveness checks, updated CLI badges (`PROVED` / `FAILED` / `INCONCLUSIVE (truncated)` + `[LTL SKIPPED]`), and reconstructed genuine BFS prefix + closed directed SCC edge walk in `check_eventually_from` (`4/4` `model_check` unit tests passed).
  - **2.4 (`src/vm.rs`, `src/codegen.rs`, `docs/SEMANTICS.md`, `tests/soundness.rs`):** Added `BytecodeOp::ShortCircuit` (`&&`, `||`, `=>`), matching short-circuiting and checked `sum` pipe overflow + simultaneous `GuardedSelect` `AssignState` + explicit GCL `panic!` in AOT `codegen.rs`, documented in `docs/SEMANTICS.md`, and verified with 3-way Eval/VM/AOT parity tests.
  - **2.5 (`src/bil_smt.rs`):** Checked `Formula::try_not` / `try_implies` / `try_iff` / `try_negate_nnf` failing closed on `i128` overflow (including `dpll_solve` state rollback) and negative constant Euclidean `div`/`mod` support (`6/6` `bil_smt` unit tests passed).
- **`9d6d15c` (`style: apply cargo fmt across remaining crate files`):** Repo-wide formatting alignment on untouched files.

### Baseline Gate Results on `9d6d15c` (`z3` active)

- `cargo fmt --check`: exit `0`
- `cargo clippy --all-targets -- -D warnings`: exit `0` (0 warnings)
- `cargo test --lib`: `24 passed; 0 failed`
- `cargo test --test bil_tests`: `17 passed; 0 failed`
- `cargo test --test cli`: `23 passed; 0 failed`
- `cargo test --test differential`: `8 passed; 0 failed`
- `cargo test --test domain_examples`: `4 passed; 0 failed`
- `RUST_MIN_STACK=8388608 cargo test --test security`: `7 passed; 0 failed`
- `cargo test --test soundness`: `17 passed; 0 failed`
- `cargo test --test timed_guards`: `22 passed; 0 failed`
- `cargo test --test verus_emit`: `10 passed; 0 failed`

## Environment / Gotchas

- `tests/security.rs::test_sec_4_bounded_recursion_depth_and_vm_fuel` requires `RUST_MIN_STACK=8388608` on macOS debug builds due to the default 2 MiB thread stack when hitting parser/AST nesting boundaries before returning cleanly at limit. Do NOT lower `MAX_PARSE_DEPTH`.
- In BIL syntax, nullary pipe stages require parentheses (`[x, y] |> sum()`), otherwise bare `sum` parses as an identifier `Var("sum")`.

## Next Steps (Reconcile + Stage B — Phases 3–5)

1. Pull latest `origin/main` (`af2f157`) and fetch `fix/remediation-stage-a` in `bil` (and pull `main` in `bil-formal-research`; inspect `bilz` branch `gsd/phase-01.1-scaffold-corpus-z3-oracle-harness` at `1a8e468`).
2. Reconcile `fix/remediation-stage-a` onto `origin/main` (`af2f157`), preserving `v0.9.0`'s `Rat`, LRA (`proof_check.rs` `93fde0f`), `QF_LRA` (`bil_smt.rs` `d938ff4`), and `--prover bilz|auto` (`af2f157`) together with Phase 1–2 hardening, then re-run `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, and `RUST_MIN_STACK=8388608 cargo test --all-targets`.
3. Execute **Phase 3 (P1)** from `bil-formal-research/REMEDIATION-PLAN.md` across `bil` and `bilz` (`bil/src/smt.rs` COI preamble stripping `SOL-202` + `field_*` scalarization/Ackermannization decision #1 `a+b`, native DAG subsumption in `prove_subsumption` `SOL-203`, `bilz` `abs` + `Entity`/UF `SOL-102`/`103` + AST-aware `classify_corpus.py`).
4. Execute **Phase 4 (P2)** in `bil` (`--int64` overflow-as-failure `Def(e)` mode `SOL-204` across `wp.rs`, `unfold.rs`, `smt.rs`, `cli.rs`, `tests/soundness.rs`).
5. Execute **Phase 5**: end-to-end verification (`bil` tests, `bilz/scripts/ci.sh`, `bil-formal-research/scripts/measure_corpus_tu.py`).

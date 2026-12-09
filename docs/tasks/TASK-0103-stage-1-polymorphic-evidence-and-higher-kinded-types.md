# TASK-0103: Stage-1 polymorphic interface evidence, higher-kinded type constructors, and `@std` re-exports

- ID: `TASK-0103`
- Status: completed
- Related: [AD-0004](../decisions/AD-0004-small-step-semantic-method.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0102](TASK-0102-stage-1-machine-scalars-indices-and-methods.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md),
  [Static semantics](../../spec/static-semantics.md),
  [Elaboration](../../spec/elaboration.md),
  [Dynamic semantics](../../spec/dynamic-semantics.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`).
- Completed `TASK-0102` (`449f491f`) and pattern/formatting fixes (`c478b0f6`),
  delivering `50/50` strict pure tests and `12/23` `ash-diff compare run`.

## Work

1. **Checkpoint A — Multi-argument constructor pattern projection and `pub import` re-exports**:
   - Update `project_pattern_3` in `stage1/src/surface/project_type.ash` to
     project a `TuplePattern` child inside `ConstructorPattern` (e.g.
     `ByteSlice(_, _, len)` in `libraries/std/bytes/slice.ash`).
   - Support `pub import` re-exports in `stage1/src/resolve/resolve.ash` and
     `stage1/src/types/module_check.ash` so modules re-exporting imported types,
     constructors, interfaces, methods, globals, or `impl`s (e.g.
     `pub import choice (IChoice)` in `libraries/std/effects/search.ash` and
     `pub import @std.core.eq (Eq)` in `libraries/std/bytes/slice.ash`) publish
     them in `ModuleSummary` and `CheckedModuleExport`.

2. **Checkpoint B — Higher-kinded type constructors (`F : Type -> Type`, `F<A>`, partial nominal application)**:
   - Represent type-constructor applications (`TyApp(Ty, List<Ty>)`) in
     `stage1/src/types/ty.ash` and preserve `RTypeApp` in
     `stage1/src/resolve/resolve_type.ash` when a type variable is applied to
     type arguments (`F<A>`).
   - Implement beta-normalization of `TyApp(TyNominal(nid, prefix), args)` ->
     `TyNominal(nid, append(prefix, args))` in `stage1/src/types/unify.ash`
     (`subst_tv_ty`, `apply_subst_ty`, `ty_equal`, `unify`), including unifying
     `TyApp(meta_or_var, args)` against `TyNominal(nid, full_args)` by splitting
     the trailing `len(args)` arguments (so `F<A> ~ Result<E, A>` solves
     `F = Result<E>`).
   - Unblock `libraries/std/control/{functor,applicative,foldable}.ash`.

3. **Checkpoint C — Spec-compliant interface-evidence lowering (`spec/elaboration.md#interface-evidence-lowering`)**:
   - Flatten checked `where` requirements (including transitive `implies`
     prerequisites, deduplicated, methods in interface declaration order) into
     ordered evidence method parameters for constrained globals and constrained
     `impl` methods.
   - Lower constrained global and `impl`-method Core bodies by wrapping them in
     ordinary unary `CValLambda` binders for each flattened evidence method
     (`type(s_1) -> ... -> type(s_k) -> source_value_type`), keeping the
     evaluator (`stage1/src/eval/`) free of runtime dictionaries or interface
     registries per [Dynamic semantics](../../spec/dynamic-semantics.md#generated-interface-evidence).
   - Lower method occurrences and constrained-global calls by resolving each
     obligation against active abstract given evidence (`CValVar(ev_bid)`) or
     concrete `impl` methods (recursively lowering prerequisite evidence for
     generic `impl`s), applying evidence expressions in declaration order.
   - Update `stage1/src/core/validate.ash` to validate lowered evidence lambdas
     and polymorphic method-evidence applications.
   - Unblock `recursion-schemes/entry`, `std-search/entry`, and `std-tier1..4`.

4. **Checkpoint D — Laws, compile-time proofs, property tests, and verification**:
   - Add `law` + compile-time `pub prove` obligations (under `--deny-assumed`)
     for finite evidence-lowering / higher-kinded helper invariants.
   - Add pure regression and property tests in `stage1/tests/` covering
     multi-arg constructor patterns, `pub import` re-exports, higher-kinded
     `Functor<Option>` / `Functor<Result<E>>`, polymorphic constrained recursion,
     and generic `impl` prerequisite chaining.
   - Run all verification gates (`ash doctor`, `ash_indent.py --check`,
     `ash check --manifest stage1/Ash.toml --deny-assumed`,
     `ash test --manifest stage1/Ash.toml --deny-assumed`,
     `python3 stage1/scripts/test.py`, `./stage1/scripts/build.sh`,
     `ash-diff compare lex`, `parse`, `parse --tree`, and `run`).

## Verification

- `ash doctor` reports `status: ready`.
- `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash` reports `0` files needing changes.
- `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
- `ash test --manifest stage1/Ash.toml --deny-assumed` and `python3 stage1/scripts/test.py` pass all entries.
- `./stage1/scripts/build.sh` builds `stage1/build/ash1` under `--deny-assumed`.
- `ash-diff compare lex`, `parse`, and `parse --tree` remain `767/767` with `0` divergences.
- `ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1` improves from `12/23` toward `18/23` (`recursion-schemes/entry`, `std-search/entry`, `std-tier1..4`).

## Progress

- 2026-12-09: Task scoped and created.
- 2026-12-09: Stage-0 `0.1.3` bug fix (per [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)): raised `INTERFACE_CONSTRAINT_WORK_LIMIT` in `src/interface.rs` (`1_376_256` -> `22_020_096`) after `stage1/src/main.ash` hit Stage-0's graph-wide `internal.resource.constraint-work` cap; installed via `cargo xtask install-stage0`.
- 2026-12-09: Completed Checkpoint A (`TuplePattern` inside `ConstructorPattern`, `pub import` targeted name re-exports via `RDeclReexport`, multi-clause `impl` method equation grouping via `merge_impl_method_eq`, and `col0_all_wild` short-circuit in `matrix_covers_head` for recursive ADTs).
- 2026-12-09: Completed Checkpoint B (`TyApp(Ty, List<Ty>)`, beta-normalization `make_ty_app`, suffix-splitting higher-kinded unification `F<A> ~ Result<E, A>`, and `Core`/`Format` support).
- 2026-12-09: Completed Checkpoint C (`implies` projection/resolution/transitive expansion on uninstantiated rigid type variables, unary `$ev` `CValLambda` lowering for constrained globals and `impl` methods, call-site `EvGiven` / recursive `EvImpl` lowering, and independent Core validation of `$ev` lambdas).
- 2026-12-09: Completed Checkpoint D (`EvidenceStatus` / `join_evidence_status` laws with 4 compile-time `pub prove` proofs under `--deny-assumed` in `stage1/src/types/solve.ash`, plus 4 new test suites: `types_hkt_and_reexport.ash`, `types_pub_reexport.ash`, `eval_poly_evidence.ash`, `props_evidence_and_hkt.ash`).

## Verification results

- `ash doctor`: `ash 0.1.3`, `status: ready`.
- `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash`: `0 Ash files need indentation`.
- `ash check --manifest stage1/Ash.toml --deny-assumed`: exit `0`.
- `ash test --manifest stage1/Ash.toml --deny-assumed`: `54 passed, 0 failed`.
- `python3 stage1/scripts/test.py`: `54/54 PASS`.
- `./stage1/scripts/build.sh`: built `stage1/build/ash1` under `--deny-assumed`.
- `ash-diff compare lex`, `parse`, `parse --tree` (`oracle_version=0.1.3`): `767/767` matched, `0` divergences.
- `ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`: `15/23` matched, `8` diverged (up from `12/23`; `recursion-schemes/entry`, `std-tier1/entry`, and `std-tier2/entry` now match).

## Discoveries and remaining `ash-diff compare run` divergences

- **Constraint expansion order**: Transitive `implies` expansion and deduplication must run on uninstantiated rigid type variables before `instantiate_scheme`; deduplicating after instantiation collapses distinct parameters (e.g., `Eq<Result<Int, Int>>` needs two `Eq<Int>` evidence slots, not one).
- **Remaining 8 of 23 divergences** (all unimplemented features outside `TASK-0103`):
  - `interface-effects/{memory-syntax,nested-handler-syntax,exception-syntax}` (3): effect syntax and handlers (`TASK-0104`).
  - `std-search/entry` (1): `using ... answering` / `perform` effect handler (`TASK-0104`).
  - `std-tier4/entry` (1): `@std.sys.{fs,io,env,process}` effect handlers (`TASK-0104`).
  - `surface-macros/{entry-invalid-condition,entry-parse-failure}` (2): `@builtin.syntax` macro expansion (`TASK-0105`).
  - `std-tier3/entry` (1): `@builtin.machine` `U32` operations in `libraries/std/crypto/sha256.ash` (other Tier-3 modules pass).

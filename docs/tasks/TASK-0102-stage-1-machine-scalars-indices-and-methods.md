# TASK-0102: Stage-1 machine scalars, indexed/trace types, and interface method dispatch

- ID: `TASK-0102`
- Status: completed
- Related: [AD-0004](../decisions/AD-0004-small-step-semantic-method.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0101](TASK-0101-stage-1-evaluator-and-run-cli.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md),
  [Static semantics](../../spec/static-semantics.md),
  [Dynamic semantics](../../spec/dynamic-semantics.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`).
- Completed `TASK-0101` (`54944db1`), delivering `stage1/src/eval/`,
  `stage1/src/module/loader.ash`, and `ash1 run` / `ash-diff compare run`.

## Work

1. **Checkpoint A — `@builtin.machine` I32 machine scalars, `I32Failure`, and checked arithmetic**:
   - Extend `builtin_machine_summary` in `stage1/src/resolve/ids.ash` with
     `I32Conversion` (`I32Converted`, `I32OutOfRange`), `I32Arithmetic`
     (`I32Value`, `I32ZeroDivisor`, `I32Unrepresentable`), sealed parameterless
     effect `I32Failure`, and canonical operations (`i32_from_int`, `i32_to_int`,
     `i32_add`, `i32_sub`, `i32_mul`, `i32_eq`, `i32_checked_add`,
     `i32_checked_sub`, `i32_checked_mul`, `i32_handle`) matching
     [Static semantics](../../spec/static-semantics.md#direct-checked-i32-calls).
   - Register matching typed signatures (with `! {I32Failure}` on
     `i32_checked_*` and `i32_handle`'s thunk, plus pure-call subeffecting in
     `elaborate.ash`) and constructor metadata in `stage1/src/types/env.ash`,
     `stage1/src/core/validate.ash`, and `stage1/src/module/loader.ash`.
   - Add first-order `VMachineI32(Int)` value, `BuiltinOp` variants, and
     explicit `FrameMachineHandle(ByteSpan)` unwinding frame in
     `stage1/src/eval/{value,frame,builtins,machine,format}.ash` so
     `i32_handle` catches checked overflow (`I32Unrepresentable`) and wraps
     normal results (`I32Value`) without host exceptions or closures.
   - Add finite algebraic `law` + compile-time `pub prove` obligations (under
     `--deny-assumed`) for machine range/overflow status algebra connected to
     `builtins.ash`.

2. **Checkpoint B — Indexed/trace type projection and polymorphic Core validation**:
   - Fix `stage1/src/surface/project_type.ash` so trace list/concat index
     expressions (`[Read] ++ T`, `S ++ T`, `[Read, Close]`) project cleanly as
     `TypeTrace` / trace terms without emitting false `resolve.unknown-type`
     on `[Read]`.
   - Fix `stage1/src/core/validate.ash` so `CValVar` references to rank-1
     polymorphic globals (`Scheme(tvs, _, body_ty)` with non-empty `tvs`) are
     checked for valid scheme instantiation while rejecting `TyError` and
     unzonked `TyMeta`.
   - Unlocks `polymorphism/indexed-plan-missing-main` and
     `polymorphism/trace-forwarding` on `ash-diff compare run`.

3. **Checkpoint C — Concrete interface method dispatch (`CExprMethodCall`)**:
   - Retain lowered `(MethodId, BinderId)` mappings in `ImplInfo`
     (`stage1/src/types/env.ash`) so they cross module boundaries via
     `CheckedModuleExport`.
   - Extend `stage1/src/types/solve.ash` (`solve_constraints_with_evidence`)
     to return resolved evidence selections `EvidenceEntry(ByteSpan, InterfaceId, ImplId)`
     alongside constraint checking.
   - Update `stage1/src/types/module_check.ash` to lower resolved
     `CExprMethodCall` nodes to `CValVar(hidden_bid, ...)` during zonking
     (with polymorphic `Scheme` signatures on `_impl_method` `CoreGlobal`s).
   - Unlocks `continuation-control/modes`, `generic-capture/pure-coroutine`,
     `amb/depth-first`, `amb/breadth-first`, and `stm/entry` on
     `ash-diff compare run`.

4. **Tests, laws, property tests, and documentation**:
   - Add pure in-memory tests in `stage1/tests/` registered in
     `stage1/Ash.toml` covering:
     - `@builtin.machine` I32 conversion, checked/unchecked arithmetic, nested
       `i32_handle`, overflow bounds, and finite machine-status `law`/`prove`
       obligations;
     - indexed/trace types and polymorphic `ValidatedCore` instantiation
       validation;
     - concrete interface method dispatch across modules and seeded property
       checks for deterministic dispatch and `simplify_core_identities`
       preservation with method calls.
   - Update `stage1/README.md`, `docs/tasks/TASK-0102-stage-1-machine-scalars-indices-and-methods.md`,
     and `docs/trajectory.md`.

## Delivery boundary and named checkpoints

This milestone follows
[connected delivery planning](../project/agent-workflow.md#connected-delivery-planning).

### Named checkpoints

1. **Checkpoint A — `@builtin.machine` I32 scalars and `i32_handle`**:
   - Delivers `@builtin.machine` I32 summaries, validation, explicit
     `FrameMachineHandle` unwinding, finite algebraic laws/proofs, and pure
     tests.
   - Matches `machine-numerics/checked-i32` on `ash-diff compare run`.
2. **Checkpoint B — Indexed/trace types and polymorphic Core validation**:
   - Delivers trace-list/concat projection fixes and rank-1 polymorphic
     instantiation validation in `validate.ash`.
   - Matches `polymorphism/indexed-plan-missing-main` and
     `polymorphism/trace-forwarding` on `ash-diff compare run`.
3. **Checkpoint C — Concrete interface method dispatch**:
   - Delivers `CoreImplMethod` tables, `solve.ash` evidence recording,
     `module_check.ash` patching, and `machine.ash` dispatch.
   - Matches `continuation-control/modes`, `generic-capture/pure-coroutine`,
     `amb/depth-first`, and `amb/breadth-first` on `ash-diff compare run`.

### Producer and consumer interfaces

| Boundary | Producer | Consumer | Transferred data and ownership | Failure and unresolved scope | Integration check |
| --- | --- | --- | --- | --- | --- |
| Builtin machine signatures → Validator & Evaluator | `@stage1.resolve.ids` + `@stage1.types.env` | `@stage1.core.validate` + `@stage1.eval.{builtins,machine}` | `I32`, `I32Conversion`, `I32Arithmetic`, `I32Failure`, and `i32_*` binder/constructor/effect IDs under `ModuleId(104)`. | Other machine widths (`I8`, `U8`, `I16`, `U16`, `U32`, `I64`, `U64`, `F32`, `F64`) remain out of scope for `TASK-0102`. | `eval_machine_i32.ash`, `props_machine_i32.ash`, + `ash-diff compare run` (`machine-numerics/checked-i32`). |
| Constraint solver → Core zonker & Evaluator | `@stage1.types.solve` + `@stage1.types.module_check` | `@stage1.core.validate` + `@stage1.eval.machine` | `ImplInfo` `(MethodId, BinderId)` bindings and `CExprMethodCall` lowered to `CValVar(hidden_bid, ...)` during zonking. | Polymorphic dictionary-passing for `where`-constrained callees (e.g. `Eq.neq`, `Ord.lt` in `@std`) remains deferred to `TASK-0103`. | `eval_method_and_indices.ash` + `ash-diff compare run` (`continuation-control`, `generic-capture`, `amb/*`, `stm`). |

[TASK-0108](TASK-0108-stage-1-u32-for-sha256.md) follows up with the
`U32` conversions, division, and remainder used by SHA-256.

## Progress

- Implemented Checkpoint A (`@builtin.machine` I32 scalars and `i32_handle`):
  - Added `I32Convert` (`I32Converted`, `I32OutOfRange`), `I32Arithmetic`
    (`I32Value`, `I32Unrepresentable`), and `i32_{from_int,to_int,add,sub,mul,equal,checked_add,checked_sub,checked_mul,handle}`
    across `stage1/src/resolve/ids.ash`, `stage1/src/types/env.ash`,
    `stage1/src/core/validate.ash`, `stage1/src/module/loader.ash`, and
    `stage1/src/eval/{value,frame,builtins,machine,format}.ash`.
  - Added explicit `FrameMachineHandle(ByteSpan)` unwinding for checked I32
    overflow and 5 compile-time `pub prove` obligations on `I32RangeClass` /
    `I32ArithStatus` discharged under `--deny-assumed`.
- Implemented Checkpoint B (indexed/trace projection and polymorphic Core validation):
  - Fixed `project_atomic_type` in `stage1/src/surface/project_type.ash` to
    project nested `TraceLiteral` nodes (fixing `[Read] ++ T` in
    `indexed-plan.ash`).
  - Upgraded `stage1/src/core/validate.ash` to retain rank-1 `Scheme`s in
    `ValEnv` and validate `CValVar` references to polymorphic globals via
    `U.instantiate_scheme` + `U.unify` (fixing `trace-forwarding.ash`).
- Implemented Checkpoint C (concrete interface method dispatch):
  - Retained lowered `(MethodId, BinderId)` mappings in `ImplInfo`
    (`stage1/src/types/env.ash`), returned call-site `EvidenceEntry` selections
    from `solve_constraints_with_evidence` (`stage1/src/types/solve.ash`), and
    lowered resolved `CExprMethodCall` nodes to `CValVar(hidden_bid, ...)`
    during zonking in `stage1/src/types/module_check.ash` with polymorphic
    `Scheme` signatures on `_impl_method` `CoreGlobal`s.
- Registered 4 new pure in-memory test entries (`eval_machine_i32.ash`,
  `props_machine_i32.ash`, `eval_method_and_indices.ash`,
  `eval_trace_indices.ash`) and added negative polymorphic `validate_program`
  cases to `core_validation.ash`.
- Verified all `TASK-0102` gates:
  - `ash doctor`: `0.1.2` (`status: ready`).
  - `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash`: `0` files needing changes.
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: exit `0`.
  - `ash test --manifest stage1/Ash.toml --deny-assumed` and `python3 stage1/scripts/test.py`: `47/47` PASS.
  - `./stage1/scripts/build.sh`: built `stage1/build/ash1` under `--deny-assumed`.
  - `ash-diff compare lex`, `parse`, and `parse --tree`: `767/767` matched, `0` divergences.
  - `ash-diff compare run` (`tests/stage1-diff/manifest.json`): **`11/23` matched, `12` mismatched** (up from `3/23` in `TASK-0101`).
    - Newly matched (`8` cases): `polymorphism/indexed-plan-missing-main`,
      `polymorphism/trace-forwarding`, `machine-numerics/checked-i32`,
      `continuation-control/modes`, `generic-capture/pure-coroutine`,
      `amb/depth-first`, `amb/breadth-first`, and `stm/entry`.
- Updated `stage1/README.md` and `docs/trajectory.md`.

## Verification

1. `ash doctor` reports `status: ready`.
2. `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash`
   reports `0` files needing changes.
3. `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
4. `ash test --manifest stage1/Ash.toml --deny-assumed` and
   `python3 stage1/scripts/test.py` pass all registered entries.
5. `./stage1/scripts/build.sh` builds `stage1/build/ash1` under `--deny-assumed`.
6. `ash-diff compare lex`, `parse`, and `parse --tree` remain `767/767` with
   `0` divergences.
7. `ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
   reports exact matched/divergent counts recorded below.
8. `stage1/README.md`, `docs/tasks/TASK-0102-stage-1-machine-scalars-indices-and-methods.md`,
   and `docs/trajectory.md` are updated and all relative markdown links verified.

## Discoveries

- Lowering resolved `CExprMethodCall` directly to `CValVar(hidden_bid, ...)`
  during zonking in `module_check.ash` (using `ImplInfo`'s `(MethodId, BinderId)`
  table and `solve_constraints_with_evidence`) avoids adding a separate runtime
  method table to `CoreProgram` and automatically validates resolved impl
  method calls through `validate.ash`.
- Remaining `12/23` `ash-diff compare run` divergences are cleanly grouped into
  two categories for `TASK-0103`:
  - `7` cases (`backtracking-graph`, `recursion-schemes`, `std-search`,
    `std-tier1..4`): tuple/nested-constructor exhaustiveness checking
    (`type.non-exhaustive` in `stage1/src/types/pattern.ash`) and polymorphic
    `where`-constraint dictionary passing.
  - `5` cases (`interface-effects/*`, `surface-macros/*`): `@builtin.compiler.syntax`
    exports and compile-time procedural syntax transformer execution.

## Deviations

- None.

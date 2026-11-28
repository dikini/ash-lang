# Tasks

Tasks plan and record active implementation work authorized by an accepted
change proposal or architectural decision. They may record dependencies, work,
progress, verification, discoveries, and deviations. They never define
language semantics.

Use [the template](template.md) and allocate the next `TASK-NNNN` ID.

## Active tasks

- [TASK-0076: Interface-level prerequisites](TASK-0076-interface-level-prerequisites.md)
- [TASK-0077: Standalone LLVM builds](TASK-0077-standalone-llvm-builds.md)
- [TASK-0060: Frame Composition Work](TASK-0060-frame-composition-work.md) tracks
  the capacity repair for [issue #196](https://github.com/dikini/ash-lang/issues/196).
- [TASK-0059: Nested Cell Validation](TASK-0059-nested-cell-validation.md) tracks
  the correction for [issue #195](https://github.com/dikini/ash-lang/issues/195).
- [TASK-0068: Top-Level Declaration and Derive Macros](TASK-0068-top-level-declaration-macros.md)
  tracks the declaration and derive transition and its remaining gates.

## Planned and paused deliveries

- [TASK-0066: Effects and Resources Syntax Sugar and DX](TASK-0066-effects-resources-syntax-and-dx.md)
  plans a separate source proposal over the accepted ordinary foundation.
- [TASK-0069: Effects and Resources Foundation Proofs](TASK-0069-effects-foundation-proof-correspondence.md)
  tracks wider call and frame proofs, soundness, and compiler correspondence.

## Retained delivery evidence

TASK-0070 through TASK-0075 are complete on local `main`. The combined
implementation at `edd3da34` passed all seven stages of
`cargo xtask verify` with 3,547 passing tests. Independent review covered
macro hygiene, canonical scalar validation, checked `I32` failure, floating-point
status, contextual float literals, and division notation. The closed task
records and the CP-0035 through CP-0040 transitions are preserved in Git.
The retained descriptions and evidence are in [DN-0066](../design/DN-0066-c-machine-numerics.md),
[DN-0067](../design/DN-0067-operand-first-expression-macros.md), and
[DN-0068](../design/DN-0068-standard-library-prelude.md).

[TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
is complete on local `main` for the bounded foundation, with the reviewed Lean
proof and executable evidence. Its execution plans are preserved in Git.
[TASK-0063](TASK-0063-effects-as-interfaces.md) and
[TASK-0064](TASK-0064-retire-redundant-effects-contracts.md) are superseded by
the accepted replacement and retirement.

The expression-macro milestone was retained at `387fdc96` and QA confirmed
M01–M14. The completed TASK-0067 and its execution plan are preserved in Git at
`d0b1bf68`:

```sh
git show d0b1bf68:docs/tasks/TASK-0067-expression-macros.md
git show d0b1bf68:docs/plans/2026-11-05-expression-macros.md
```

The retained-control [specification](../../spec/README.md) and
[bounded evidence](../design/retained-control/README.md) are integrated on
Main through [PR #167](https://github.com/dikini/ash-lang/pull/167) at
`67c79ddc32a813cc0c9ddab2962f9e2aa849b028`. The C5 and Main handoffs are
complete. [Issue #165](https://github.com/dikini/ash-lang/issues/165) records
two analysis limitations without adding language restrictions.

The lexical-region product's language rules are in the
[specification](../../spec/README.md); its existing
[model evidence](../design/lexical-regions/evidence.md) retains the bounded proof
scope. [R5 #70](https://github.com/dikini/ash-lang/issues/70) records product
acceptance. The lexical-region implementation is integrated into Main through
[PR #157](https://github.com/dikini/ash-lang/pull/157).

[TASK-0053](https://github.com/dikini/ash-lang/blob/2766e8260e2590d9ebdca7abd699115b3cd02a8a/docs/tasks/TASK-0053-checked-owner-core-execution.md) and
[TASK-0054](https://github.com/dikini/ash-lang/blob/2766e8260e2590d9ebdca7abd699115b3cd02a8a/docs/tasks/TASK-0054-checked-sqlite-source-policy.md) are superseded
assignments, not completed delivery gates. Their history remains in Git.

The generic cell product checkpoint is integrated into local `main`. Its
[case map, verification and local history](../design/generic-cell/evidence.md)
record the completed transition, Main integration and exact scope.
[DN-0054](../design/DN-0054-base-lexical-region-memory-contracts.md)
retains informative questions about broader ownership and reclamation schemes.

## Historical source/static work

[TASK-0051: Checked FFI Contract Carriers](https://github.com/dikini/ash-lang/blob/2766e8260e2590d9ebdca7abd699115b3cd02a8a/docs/tasks/TASK-0051-checked-ffi-contract-carriers.md)
records the original F3 source/summary/Core/private-image work. That checked-host
programme is superseded and its specialized execution routes are retired. The
[obligation map](evidence/checked-ffi-original-acceptance/README.md) retains the
historical acceptance scope; it is not current product functionality.

## Historical ffi-ash closure coordination

The [original issue #7 handoff](https://github.com/dikini/ash-lang/issues/7#issuecomment-6234064548)
and [TASK-0041 history](https://github.com/dikini/ash-lang/blob/7471200efb1bd90782fcad81be54b992fbd92982/docs/tasks/TASK-0041-ffi-ash-milestone-closure.md)
retain the earlier foreign-policy milestone's coordination and acceptance
record. The accepted current `ffi-ash` scope is recorded in
[DN-0037](../design/DN-0037-ash-authored-foreign-library-interfaces.md) and the
[feature inventory](../project/implemented-features.md). The original library
and checked-host assignments are not active requirements of that current scope.

The [TASK-0042 performance record](../project/verification-performance-2026-10-20.md)
retains the completed controlled comparison and tooling findings. Its completed
task and execution plan are retired.

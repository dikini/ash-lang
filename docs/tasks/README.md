# Tasks

Tasks plan and record active implementation work authorized by an accepted
change proposal or architectural decision. They may record dependencies, work,
progress, verification, discoveries, and deviations. They never define
language semantics.

Use [the template](template.md) and allocate the next `TASK-NNNN` ID.

## Active tasks

- [TASK-0065: Effects and Resources through Ordinary Interfaces](TASK-0065-effects-through-ordinary-interface-composition.md)
  extends the verified local nominal-use checkpoint with qualified capture,
  lexical support/fresh authority and a connected opaque native resource;
  the whole replacement remains incomplete.
- [TASK-0060: Frame Composition Work](TASK-0060-frame-composition-work.md) tracks
  the capacity repair for [issue #196](https://github.com/dikini/ash-lang/issues/196).
- [TASK-0059: Nested Cell Validation](TASK-0059-nested-cell-validation.md) tracks
  the correction for [issue #195](https://github.com/dikini/ash-lang/issues/195).

## Planned and paused deliveries

- [TASK-0068: Top-Level Declaration and Derive Macros](TASK-0068-top-level-declaration-macros.md)
  owns the accepted CP-0034 delivery. Its branch and role assignments remain
  to be selected; implementation has not started.
- [TASK-0066: Effects and Resources Syntax Sugar and DX](TASK-0066-effects-resources-syntax-and-dx.md)
  plans the separate follow-up over the demonstrated base. Its source syntax,
  idempotent expansion and diagnostics do not gate TASK-0065 acceptance.
- [TASK-0063: Effects as Interfaces](TASK-0063-effects-as-interfaces.md) is
  paused, with its implementation and detailed evidence retained in the frozen
  branch. Supersession awaits acceptance of the replacement contracts and plan;
  the old delivery is not complete.
- [TASK-0064: Retire Redundant Effects Contracts](TASK-0064-retire-redundant-effects-contracts.md)
  is paused for scope reassessment. Replacement slices own their necessary
  retirement work; a separate cleanup phase is not carried forward automatically.

## Retained delivery evidence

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

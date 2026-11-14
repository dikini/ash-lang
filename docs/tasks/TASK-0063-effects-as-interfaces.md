# TASK-0063: Effects as Interfaces

- ID: `TASK-0063`
- Status: paused; replacement planned
- Related: [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [syntax and DX follow-up](../design/effects-resources/effect-interface-elaboration-proposal.md),
  [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
  [TASK-0064](TASK-0064-retire-redundant-effects-contracts.md).

> This task records the current hold. It does not define Ash semantics or
> authorize resuming the frozen implementation.

## Dependencies

The user paused the delivery on 2026-11-05 following withdrawal of the
fixed-result worker/`Comp` requirement. CP-0032 now follows the joint effects
and resource foundation in DN-0063; syntax sugar and DX have a separate
follow-up. The ordinary interface/function contracts and replacement delivery
plan remain to be settled.

[TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md) plans a
replacement from the production baseline with selective reuse. Once that
replacement's governing contracts and delivery plan are accepted, record this
task as superseded. Do not mark it complete or transfer its partial criteria
as completed replacement criteria.

## Work

Preserve the frozen implementation, evidence and working records. Reuse its
findings through the replacement's explicit inventory. The earlier execution
plan is historical delivery context, not an instruction to continue worker
repairs. No implementation, product verification, cleanup, merge or worktree
retirement is initiated by this record.

## Progress

All delivery agents acknowledged the hold. No Cargo or verification operation
was running at the stop, and the progress heartbeat was paused. The product
checkout was clean at `38692c7b9fdf8d4c20ecdaa9810d42b047c804e5` on
`codex/effects-interface-delivery` in
`/home/dikini/Projects/ash-lang-effects-interfaces`.

This concise current record is in the main checkout. The detailed earlier
ledger and execution plan remain unchanged in the frozen checkout and local
Git history. Retrieve them with:

```sh
git show 38692c7b9fdf8d4c20ecdaa9810d42b047c804e5:docs/tasks/TASK-0063-effects-as-interfaces.md
git show 38692c7b9fdf8d4c20ecdaa9810d42b047c804e5:docs/tasks/effects-as-interfaces-plan.md
```

No complete product criterion or integration acceptance was established for
this delivery. Earlier bounded results retain only their recorded scope.

## Verification

Verify this record's links, status and relationship to the revised proposals.
Keep the frozen source pin and evidence retrievable. Product verification
remains paused; the replacement requires fresh evidence for its own contracts.

## Discoveries

[CP-0032's frozen-implementation lessons](../proposals/CP-0032-row-indexed-handler-contexts.md#lessons-from-the-frozen-implementation)
record transferable seams and worker-specific failures. Neither a passing
component nor a test blocked before runtime establishes a complete delivery
path.

## Deviations

The worker-based delivery direction is withdrawn. Supersession is pending
acceptance of the replacement contracts and plan. This is a hold and a planning
transition, not a completed implementation or permission to discard work.

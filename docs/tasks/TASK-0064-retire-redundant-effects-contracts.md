# TASK-0064: Retire Redundant Effects Contracts

- ID: `TASK-0064`
- Status: superseded by verified retirement in TASK-0065
- Related: [TASK-0063](TASK-0063-effects-as-interfaces.md),
  [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [documentation policy](../project/documentation.md).

> This task records the disposition of the earlier cleanup plan. The
> specification defines current Ash.

## Dependencies

The original plan depended on TASK-0063 completing and integrating its
worker-based replacement. That delivery is superseded and its worker
requirement was withdrawn.

The accepted TASK-0065 replacement accounts for the retained consumers and
retires legacy machinery with the corresponding verified changes.

## Work

The old work is superseded by the
[verified retirement](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21).
The accepted scope leaves no separate cleanup phase from this assignment.

## Progress

The original task had classified and removed no product contracts. Its detailed
planning record remains in the frozen delivery tree:

```sh
git show 38692c7b9fdf8d4c20ecdaa9810d42b047c804e5:docs/tasks/TASK-0064-retire-redundant-effects-contracts.md
```

TASK-0065 retains the base boundary map and removal evidence. TASK-0066 owns
any later syntax work under its separate proposal.

## Verification

The [retained integration](effects-resources-requirements-gap-audit.md#retained-integration-and-acceptance-2026-11-21)
records the verified retirement and the evidence for surviving consumers.

## Discoveries

Worker-specific machinery and independently required type, scope, ownership,
cleanup and Store obligations must be distinguished before deletion. Ordinary
function composition does not itself establish every obligation of the old
implementation.

## Deviations

The retirement was delivered in TASK-0065 as part of the connected replacement.

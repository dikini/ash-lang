# Change proposals

Change proposals describe proposed changes to Ash language or runtime semantics.
They are prospective and do not describe current Ash before the complete change
is integrated into `main`.

Status has two current-tree values:

- `proposed` — under consideration and cannot authorize implementation;
- `accepted` — semantically agreed and may authorize tasks, but is still not
  current Ash.

Remove the proposal from its product branch after one checkpoint retains the
implementation, tests, specification update, review, and verification. Git
preserves the transition and its evidence. This cleanup prepares the branch for
integration; it does not make the change current.

Use [the template](template.md) and allocate the next `CP-NNNN` ID.

## Proposed changes

- [CP-0031: Remove the Legacy Integer Cell](CP-0031-remove-legacy-integer-cell.md)
- [CP-0032: Effects and Resources through Typed Interfaces](CP-0032-row-indexed-handler-contexts.md)
  preserves the integrated transition and the wider design proposals.
  [TASK-0065](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
  records acceptance of the bounded ordinary foundation and legacy removal.
  [TASK-0069](../tasks/TASK-0069-effects-foundation-proof-correspondence.md)
  tracks the deferred proof obligations.

## Accepted changes

- [CP-0040: Floating-point status division notation](CP-0040-status-division-notation.md)
- [CP-0039: Contextual floating-point literals](CP-0039-contextual-float-literals.md)
- [CP-0038: Checked I32 expressions](CP-0038-checked-i32-expressions.md)
- [CP-0037: C machine scalars](CP-0037-c-machine-scalars.md)
- [CP-0036: Operand-first expression macros](CP-0036-operand-first-expression-macros.md)
- [CP-0035: Standard library prelude](CP-0035-standard-library-prelude.md)

The [specification](../../spec/README.md) records the accepted, implemented
`ffi-ash` language, including generic cells, lexical regions, retained control
and pinned workers. Their transitions are integrated into Main. The bounded
[region model evidence](../design/lexical-regions/evidence.md) retains its
separate proof scope.

The [generic cell checkpoint evidence](../design/generic-cell/evidence.md)
retains the completed transition, verified local Main integration and
historical retrieval commands.

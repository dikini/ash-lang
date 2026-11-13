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
  follows the shared DN-0063 design: an explicit interface/function foundation
  for effects and lexical resources. Nominal usage and the connected qualified
  capture/fresh-authority extension are authorized; the whole replacement
  remains incomplete. [Syntax sugar and DX](../design/effects-resources/effect-interface-elaboration-proposal.md)
  are a separate follow-up, not base acceptance requirements.

## Accepted changes

- [CP-0034: Top-Level Declaration and Derive Macros](CP-0034-top-level-declaration-macros.md)
  — accepted module-level syntax rewriting and derives; implementation and
  connected evidence remain outstanding.

The [specification](../../spec/README.md) records the accepted, implemented
`ffi-ash` language, including generic cells, lexical regions, retained control
and pinned workers. Their transitions are integrated into Main. The bounded
[region model evidence](../design/lexical-regions/evidence.md) retains its
separate proof scope.

The [generic cell checkpoint evidence](../design/generic-cell/evidence.md)
retains the completed transition, verified local Main integration and
historical retrieval commands.

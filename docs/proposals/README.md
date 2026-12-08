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

- [CP-0032: Effects and Resources through Typed Interfaces](CP-0032-row-indexed-handler-contexts.md)
  preserves the integrated transition and the wider design proposals.
  [TASK-0065](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
  records acceptance of the bounded ordinary foundation and legacy removal.
  [TASK-0069](../tasks/TASK-0069-effects-foundation-proof-correspondence.md)
  tracks the deferred proof obligations.

## Retained changes

The [specification](../../spec/README.md) records current Ash.

[Source comments](../../spec/lexical-structure.md#tokens) (`//`, `///`, `//!`,
and nested `/* ... */`) were implemented under CP-0047 in `90863dad` and
covered across `@std` in `0e6f81d3`.

[Foreign `Bytes` results](../../spec/static-semantics.md#source-foreign-declarations)
(`{ const uint8_t *ptr; size_t len; }` copied into managed `Bytes`) were
implemented under CP-0046 in `5af1e33f` ([TASK-0095](../tasks/TASK-0095-foreign-bytes-results.md))
and retired in `e172699d`.

[CP-0045: First-order laws and contracts (history)](https://github.com/dikini/ash-lang/blob/358faa59803e24b349c398a7e4212dc94df5cf01/docs/proposals/CP-0045-first-order-laws-and-contracts.md)
records the language transition. [TASK-0092](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification)
records the qualification on `main` at `f95540a2`. See the
[current language rules](../../spec/static-semantics.md#propositions-and-laws)
and [compiler services](../tools/ash.md#revision-bound-compiler-services).

[Algebraic indices](../../spec/static-semantics.md#algebraic-indices)
were implemented under [CP-0044 (history)](https://github.com/dikini/ash-lang/blob/2b6a97dcd738a33485a4ab0ba34af392c06072d1/docs/proposals/CP-0044-algebraic-index-checking.md)
in [2b6a97dc](https://github.com/dikini/ash-lang/commit/2b6a97dcd738a33485a4ab0ba34af392c06072d1). See
[TASK-0091's retained evidence](../tasks/README.md#retained-delivery-evidence).

[Named source holes](../../spec/static-semantics.md#named-source-holes)
were implemented under CP-0043 in `959d777a`. See
[TASK-0090's retained evidence](../tasks/README.md#retained-delivery-evidence).

[CP-0041 (history)](https://github.com/dikini/ash-lang/blob/8760aa25d000a6b234b71e3aed865e5cde128cab/docs/proposals/CP-0041-interface-level-prerequisites.md)
was implemented on `main` at `8760aa25`. See [DN-0069](../design/DN-0069-interface-level-prerequisites.md)
for the implemented scope and verification links.

[CP-0031 (history)](https://github.com/dikini/ash-lang/blob/a06ef8423fe338b11f9f7513289649282e86b098/docs/proposals/CP-0031-remove-legacy-integer-cell.md)
was superseded by the [TASK-0065 wholesale removal](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#retained-integration-and-acceptance-2026-11-21),
which removed both integer and generic cells. The bounded
[region model evidence](../design/lexical-regions/evidence.md) retains its
separate historical proof scope.

The [generic cell checkpoint evidence](../design/generic-cell/evidence.md)
retains the completed transition, verified local Main integration and
historical retrieval commands.

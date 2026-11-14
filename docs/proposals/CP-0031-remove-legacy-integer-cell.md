# CP-0031: Remove the Legacy Integer Cell

- ID: `CP-0031`
- Status: proposed
- Related: [DN-0053](../design/DN-0053-scoped-generic-cells-without-native-owners.md),
  [DN-0061](../design/DN-0061-effects-and-resources-first-slice.md).

> This proposal is not current Ash. It records a change intended as part of
> the first effects-and-resources slice; it does not authorize implementation.

## Current behavior

Ash supplies two separate scoped-cell APIs. The compiler-owned
`@builtin.cell` supplies the legacy integer cell and the
`resource cell<R> ...` acquisition form. Its handle, sealed provider and
effect have distinct defining identities. The separate
`@builtin.generic_cell` supplies `Cell<R,T>`, its provider and effect, and
named acquisition for a fixed ordinary payload type `T`.

Both support scoped acquisition, reusable access, reads, writes and
scope-owned completion. Their identities and acquisition forms are not
interchangeable in the current language. See the
[legacy](../../spec/static-semantics.md#scoped-cells-and-resource-dependencies)
and [generic](../../spec/static-semantics.md#generic-cell-foundation) rules.

## Proposed behavior

Remove the legacy integer-cell language facility and its builtin API. Use the
existing generic-cell facility for scoped integer cells by instantiating its
payload type as `Int`. Resource, effect, capture and completion rules should
use the generic account for these programs, carrying the same relevant
resource and control facts without a separate integer-cell verification path.

Migrate programs, tests, fixtures and documentation that use the legacy
facility to generic cells. Update the associated handle, provider, effect,
operation and handler references together with acquisition syntax. Preserve
the purpose of behavioral and negative tests when migrating them; coexistence
tests and tests specific to the removed identities need an explicit new
disposition rather than a mechanical rename.

## Semantic delta

- `@builtin.cell` and its legacy `Handle`, `Provider`, `Ops`, `read` and
  `write` identities are removed.
- `resource cell<R> ...` is removed. Named generic-cell acquisition remains.
- Existing programs using the removed facility must migrate; its identities
  are not retained as an alternative API or automatically equated with the
  generic identities.
- Generic `Cell<R,Int>` follows the existing generic-cell rules, including
  exact effect selection, payload dependencies, scope and completion. Do not
  infer a general equivalence theorem or identical resource costs merely from
  the common operations.

The intended effect is to retain the useful integer-cell behavior through the
generic facility, while eliminating the language and implementation paths
specific to the legacy facility. The required evidence must establish the
relevant correspondence and identify any semantic or failure differences
encountered during migration.

## Affected specification areas

- [Syntax](../../spec/syntax.md#grammar) and
  [name resolution](../../spec/name-resolution.md#compiler-owned-cell-module):
  acquisition and builtin names, imports and identity rules.
- [Static semantics](../../spec/static-semantics.md#scoped-cells-and-resource-dependencies):
  integer-specific API, typing and dependencies, together with the generic
  cell, effects and cleanup interactions that remain.
- [Elaboration and Core validation](../../spec/elaboration.md#validation-boundary):
  resource carrier, builtin authentication and legacy-specific validation.
- [Dynamic cell execution](../../spec/dynamic-semantics.md#scoped-cell-execution):
  legacy execution and the remaining generic-cell and completion rules.
- The [specification overview](../../spec/README.md) and current tool and
  language documentation that describe the removed API.

## Resulting specification truth

After the complete change is integrated, the current specification describes
generic scoped cells as the supported cell facility. It describes integer
payloads as an application of that facility, not as a separate builtin cell
family. It no longer specifies the removed builtin or acquisition form as
current language features.

## Interactions

The two current APIs have different identities. Migration must update any
public signatures, effect rows, explicit handlers, imported helpers and
provider requirements that name the legacy API. Exact generic-cell identities
and ordinary handler precedence remain in force. Review interactions with
cleanup, nested cells, closures and dependencies, capture, resume and discard,
allocation regions and external boundaries.

Current generated program images record distinct builtin roles. Their handling
and any format/version consequences must be determined in the implementation
design; changing source syntax alone is not complete removal. Existing shared
Core, runtime or analysis machinery may still be needed for generic cells and
other resources. Reuse it where applicable and remove only the paths whose
legacy consumers have been eliminated.

[DN-0053](../design/DN-0053-scoped-generic-cells-without-native-owners.md)
records legacy API compatibility as a constraint of the implemented generic
cell checkpoint. It describes current Ash. Completion of this change supersedes
that compatibility constraint for the removed facility; update the note's
accepted-scope description when the product transition is retained.

## Non-goals

This change does not remove generic cells, introduce a new general resource
declaration, or decide the type-system judgments for the entire effects and
resources slice. It does not remove checks or shared analyses still required by
other consumers. System-level proofs remain separate from per-program checking.

## Required evidence

- Inventory production code, builtins, generated images, tests, fixtures,
  examples and current documentation that use or authenticate the legacy
  facility; record their migration or removal. Preserve historical pinned
  evidence as evidence of its original inputs.
- Update the applicable source-to-Core, validation and execution paths, and
  show that the actual consumers use generic-cell facts and existing shared
  mechanisms. Do not retain or reproduce legacy-only checks as a second path.
- Exercise migrated positive and negative cases, including aliases and helper
  signatures, exact handlers and rows, nested cells, retained payloads,
  capture/resume/discard, cleanup and region-backed values. Preserve tests for
  invalid programs under the resulting generic rules.
- Check that removed source forms and builtin imports are no longer admitted,
  and test the chosen program-image behavior. Check relevant failure and
  capacity behavior rather than assuming both implementations have identical
  resource costs.
- Update implementation, tests and the normative specification together.
  Review the change against DN-0061's in-scope proof-reuse and verification
  requirements and the independent Core validation decision.

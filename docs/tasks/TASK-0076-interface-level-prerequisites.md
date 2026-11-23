# TASK-0076: Interface-level prerequisites

- ID: `TASK-0076`
- Status: active
- Related: [CP-0041](../proposals/CP-0041-interface-level-prerequisites.md),
  [DN-0069](../design/DN-0069-interface-level-prerequisites.md)

This task tracks the local delivery on `codex/interface-prerequisites`,
based on `cf0dd884`. The proposal defines the semantic scope.

## Work and verification

- Declaration. Check multiple applications and reject malformed
  applications and declaration cycles.
- Evidence. Run cross-module generic callers. Exercise missing and
  conflicting witnesses, shared paths, determination, and mixed cycles.
- Delivery. Run focused interface suites, Core checks, format and docs
  checks. Obtain independent review for the verified candidate.

The local developer owns the three checkpoints in order. The production
path runs from a source interface header through checked metadata,
evidence selection, validated Core, and execution. The candidate remains
on its worktree branch for review and subsequent integration.

## Progress

The implementation uses ordinary visibility for all concrete
requirements. It flattens distinct implied applications after the
written requirements and reuses the existing method arguments in Core.

The regression fixtures cover declaration and evidence cycles, ordinary
visibility across imports, lexical captures, converging paths, and
determination before selection of implied applications. Independent
review exercised authored occurrence slots, imported nominal arguments,
and conflicting products after type substitution.

The frozen candidate passed the 1,812 library tests and 194 tests
across the interface, interface syntax, interface selection, scoped
evidence, and Core validation integration suites. The library run
included native host execution with the matching compiler and runtime.
Formatting, artifact links, and Markdown checks passed.

The delivery worktree remains separate from `main`.

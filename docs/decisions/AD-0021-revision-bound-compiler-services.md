# AD-0021: Revision-bound compiler services

- ID: `AD-0021`
- Status: accepted
- Related: [AD-0019](AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0022](AD-0022-on-demand-property-testing.md),
  [DN-0080](../design/DN-0080-late-stage-0-readiness.md),
  [DN-0082](../design/DN-0082-source-hole-snapshots-and-candidate-checking.md),
  [DN-0083](../design/DN-0083-stdio-compiler-harness.md)

## Decision

The Stage-0 CLI and local stdio MCP adapter share the ordinary compiler
services. The adapter serves one configured workspace and its allowed roots.
It exposes four operations.

| Tool | Contract |
| --- | --- |
| `check_skeleton` | Open or update a revision for an entry and configured roots, with optional authored selections or exact replay. Check the reachable source graph and return reached holes, coverage, first owning blocking diagnostic where one exists, and assumption notices from completed checks. |
| `inspect_hole` | Return the compiler-owned expected computation, visible relevant bindings, Scope and use obligations, residual index equations, active evidence, and contract goals for a reached hole. A compact projection can be expanded within the same revision. |
| `check_candidates` | Check an ordered list of ordinary expression snippets, using bounded concurrent trials against the same immutable revision and sibling selections. Return ordered trial reports and a replayable selection when there is a winner. |
| `run_spec_test` | Apply an optional exact selection, require complete entry admission and independent Core validation, then explicitly execute a fixture or property test through [AD-0022](AD-0022-on-demand-property-testing.md). |

A revision binds the compiler and checking basis, source bytes, entry and
root configuration, resolved dependency and syntax inputs, checking modes
including assumption policy, and selections. A hole selector binds its
module identity, source byte offset, and label. Repeated labels require an
exact selector. Later requests validate current inputs against the revision.
Changed inputs report stale state. Expired handles and unreached holes report
unavailable context. Outputs identify the pinned input revision used for
the request. Selections are read-only overlays of workspace source.

Trials check the full enclosing context and isolate substitutions, demand,
evidence, and diagnostics. The winner is the earliest accepted candidate
whose predecessors were conclusively rejected under the same context.
An unresolved sibling, interrupted trial, or work limit can leave selection
incomplete. Scheduling preserves input-order reports and winner selection
for matching inputs and limits.

A service-issued selection binds the revision, exact hole, candidate, and
fixed sibling choices. Applying it checks these inputs and produces a new
immutable revision with the fill included. Persisted exact replay requires
matching inputs and crosses ordinary source checking, module publication,
and independent Core validation before yielding an executable entry. Saved
snippets can instead be supplied as authored inputs to a new check on changed
sources.

Return versioned structured status, revision, completed stage, coverage,
causal diagnostics, and separate notices. Distinguish rejection,
incompleteness, stale and unavailable context, exhaustion, cancellation,
and transport failures. Reserve stdout for MCP frames and put observed
program output in the response. Apply documented request and response limits
and handle lifetimes. Compile-time transformers keep their ordinary syntax
host boundary. Target execution starts on an explicit test request.

## Context

The normal source driver supplies the checks used by both the CLI and the
revision-bound services. Client requests add immutable input revisions,
deterministic concurrent trials, and exact replay. The specification defines
the language obligations reported by these services.
[Checked source holes](../../spec/elaboration.md#checked-source-hole-lowering) ·
[Callable contracts](../../spec/static-semantics.md#callable-contracts)

## Consequences

The CLI and stdio adapter implement this decision. Reuse of verified
producer artifacts follows AD-0019 and requires matching inputs.
[Compiler service commands](../tools/ash.md#revision-bound-compiler-services) ·
[Stage-0 acceptance evidence](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification)

## Verification

Exercise the complete workflow through an advertised client and through the
CLI reference path. Cover changed imports and sibling selections, repeated
labels, stale handles, cold and warm runs, a later candidate completing before
an earlier one, rejection versus exhaustion, and an incomplete entry that
cannot execute. Include contract obligations and assumption outcomes in the
actual client flow. Retain the evidence under the integrated
[Stage-0 delivery target](../design/DN-0080-late-stage-0-readiness.md#delivery-target).

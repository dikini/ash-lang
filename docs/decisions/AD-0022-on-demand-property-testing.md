# AD-0022: On-demand property testing

- ID: `AD-0022`
- Status: accepted
- Related: [AD-0019](AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0021](AD-0021-revision-bound-compiler-services.md),
  [DN-0083](../design/DN-0083-stdio-compiler-harness.md),
  [DN-0084](../design/DN-0084-stage-0-bootstrap-qualification.md)

## Decision

One runner serves `ash test --spec-input FILE ENTRY` and the stdio
`run_spec_test` operation. Ordinary builds perform static contract checking.
Test requests admit a complete entry and run it with bounded work and fresh
runtime state. Fixture requests specify an expected result or failure.
Property requests specify the concrete law instance or contract, deterministic
generator and shrinker, optional boundary inputs, case count, optional seed,
and work limits. A contract request names its resolved subject. For a law
request, the instance specifies every operation, and a law with no operation
parameters need not name a subject.

Fixtures that require an explicit native provider use ordinary native
admission. Supply the provider as a link input to `ash build`, run the
resulting executable, and check its observations through the ordinary native
workflow. `ash test` and `run_spec_test` use interpreter-backed Core execution.
[Native link inputs](../tools/ash.md#native-link-inputs)

Prepare one independently validated Core entry for a property batch.
The entry passes typed cases through ordinary calls. A guard may establish
the subject call's precondition only after the compiler checks that the guard
corresponds to that precondition and the actual argument. Specialize the
proposition and expand its law references. Pass typed case values to the
leading universal binders in declaration order. Reject a quantifier that
remains in the precondition or oracle. The property profile uses no native
providers. [Property manifests](../tools/ash.md#property-manifests)

The generator maps the recorded seed and ordered case index to a typed
input. Evaluate explicit boundary cases before generated attempts. The
case count specifies attempts. A completed pass requires that many
attempts and at least one admitted case. A false oracle on an admitted
case produces a counterexample. Report insufficient admitted cases,
program failure, generator or oracle failure, exhausted work, and
cancellation separately. Keep the original concrete failure. Repeatedly
select the first smaller candidate that reproduces the failure and meets
the precondition, until shrinking exhausts its choices or budget.

An omitted seed draws fresh entropy before result lookup. Report and
persist the actual seed before case one. Preserve the seed of an interrupted
run in its incomplete record. Pin the generator, executable inputs, and
runner/options for exact seeded replay. Retain a typed concrete failing
input for a new run against changed inputs, preserving mathematical
integers, constructor identities, and tuple order.

The result cache is separate from the verified Core cache. Key results on
the exact proposition and oracle, transitive executable inputs and selected
evidence, generator and runner versions, seed, boundary cases, and limits.
Apply current revision and assumption-policy checks before serving a hit.
Only a completed pass or counterexample can satisfy a property lookup.
Identify a cached result in the report. Force rerun skips the result
cache and can reuse prepared Core. Test results are observations and carry
no proof or assumption-discharge authority.

## Context

Explicit requests allow exploratory runs to broaden the sampled inputs.
Keeping the concrete case and its seed supports repeatable debugging and
comparison between Core and ELF. A provider can change its behavior while
retaining its public contract, so its executable identity is required for
result reuse.

## Consequences

The CLI test command and stdio service use the shared runner, receipts, and
result cache. Cancellation must leave the service able to accept the next
request and report which observations or cleanup completed.
[Execution and retention limits](../tools/ash.md#property-manifests) ·
[Stage-0 acceptance evidence](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification)

## Verification

Verify that ordinary compilation leaves the generator and runner idle.
Execute a seeded split check, show two controlled fresh seed draws, and
recover the recorded seed after interruption before case one. Exercise
exact replay, concrete counterexample replay, zero admitted cases, and
cancellation of a nonterminating request. Change a private provider body
without changing its contract and require fresh execution. Require strict
policy rejection despite an existing allowing-policy result. Compare the
same concrete cases through Core and standalone ELF as part of the full
[Stage-0 qualification](../design/DN-0084-stage-0-bootstrap-qualification.md).

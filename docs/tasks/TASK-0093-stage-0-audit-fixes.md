# TASK-0093: Repair Stage-0 audit findings

- ID: `TASK-0093`
- Status: complete
- Related: [TASK-0092](TASK-0092-late-stage-0-delivery.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md)

> This task records the five fixes authorized after the Stage-0 documentation review.

## Baseline and scope

`codex/stage0-audit-fixes` starts at `56ff25ce923e7182489b09ade077942b718ca353`.
The [Main qualification](TASK-0092-late-stage-0-delivery.md#main-qualification)
remains evidence for `f95540a226cebb86c7d02738969c373e75b765fd`.
The 256 KiB worker-limit bug was resolved by isolating phase frames in
`src/driver.rs`, `src/elaborate.rs`, and `src/parser/project.rs` and restoring
`ADDITION_TEST_WORKER_LIMIT` to `256 * 1024`.

## Work and acceptance

| Finding | Required result and connected checks |
| --- | --- |
| Spaced `<=` | The [proposition grammar](../../spec/syntax.md#grammar) accepts adjacent `<=` with or without surrounding whitespace. Reject space or tab inside the operator and preserve `<`, `=`, and type argument parsing. |
| `export-core` diagnostic | Given a checked dependency whose artifact was withheld by source-backed contract checking, report the reason for withholding. A module outside the checked graph retains its own diagnostic. Preserve the export restriction and runtime-only source-free admission. |
| Postcondition order | Check local call dependencies before their callers. Both orders of the `use` and `id` declarations check. Treat a mutually recursive group as a unit. Its calls still check preconditions and its members cannot use one another's postconditions. A failed callee reports its own failure. |
| Method preconditions | Apply the [direct-call rule](../../spec/static-semantics.md#callable-contracts) in implementation bodies. The same `id(0)` call passes with `requires true` and `requires 0 <= arg`, and fails with `contract.precondition` for `requires 0 < arg`. Record any proof assumptions with their defining identities and verify the resulting audit and strict admission. |
| Imported opaque logical sorts | The provider establishes admission for its nominal sort. Importers can quantify over the same admitted type and use its exported law without gaining constructor or payload access. Check the opaque and transparent controls, an inadmissible payload, and verified reuse. Apply existing checked finiteness rules for recursive sorts. |

## Producer and consumer boundaries

- The parser feeds comparison syntax into the ordinary proposition checker.
  Source adjacency determines the operator before logical checking.
- The checked graph supplies module membership and export eligibility to the
  CLI. Preserve those distinctions when an artifact is absent. The CLI must
  neither emit a withheld artifact nor recategorize a failed source check.
- The resolver and ordinary method checker supply exact callable identities,
  types, and selections to the contract checker. The checker uses its call
  dependencies for proof scheduling. It records method call proofs and their
  trust dependencies for verified publication and subsequent policy checks.
- The defining module's checked nominal declaration establishes sort
  admission. The dependent checker consumes evidence against the exact
  nominal identity and applicable type arguments. This must preserve opaque
  source access, invalidate stale evidence, and carry the distinction between
  sort admission and value finiteness through verified reuse.

## Delivery and verification

One developer owns source edits and Cargo runs in the existing checkout. The
orchestrator owns the integrated candidate and acceptance record. An independent
reviewer checks the shared proof and publication boundaries and the frozen
candidate. Implementation proceeds in small increments, starting with the
parser and diagnostic changes. Review the dependency schedule before wiring
method call proofs. Review opaque sort evidence before changing the producer
or importer.

Each increment records its focused command, inputs, outcome, and remaining
work. The connected check uses the ordinary CLI and shared compiler services.
Re-run the retained Stage-0 client and paired execution paths on the integrated
candidate where these changes affect their assumptions, contracts, or artifact
admission. Run a fresh `cargo xtask verify` once the five changes and review
repairs are pinned. The developer runs the gate, the reviewer checks the
receipts, and the orchestrator confirms the retaining commit. Report focused
checks, review, and the workspace gate separately.

The previous full gate took about 17 minutes with a compatible cache. Work
before it depends on how much existing method-body and opaque-summary evidence
can be reused. Re-estimate after the boundary review.

## Progress

The parser increment reproduced acceptance of separated punctuation in
ordinary source and in a declaration template. Both regressions now pass.
All 53 parser tests and the focused declaration-template and integer-contract
CLI tests passed. The frozen patch and verification receipt are under
`target/stage0-audit-fixes/` as `parser-proposition.patch` and
`parser-proposition.md`. Review found two library-test parser initializers
that still used the former field name. Both were repaired and passed two
focused library parser tests, and re-review closed the finding. See
`target/stage0-audit-fixes/parser-test-initializers.md`. The integrated gate
remains open.

The export increment reproduced the misleading diagnostic and now passes its
withheld and outside-graph cases. An ordinary export still admits under the
source-free runtime path after removing its original source. See
`target/stage0-audit-fixes/export-core.md` for the focused commands and pins.
Independent review matched the frozen source, pins, and CLI evidence.

The scheduling increment passed both declaration orders, the reported location
of a failing callee, recursive obligations, and source-order call proof audit
checks. Independent review matched the frozen implementation and receipts.
See `target/stage0-audit-fixes/postcondition-schedule.md`. Method call proof
integration, opaque sort admission, and the integrated gate remain open.

The focused method tests now prove direct caller obligations and record the
exact hidden method owner and imported assumption identity in the audit.
They also check warm provider invalidation, strict admission, and the finite
recursive argument boundary. See `target/stage0-audit-fixes/method-preconditions.md`.
The method dependency follow-up must cover concrete dispatch, abstract
requirements, and local witnesses passed through imported dispatchers.
Those focused controls passed. See `target/stage0-audit-fixes/method-call-scc.md`.
Independent review found a finite constructor tree with an unknown scalar
leaf could still be rejected. The repair follows the exact payload sort and
retains the cyclic-input rejection. Re-review matched the focused evidence in
`target/stage0-audit-fixes/method-finiteness.md`. The monomorphic abstract-head
repair also passed and cleared re-review. A closed requirement can still
create a false cycle with an incompatible generic head. The remaining repair
uses the existing bounded implementation-head matcher. The red fixture has
`Step<Flag>` and a separate `Step<Box<A>>` implementation.
The focused repair passes that control and preserves the matching
`Step<Box<Int>>` dependency. See
`target/stage0-audit-fixes/method-generic-head.md` for the tests and pins.

Opaque quantifier checks pass through ordinary source and the incremental
service, including a nested block assumption and the original reproducer.
The in-process check verifies summary hits at the provider and facade and
rejects after a hidden payload edit. The kind and carrier inventories passed.
Independent review matched the frozen source, proof authority, and receipts.
See `target/stage0-audit-fixes/opaque-quantifier.md`. Explicit type-only law
specialization and provider-authored construction and pattern replay also
passed focused checks and independent review. The receipt is
`target/stage0-audit-fixes/opaque-law-replay.md`. The next opaque increment
checks nonrecursive opaque values at callable contract boundaries. Its CLI
round trips passed for a local contract and for a typed caller with no local
contract clauses. The verified caveat remains checked finiteness for
newly projected recursive values. See `target/stage0-audit-fixes/opaque-callable.md`.
Independent review matched the callable boundary and its focused evidence.

A separate callback fixture under `target/stage0-audit-fixes/imported-callback/`
passed ordinary `ash --no-cache` checking before the repair. The method used a
verified imported postcondition from a call that could dispatch back to it.
The incremental path fails earlier when publishing the generic signature.
The accepted rule withholds the imported return premise for a confirmed
callback cycle. The producer must identify the callback through checked
evidence, and the consumer must use the exact selected implementation when
checking the cycle. Focused CLI tests exercise direct callbacks, one local
helper, and a chain through an imported checked callback summary. The controls
retain the result premise for unused witnesses and different methods in the
same witness. See `target/stage0-audit-fixes/imported-callback.md` and
`target/stage0-audit-fixes/forwarded-callback.md`. Independent review matched
the frozen code and focused evidence. Helper forwarding uses published
callback pairs when a call goes through an imported contract. Uncontracted
external helpers and prerequisite dispatch nested in a concrete witness
remain outside the confirmed callback cases.

## Integrated candidate

The focused implementation and review are complete. Run the fresh workspace
gate and the [connected client and paired execution commands](TASK-0092-late-stage-0-delivery.md#verification)
on the pinned retaining candidate. Keep the candidate frozen through the
workspace gate, native linking, and client runs. Record the exact commit,
receipts, and remaining scope under `target/stage0-audit-fixes/`.

The first frozen candidate at `54de0553b30fa49bf07580e8b528c3ada74e0048`
passed format, metadata, checking, and build. Clippy rejected the complex
return type of the call graph collector. The failed run is recorded under
`target/stage0-audit-fixes/candidate-54de0553/verification/` as
`run-1796661039739435870-29.json`. Run the full gate again on the repaired pin.

The next candidate at `45318853c0b833ddb20a7b6c3241322dca668aa7` passed
format, metadata, checking, build, and Clippy. The workspace tests reported
3,922 passes and one failure. The architecture guard rejected replacing the
resolved module's opaque-sort evidence field by assignment. The gate stopped
before documentation. The full result is recorded in
`target/stage0-audit-fixes/candidate-45318853/result.md`. The reviewed repair
publishes the evidence once and preserves the same reader and both driver
paths. The focused receipts are in
`target/stage0-audit-fixes/opaque-source-publication/`.

## Review findings

The verified defining-module summary already contains opaque data constructor
families and payload types. Ordinary source import exposes a narrower summary.
Evaluate a projection for proof checking that preserves this separation and
uses the authenticated defining identity and exact type application.
Cached exports omit retained source handles. Proof reachability must use
verified dependencies across those exports and require source-check authority
for the defining module. The live source lookup alone is insufficient for a
warm facade or defining-module reuse.

A source-only control found an existing finiteness gap with transparent
recursive data. An uncontracted `relay value = takes(value)` can forward a
cyclic `Stream` to `takes : Stream -> Unit requires true`. The checker rejects
the direct cyclic call and accepts the direct finite call. Keep the existing
transparent forwarding gap open. The opaque-sort repair must establish value
finiteness separately from sort admission when it enables a new crossing.

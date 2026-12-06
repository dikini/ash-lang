# DN-0083: A stdio compiler harness

- ID: `DN-0083`
- Status: exploring
- Related: [DN-0046](DN-0046-agent-semantic-exploration-and-feedback.md),
  [DN-0080](DN-0080-late-stage-0-readiness.md),
  [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md),
  [CP-0045](../proposals/CP-0045-first-order-laws-and-contracts.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md),
  [DN-0084](DN-0084-stage-0-bootstrap-qualification.md)

> This note records an exploratory design.

[AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md) and
[AD-0022](../decisions/AD-0022-on-demand-property-testing.md) record the
accepted service and testing decisions.

## Question

Can an existing agent client drive the source-hole workflow through a thin
local `ash mcp` adapter and obtain repeatable compiler and test results?

## Context

The [CLI](../tools/ash.md#source-hole-synthesis) already supplies review and
selection replay, and the [private module cache](../tools/ash.md#incremental-module-cache)
shares verified results across invocations. These are the reference lane.
[DN-0046](DN-0046-agent-semantic-exploration-and-feedback.md#shared-compiler-services)
describes the wider semantic workspace. This design covers the operations
necessary to fill an authored hole and test a complete entry.

## Constraints

- Preserve one compiler path for source checking, selection, and verified entry
  execution. The adapter handles request framing, snapshot references, limits,
  and presentation. The host chooses how to generate candidates.
- A long-lived process may reuse compiler work. Each requested program run
  starts from explicit inputs and fresh runtime state. A static call never
  executes the target program. Existing compile-time transformers can run
  only through their bounded syntax host. [Syntax transformer execution](../../spec/syntax-expansion.md#transformer-execution)
- Keep the working directory and permitted roots explicit. Keep the candidate
  and selection overlay read-only with respect to workspace source. Existing
  private cache writes remain governed by the compilation driver.

## Proposed tool contract

### Service and transport

The CLI and `ash mcp` use the same compiler services. The server serves one
configured workspace and its allowed roots. It owns revision handles and
per-request limits. Existing source review and manifest replay remain the
CLI reference for ordinary checking inputs. A service-issued selection
adds the exact replay binding in [DN-0082][replay].

| Tool | Inputs and result |
| --- | --- |
| `check_skeleton` | Read the entry/module and configured roots, with optional authored selections or exact replay, into a revision. Check the reachable source graph under the given compiler and assumption policy. Return a revision token, whether checking completed, the first owning blocking diagnostic where one exists, any reached holes and any assumption notices established by completed checks. Discovery coverage may end at an earlier blocking error. |
| `inspect_hole` | Use a snapshot token and exact hole selector to return the structured and compact views in [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md). Return ambiguity, staleness or unavailable context explicitly. |
| `check_candidates` | Use the same token, target hole, fixed prior selections and ordered snippets. Return isolated, ordered trial results and the earliest checking candidate under the agreed budget. Return which enclosing checks completed. Include replay input when the choice is eligible. Successful inspection or a local trial issues no execution handle. |
| `run_spec_test` | Accept an entry at a named revision, optional exact selections, and a fixture or property test request. Apply the selections, require a complete entry, and perform ordinary linked-program admission and independent Core validation. Run the interpreter with explicit limits. Return the fixture observation or the seeded property test report. |

Requests identify the entry and root configuration when opening a revision.
Later requests carry that revision's handle and the exact hole selector when
applicable. The selector contains the module identity, source byte offset,
and label. Candidate requests contain an ordered list of snippets and the
budget. Responses carry `schema_version`, `revision`, `status`, the
completed checking stage, coverage, diagnostics and notices. A selection
identifies the checked overlay and its replay binding. It can be applied by
`check_skeleton` to obtain the next revision or by `run_spec_test` to finish
and execute a selected entry.

An earlier source error gives a rejection and the first owning diagnostic.
Reached holes with pending checks give an incomplete result. A revision
mismatch gives stale input. An expired handle or an unreached hole gives
unavailable context. Exhaustion and cancellation carry the work completed.
An invalid protocol request gives a transport error. Keep notices separate
from blocking diagnostics. Document request and response size limits and
handle lifetimes. Version results independently of the MCP protocol.

The stdio adapter exposes exactly these tools through the qualified protocol
revision. Use its specified negotiation and tool discovery.
Reserve stdout for protocol messages and keep compiler and program output
inside structured responses. Send server logs to stderr. Handle an unsupported
protocol version and a closed pipe without losing the source diagnostic from
another request. [MCP stdio transport][stdio] ·
[MCP tool schemas](https://modelcontextprotocol.io/specification/2025-11-25/server/tools)

### Property test execution and replay

Use the same test request from an explicit CLI test invocation and from
`run_spec_test`. An ordinary compile checks the contracts. Explicit test
requests have these forms. The proposed command `ash test --spec-input FILE
ENTRY` takes the request from a workspace-local manifest.

| Request | Required inputs | Outcome |
| --- | --- | --- |
| Fixture | Complete entry, optional exact replay, expected closed result or failure, and execution limits | Actual result and displayed type or structured failure, and whether it matched |
| Property | Concrete law instance or function contract, resolved subject, deterministic generator and shrinker, case count, optional seed, and work limits | Seed, admitted and discarded case counts, outcome, and any concrete counterexample |
| Replay | Recorded seeded request or its concrete failing input, plus the current subject and checking inputs | Exact replay for matching inputs. A concrete case can also check an updated subject as a new run. |

The generator is fixed by the request and its checked dependencies. It
maps a seed and case index to a concrete ordered tuple of values for the
subject. A shrinker produces a bounded ordered set of smaller candidates
from a failing input. Use deterministic evaluation and a fresh execution
state for each request. Preserve the order of generated cases and accepted
shrinks. Test requests can include explicit boundary inputs, evaluated
before the generated cases. The case count is the number of generated
attempts. A successful batch completes that many attempts and admits at
least one case.

Prepare one validated Core entry for the batch. Supply the case values
through ordinary typed calls inside that entry. A generated `Unit` entry
can include concrete cases or call the pinned generator with the recorded
seed and case indices. The compiler checks the generated entry under the
ordinary entry rules. For a contracted subject, an executable precondition
guard must have the proposition's checked interpretation. The true branch
supplies the matching call premise. A false guard discards the case. For an
ordinary test subject with the same sorts, the test applies the proposition
to the observed inputs and outputs. Preserve the case values and result
observations needed for comparison and replay. Encode mathematical integers
exactly, including values outside machine range, and retain constructor
identities and tuple order. [Law interpretation][propositions]

Report a counterexample only for an admitted case with a false oracle.
Distinguish a passing batch from insufficient admitted cases, a program
failure, an oracle or generation failure, time or work exhaustion, and
cancellation. Keep the original concrete counterexample. At each shrink
step, select the first still-failing smaller input in shrinker order. Stop
when the shrinker has no such input or its budget expires. A shrink rechecks
the precondition and the failing observation. A saved case is independently
usable for replay when generator versions change.

An explicit seed selects a repeatable case sequence for a pinned generator,
runner and set of options. If the caller omits the seed, the test runner
draws a new random seed before looking up the result cache. Report and
persist the actual seed before evaluating the first case. New seeds explore
different samples from the same generator. Keep deliberate boundary cases
in the suite alongside generated inputs.

Keep the result cache separate from the verified Core cache. Key a report on
the property and its oracle, the complete executable fingerprint including
transitive implementation bodies and selected evidence, the generator and runner
versions, the actual seed, the boundary cases, and the case, execution, and
shrinking limits.
Apply current revision and assumption-policy checks before returning a cache
hit. Distinguish a cached result from a fresh run. A force-rerun option
bypasses the result cache and can still reuse the prepared Core entry.
Retain an interrupted run as incomplete and keep its seed available for
replay. A completed property pass or counterexample can satisfy a cache
lookup. Other reports remain available as records of that execution. A
counterexample report retains the concrete shrunk input for a new run after
source or generator changes.
[AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md#container-format-invalidation-keys-budgets-and-cache-layout)

### Execution authority

The property-test profile uses complete entries without native providers.
Run any supported explicit native fixture through the same provider admission
used by the interpreter, with provider inputs recorded in the request or its
configured fixture. The adapter grants no ambient handler, native symbol, or
host callback. A fresh interpreter does not reset external state. Bound
execution and handle cancellation so the server can accept the next request.
If execution is canceled, report the observations actually obtained and
whether cleanup completed. Refuse an incomplete, stale or policy-rejected
test before entry execution. [Program admission][program] ·
[DN-0046](DN-0046-agent-semantic-exploration-and-feedback.md#effect-and-resource-authority)

### Existing clients

Qualify the complete workflow through an existing client configured with the
local command and workspace arguments. Record the client version, actual
configuration location and verified protocol version. Check Claude Code,
Codex, OpenCode, Pi, Antigravity and T3 Code individually before documenting
them as supported. A shared `.mcp.json` or TOML example cannot establish
compatibility across clients.

The workflow belongs in concise project guidance for the consuming
workspace. The architect authors a skeleton using admitted hole positions,
checks it, and selects a reached hole. A human or an existing client passes
the inspected goal and its snapshot reference to the hole filler. The filler
proposes expressions, expands context if needed, and uses the batch checker.
Replay the chosen expression or author it into source and recheck the new
revision. Run the spec test explicitly once the complete entry is ready.
Optional native agent profiles only encode this sequence. The workflow can
run in one client session without a delegated agent.

## Evidence and experiments

1. Drive the connected scenario from [DN-0080](DN-0080-late-stage-0-readiness.md)
   through a real existing client's stdio connection. Compare status,
   diagnostic code and origin, winner, selected Core, and execution observation
   with the CLI reference. Exercise the delivered contract and assumption
   policies through this same workflow.
2. Exercise an earlier source error, repeat labels, a stale graph, one rejected
   fill, an unresolved sibling hole, an unsupported test entry, and a policy
   rejection. Include bad messages, oversize requests, a client disconnect,
   and a nonterminating test interrupted before a new valid request.
   Check that the actual client can consume the structured results.
3. Use a target-program observation to show that static calls did not run it
   and that two explicit runs started fresh. Compare an expected result,
   an expected language failure, and a wrong expectation. If native fixtures
   enter the profile, also exercise a missing provider and cleanup observation.
4. Measure cold loading, warm static calls, inspection size and candidate work,
   and prepared Core execution independently. Report the fixture, machine and
   cache state. Use interpreter latency measurements to decide whether a
   millisecond target is realistic for the qualified inputs.
5. Run property tests with two controlled seed draws and verify that each
   report carries its own seed and that the runner uses it to generate inputs.
   Replay a recorded seed with and without a cached result, and replay a
   concrete shrunk failure. Interrupt a run after recording the seed and
   before the first case, then recover that seed. Change only a provider body
   while keeping its contract and confirm that the previous result is
   ineligible for reuse. Request the same property from a new strict-policy
   check of the graph and require policy rejection before result-cache reuse.

## Implementation choices

Choose storage for live revisions, a batch representation, scheduling,
and cache layout during delivery. Size the documented request, response,
execution, and retention limits against the qualification fixtures.

[stdio]: https://modelcontextprotocol.io/specification/2025-11-25/basic/transports
[program]: ../../spec/static-semantics.md#globals-and-modules
[replay]: DN-0082-source-hole-snapshots-and-candidate-checking.md#selection-and-replay
[propositions]: ../proposals/CP-0045-first-order-laws-and-contracts.md#publication-erasure-and-test-interpretation

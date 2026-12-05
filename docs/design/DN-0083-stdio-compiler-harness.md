# DN-0083: A stdio compiler harness

- ID: `DN-0083`
- Status: exploring
- Related: [DN-0046](DN-0046-agent-semantic-exploration-and-feedback.md),
  [DN-0080](DN-0080-late-stage-0-readiness.md),
  [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md),
  [DN-0084](DN-0084-stage-0-bootstrap-qualification.md)

> This note records an exploratory design.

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

## Candidate directions

### Service and transport

Implement the compiler operations as transport-independent requests. Compare
the current command and review/replay files with a resident stdio adapter
over the same checks. Measure the effect of resident snapshots separately
from reuse through the existing disk cache. Add no orchestrator, model
provider or HTTP client to Stage-0. Compare a larger interactive service only
when the four operations expose a missing requirement.

| Tool | Inputs and result |
| --- | --- |
| `check_skeleton` | Read the entry/module and configured roots into a revision. Check the reachable source graph under the given compiler and assumption policy. Return a revision token, whether checking completed, the first owning blocking diagnostic where one exists, any reached holes and any assumption notices established by completed checks. Discovery coverage may end at an earlier blocking error. |
| `inspect_hole` | Use a snapshot token and exact hole selector to return the structured and compact views in [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md). Return ambiguity, staleness or unavailable context explicitly. |
| `check_candidates` | Use the same token, target hole, fixed prior selections and ordered snippets. Return isolated, ordered trial results and the earliest checking candidate under the agreed budget. Return which enclosing checks completed. Include replay input when the choice is eligible. Successful inspection or a local trial issues no execution handle. |
| `run_spec_test` | Accept a complete entry at a named revision, explicit selections and either a fixture or a property test request. Replay the selections and use ordinary linked-program admission and independent Core validation. Run the interpreter with explicit limits. Return the fixture observation or the seeded property test report. |

Use distinct outcomes for compiler rejection, incomplete checking, stale
or unavailable context, exhausted work, and transport errors. Keep notices
separate from blocking diagnostics. Cache no partially checked module as a
valid producer. Version the result schema independently of the MCP protocol
version. Set request and response size bounds, release revision handles when
their documented lifetime ends, and stop canceled work without claiming
completion.

The stdio adapter exposes exactly these tools through the qualified protocol
revision. Use its specified negotiation and tool discovery.
Reserve stdout for protocol messages and keep compiler and program output
inside structured responses. Send server logs to stderr. Handle an unsupported
protocol version and a closed pipe without losing the source diagnostic from
another request. [MCP stdio transport][stdio] ·
[MCP tool schemas](https://modelcontextprotocol.io/specification/2025-11-25/server/tools)

### Property test execution and replay

Use the same runner from an explicit CLI test invocation and from
`run_spec_test`. An ordinary compile checks the contracts. An explicit
property test prepares one validated Core entry and runs the generated
batch against it. The entry receives each concrete case through a documented
typed input boundary. Admission checks the test program and its inputs under
the ordinary entry and Core rules. The delivery can choose the representation
of the batch and whether the runner supplies it during entry preparation or
invocation.

An explicit seed selects a repeatable case sequence for a pinned generator,
runner and set of options. If the caller omits the seed, the test runner
draws a new random seed before looking up the result cache. Report and
persist the actual seed before evaluating the first case. New seeds explore
different samples from the same generator. Keep deliberate boundary cases
in the suite alongside generated inputs.

Keep the result cache separate from the verified Core cache. Key a report on
the property, the complete executable fingerprint including transitive
implementation bodies and selected evidence, the generator and runner
versions, the actual seed, and the case, execution, and shrinking limits.
Apply current revision and assumption-policy checks before returning a cache
hit. Distinguish a cached result from a fresh run. A force-rerun option
bypasses the result cache and can still reuse the prepared Core entry.
Retain an interrupted run as incomplete and keep its seed available for
replay. A failing report retains the concrete shrunk counterexample for a
new run after source or generator changes.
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
   ineligible for reuse. Repeat a permitting-policy result request under
   strict admission and require policy rejection.

## Open questions

- Does the supported workspace input contract include unsaved overlays?
- What snapshot lifetime and request limits preserve useful interactive
  behavior with the clients selected for qualification?
- Which native-backed fixtures, if any, need to run through the
  adapter rather than the offline qualification runner?

[stdio]: https://modelcontextprotocol.io/specification/2025-11-25/basic/transports
[program]: ../../spec/static-semantics.md#globals-and-modules

# DN-0080: Late Stage-0 readiness

- ID: `DN-0080`
- Status: accepted
- Related: [DN-0072](DN-0072-stage-0-native-executable-requirements.md),
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [DN-0077](DN-0077-standalone-llvm-core-parity.md),
  [CP-0045](../proposals/CP-0045-first-order-laws-and-contracts.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md)

> Acceptance covers the integrated delivery target and its connected cases.
> The existing compiler foundation is recorded in the audit. The additional
> Stage-0 capabilities await implementation.

## Question

What would qualify the Rust compiler and its tools to check, test, and build
Ash programs through the CLI and an existing agent harness?

## Purpose and scope

Stage-0 prepares Ash and its specification for designing Stage-1.
Propositions, laws, and contracts let authors state compiler invariants.
Property tests help find counterexamples, and the hole workflow helps authors
write and check implementations. Deliver these as general Ash capabilities,
with their behavior specified and demonstrated on Stage-0 programs.

Stage-0 has its own acceptance criteria. Stage-1 planning will use the
qualified language and tools to design the subsequent compiler and choose its
workload and handoff.

## Audit of the plan

[DN-0072](DN-0072-stage-0-native-executable-requirements.md) describes the
original native-executable objective. The standalone backend now has an accepted
target and retained parity evidence. This note uses **late Stage-0** for the
additional readiness milestone proposed in the plan.
[AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) ·
[DN-0077](DN-0077-standalone-llvm-core-parity.md#parity-target)

| Plan item | Finding | Design owner |
| --- | --- | --- |
| Trace and Dimension procedures | Main already defines normalization, restricted inference, closure, index-free interface and effect keys, and work charging. Reuse these judgments for types. Logical propositions about programs need a separate judgment. [Specification](../../spec/static-semantics.md#algebraic-indices) | [DN-0081](DN-0081-stage-0-laws-and-contracts.md) |
| Polymorphic laws, interface obligations, and function contracts | These are proposed semantics. Runtime purity alone leaves divergence and failure open. A law declaration needs a separate derivation or an explicit premise. Provenance must survive erasure and reach program admission. [DN-0059](DN-0059-compositional-contracts-and-evidence.md#propositions-laws-and-their-justification) | [DN-0081](DN-0081-stage-0-laws-and-contracts.md) |
| Typed hole inspection and candidate checking | Main already checks named source holes, reviews choices, and replays fills through producer verification. A separate inspection operation, structured snapshots, relevance projection, and a deterministic batch contract are the additions. [Specification](../../spec/elaboration.md#checked-source-hole-lowering) · [Tool guide](../tools/ash.md#source-hole-synthesis) | [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md) |
| Four MCP tools and existing clients | The adapter can use the hole services and ordinary linked Core execution. Static checks avoid target execution. Running a test is a separate operation with explicit inputs and authority. Each client needs compatibility evidence. [DN-0046](DN-0046-agent-semantic-exploration-and-feedback.md#shared-compiler-services) | [DN-0083](DN-0083-stdio-compiler-harness.md) |
| Executable qualification | Compare the Rust compiler's Core and standalone ELF lanes. Use the historical Mini-Ash corpus for smoke tests and current fixtures for modern language boundaries. [DN-0016](DN-0016-first-mini-ash-corpus.md) · [DN-0077](DN-0077-standalone-llvm-core-parity.md#evidence-required) | [DN-0084](DN-0084-stage-0-bootstrap-qualification.md) |

## Constraints

- Preserve the current parser, resolver, checker, publication, and independent
  Core admission boundaries. An unfinished skeleton can report a reached typed
  hole. A complete program alone can provide an executable test entry.
- Keep generators outside the trusted checker. They supply ordinary candidate
  expressions. Compilation, replay, and the qualification suite must work
  without a model, a network service, or a particular client.
- Qualify the Rust compiler on its supported target with the Stage-0 fixtures,
  their library modules, and explicit native providers. Record the graph and
  inputs for each fixture so the evidence can be reproduced.

## Delivery target

Accept late Stage-0 as one integrated deliverable. Every capability in this
table and every connected acceptance case is required. Individual checks
record evidence toward that acceptance. Implementation order and internal
checkpoints can be chosen during delivery.

| Capability | Required end state |
| --- | --- |
| Propositions, laws, and contracts | Authors can define explicit first-order `forall` laws with type, value, and total operation parameters. Laws can constrain implementations of interfaces and apply to the exact selected evidence. Global and operational functions can declare checked preconditions and normal-return postconditions. The Rust compiler checks proof obligations with bounded local equality and integer arithmetic. [DN-0081](DN-0081-stage-0-laws-and-contracts.md) |
| Explicit trust | A proof, a derivation that uses named assumptions, an explicitly assumed obligation, and an open obligation have distinct outcomes. Checked contract facts and assumption provenance survive verified reuse and transitive imports. Strict program admission rejects assumptions before execution, cached test-result reuse, or native emission. [DN-0081](DN-0081-stage-0-laws-and-contracts.md#assumptions-and-publication) |
| Typed hole inspection and checking | A client can inspect a reached hole in a named revision and see its expected type, row, relevant bindings, Scope and use obligations, active premises, and contract goals. Bounded concurrent trials check ordinary expression snippets in the enclosing compiler context. The first accepted candidate is deterministic in input order. Replay binds the result to the revision and other selections and crosses ordinary publication and Core validation. [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md) |
| Compiler harness | The CLI and stdio MCP service share the compiler checks. An existing client completes skeleton checking, inspection, candidate checking, and explicit test execution. Static requests perform compile-time checking. Target execution starts on an explicit test request. Every advertised client is exercised through that workflow. [DN-0083](DN-0083-stdio-compiler-harness.md#service-and-transport) |
| On-demand property testing | A test checks an executable instance of a law or contract on the actual inputs and results. Generated cases reach a validated Stage-0 entry through the documented test input contract. A run draws a random seed by default, records it before execution, and supports seeded replay and concrete counterexample replay. Cached results require matching executable inputs, generator, seed, limits, and admission policy. [DN-0083](DN-0083-stdio-compiler-harness.md#property-test-execution-and-replay) |
| Specification and qualification | The specification, implementation, and positive and negative tests agree on the new language behavior. The Rust compiler checks and runs the declared Stage-0 corpus through its ordinary entry paths. Core and standalone ELF agree on the prescribed observations for the same admitted inputs. [DN-0084](DN-0084-stage-0-bootstrap-qualification.md) |

## Evidence and experiments

Drive an ordinary provider and importer through the supported MCP client.
Start from an incomplete skeleton, inspect a hole under the imported split
contract, and submit both a valid candidate and a type-correct candidate that
violates the postcondition. Replay the winner through normal checking and
execute the entry. Change only the selected source or dependency revision
and check that the old selection cannot carry over silently.

Run the same split proposition as a property test. Check a deliberately
wrong, independently well-typed subject to demonstrate a counterexample.
Persist and replay the seed, replay the concrete failing input, and verify
cache invalidation after a provider body changes. Use the same concrete
property cases for Core and standalone ELF. Exercise a transitive assumption
under both policies, including a result cache hit and a warm compiler build.
[Integer split](../../spec/dynamic-semantics.md#managed-construction)

Use the indexed `Plan` fixture to verify residual index equations and
selection replay. Use resource fixtures for row, Scope, and linear use
controls. Include an interface law whose proof uses the selected
implementation and rejects an incorrect instance.
[Indexed source tests](../../tests/algebraic_indices.rs)

## Decisions before implementation

[CP-0045](../proposals/CP-0045-first-order-laws-and-contracts.md) specifies
the accepted language change. [AD-0021][hole-contract] and
[AD-0022][test-contract] record the accepted inspection, replay, and test
decisions. Use these contracts and the connected cases to define the
authorized delivery work.

Leave representation and implementation order to delivery where they
preserve the agreed behavior. Examples include storing or reconstructing a
checking context, assigning work to candidate workers, and laying out the
result cache. Deliver each accepted language change with its normative
specification update, implementation, and positive and negative tests.
[Documentation policy][documentation] ·
[Connected delivery planning](../project/agent-workflow.md#connected-delivery-planning)

## Exclusions

SMT integration, Djinn/LJT-style proof search, local-model orchestration,
runtime predicate checks, optimization from user laws, and further backends
are outside the Stage-0 scope.

[documentation]: ../project/documentation.md#ash-language-and-tool-documentation
[hole-contract]: ../decisions/AD-0021-revision-bound-compiler-services.md
[test-contract]: ../decisions/AD-0022-on-demand-property-testing.md

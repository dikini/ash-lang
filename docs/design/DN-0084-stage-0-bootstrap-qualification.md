# DN-0084: Stage-0 qualification

- ID: `DN-0084`
- Status: exploring
- Related: [DN-0072](DN-0072-stage-0-native-executable-requirements.md),
  [DN-0077](DN-0077-standalone-llvm-core-parity.md),
  [DN-0080](DN-0080-late-stage-0-readiness.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md)

> This note records an exploratory design.

The integrated delivery retained the Core and standalone ELF qualification
on `main` at `f95540a2`.
[Main qualification](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification)

## Question

What evidence qualifies the Stage-0 language, specification, and tools to
check, test, and build Ash programs on the supported target?

## Context

Main has Core execution and a standalone LLVM backend on x86-64 GNU.
Existing qualification compares independently validated Pure and Effect Core
with linked executables and accounts for native completion and resource
failures. Source-backed module roots, verified summaries, and separate
eligible native objects already have compiler handoffs. Use those paths for
the Stage-0 fixtures and their library dependencies.
[DN-0077](DN-0077-standalone-llvm-core-parity.md#evidence-required) ·
[AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md)

## Constraints

- Record the Rust compiler revision, target, toolchain, and exact fixture
  inputs, including library modules, roots, flags, and explicit foreign
  providers. Qualify runtime dependencies and link inputs against the
  standalone contract.
- Run the qualification suite locally through the Stage-0 CLI. Use authored
  source with synthesis disabled and checked selection manifests with recorded
  replay inputs where each applies. Qualify the stdio workflow through one
  existing client.
- State the assumption policy used by every lane. Record the transitive
  inventory when qualified compilation permits assumptions. A claim of
  compilation without explicit assumptions requires a successful
  `--deny-assumed` run when that policy is available.
  [DN-0081](DN-0081-stage-0-laws-and-contracts.md#assumptions-and-publication)

## Candidate directions

### Stage-0 execution lanes

Use the same manifest of cases and expected observations across lanes.
Keep producer and executor identities in each receipt.

| Lane | Compiler for the test program | Execution |
| --- | --- | --- |
| Stage-0 Core | Rust compiler at the recorded revision | Independently validated Core in the interpreter |
| Stage-0 ELF | Same compiler revision and inputs | Standalone executable on the qualified target |

Use the existing parity evidence to compare source acceptance, native lowering
and executable behavior. Extend it with the cases added by the late Stage-0
work. Keep any later bootstrap comparison tied to the same recorded inputs
and observations.

### Corpus and observations

Treat `V-001` through `V-008` as historical smoke cases for precedence,
function definitions, shadowing, closure capture, calls, Unit, Boolean
equality and entry execution. Reuse their intent with current source
fixtures. Preserve original sources as historical evidence, including
cases whose presentation or grammar has changed.
[Mini-Ash cases](mini-ash/first-stratum/programs.md)

Use the current corpus and focused tests to cover the source and library
profile advertised for Stage-0.

| Boundary | Qualification evidence |
| --- | --- |
| Static and module | Kind/row checking, nominal identity and local escape, Trace and Dimension, index-free keys, interface evidence, value use, lexical support, Scope phases and selected hole replay. Exercise positive, negative, cold and warm cases. [Effect rows](../../tests/effect_rows.rs) · [Algebraic indices](../../tests/algebraic_indices.rs) · [CLI and hole cases](../../tests/module_cli.rs) |
| Linking and execution | Independently validated Core, managed construction and failure, control and native completion, scalar ABI and FFI admission. Compare required call/release order, terminal diagnostic, result publication and exit status where applicable. [Valid corpus](../../tests/corpus.rs) · [Standalone program tests](../../tests/program_build_standalone.rs) · [Scope runtime tests](../../tests/region_scope_runtime.rs) |
| Contracts and the agent workflow | Verify the contract rules and run the provider/importer fixture with checked, rejected and assumed candidates. Use the same selection and expected outcome in the offline comparison runner and through the stdio workflow. [Callable contracts](../../spec/static-semantics.md#callable-contracts) · [DN-0080](DN-0080-late-stage-0-readiness.md#evidence-and-experiments) |
| Property testing | Run the integer-split property on demand with a recorded random seed. Replay that batch and a saved counterexample. Compare the same concrete cases in both execution lanes. [DN-0081](DN-0081-stage-0-laws-and-contracts.md#property-tests) |

Normalize observable program comparisons only where the observation contract
allows it. Compare result values and printed types, stable diagnostic codes and
causal origins, failure stages, and required effects or native events. Keep
platform or tooling failures attributable to their phase. Compare supported
admissions and rejections before attempting execution. The interpreter-backed
`run_spec_test` can run fixtures and prepared property tests without LLVM.
For fixtures that require an explicit native provider, the offline runner
passes the provider to the ordinary `ash build` command and runs the
resulting executables. It owns paired builds, ELF runs, the link audit, and
the receipts. Draw a new seed for exploratory property runs. For a differential
comparison, share a pinned generator and recorded seed or a concrete input
manifest across lanes so each lane receives the same cases.
[Property test replay](DN-0083-stdio-compiler-harness.md#property-test-execution-and-replay)

## Evidence and experiments

Start with the existing parity suite and focused Stage-0 tests. Add a runner
only where it can reuse those checks and preserve per-lane observations.
Exercise a deliberate output mismatch, an expected rejection, and a missing
toolchain input to confirm that the runner attributes failures accurately.
Retain the case manifest, observation contract, and receipts.

Qualify late Stage-0 as one deliverable against every capability and connected
acceptance case in the delivery target. Check the normative rules with positive
and negative fixtures against the Rust implementation, and retain the evidence
for both execution lanes and the actual client workflow.
[Delivery target](DN-0080-late-stage-0-readiness.md#delivery-target)

Stage-1 design can use the qualified specification, compiler, and tools as
inputs. Its compiler workload, host dependencies, artifact handoff, and
bootstrap comparisons belong to the Stage-1 design.

## Open questions

- Which existing tests give enough coverage of the advertised Stage-0 profile?
- Which new Stage-0 cases need shared observations across Core and ELF?

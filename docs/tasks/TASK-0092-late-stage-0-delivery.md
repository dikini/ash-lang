# TASK-0092: Late Stage-0 delivery

- ID: `TASK-0092`
- Status: complete
- Related: [CP-0045 (history)](https://github.com/dikini/ash-lang/blob/358faa59803e24b349c398a7e4212dc94df5cf01/docs/proposals/CP-0045-first-order-laws-and-contracts.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md),
  [DN-0080](../design/DN-0080-late-stage-0-readiness.md),
  [DN-0084](../design/DN-0084-stage-0-bootstrap-qualification.md)

> This task organizes the authorized integrated delivery. It does not define
> Ash semantics.

## Dependencies

The delivery started at `a73a327a4c038ad23987b798ca752f57bc86a660`.
The following implementation pins identify the governing artifacts in
the qualified delivery commit `358faa59803e24b349c398a7e4212dc94df5cf01`.

| Governing input | SHA-256 for implementation |
| --- | --- |
| CP-0045 | `88eafb544d82f8106bf44bfc8b8062cfe60b04b2f1fc18a7afbd4d59a8a88c19` |
| AD-0021 | `49f18cb2dc91f33fe7da018e241f9bdd269e6f212451b6731f5cdd2f3bd75b36` |
| AD-0022 | `998bfcc84020aea090862c50fac63f96f6df7da63e8434206334b0092abfebc6` |
| DN-0080 | `102e28874b707b65f9a78a0ea8af058b7b16810a3a908adac896398479b90032` |
| DN-0084 | `e4fd26241c808ba9b469e7537e024878d3ff4ef75fd0121b37082f25a6b6c1d4` |

## Work

Follow the split provider and importer from source through a real MCP client,
candidate replay, verified producer admission, and execution. Compare the
same typed inputs in Core and standalone ELF. The developer publishes
implementation and focused evidence in the shared candidate. The reviewer
checks the boundary agreements and frozen delivery independently. The
orchestrator owns the integrated acceptance and branch verification.

| Producer and consumer | Agreement and connected check |
| --- | --- |
| Ordinary resolution and body checking → contract checker → module publication | Read resolved definitions, type and evidence identities, and normal-return facts from the exact selected body. Pending guarantees cannot justify themselves. Open goals stop publication. The split fill and selected-interface cases cross this path. |
| Verified source producer and private cache → importer and entry admission | Publish public semantic facts and the complete assumption inventory with authenticated source and Core correspondence. Only semantic dependencies invalidate importer checking. Current graph admission observes private assumptions even on a warm build. Check a transitive assumption under both policies. |
| Enclosing checker → revision services → CLI and stdio adapter | Capture reached hole obligations and confirmed checking results. Pin graph inputs, modes and sibling choices. Trials isolate substitutions and reports; ordered completion determines selection. Exact replay repeats ordinary checking and Core admission. Exercise stale sources and selections via the split client flow and replay Plan and resource cases. |
| Checked proposition and verified graph → explicit runner → result cache and comparison lanes | Prepare a typed and independently validated entry, then execute with explicit limits and fresh state. Persist the actual seed before execution. Verify executable fingerprint and current policy before serving a hit. Exercise the faulty subject, provider-body edit, strict cached admission and concrete replay in the prescribed lanes. |

The first coherent slice is the split provider and importer with a successful
ordinary selected fill, a rejected type-correct fill, and a checked entry.
Use it to check the producer and consumer interfaces before expanding the
proof, service, runner and qualification coverage.

## Progress

The independent boundary review confirmed the production path. Dependent
source checks, graph admission and executable test reuse require distinct
identities. Each candidate must finish contract checking before selection.
Revision reads use captured bytes for discovery and checking.

The split fixture passed ordinary source selection and replay in the
focused module CLI tests. MCP Inspector `mcpdo` 2.18.0 negotiated MCP
`2025-11-25` and drove the split skeleton, inspected contract, ordered
candidate checks, exact replay, and explicit fixture execution. The
valid selection returned `257 : Int` through the same fixture request
from both the real client and CLI during the working-tree probes.

The connected client probe retained seed `9f26531f2a76e85b`, input
`11034` and shrunk input `1`. Seeded and concrete replay reproduced
the counterexample. Editing the private provider body made the prior
selection stale and prevented result reuse. Strict policy rejected the
private transitive assumption after an allowing-policy result cache hit.
Separate probes matched the selected split cases in Core and standalone
ELF, and exercised Plan, row, linear-use, and Scope through the client.

The focused and connected Scope cases expose retained support, phase,
fresh apartness and residual linear use on the checked paths. The actual
linked fixture replays the linear finisher and returns 21 through both
the Core evaluator host and standalone executable. Each lane uses the
explicit provider compiled from the recorded C inputs.

The independent review found remaining gaps in executable law properties,
imported law premises and prerequisite evidence, and dependent checker reuse
on a body-only change. The connected split case exercises private-body
invalidation of executable results. That result is separate from importer
check reuse.

Later checks cover executable properties of a selected concrete method
through its ordinary checked wrapper, qualified imported laws and their
verified private helpers, and same-process importer reuse across a
private provider edit. Fresh and cached admission use the current
assumption inventory. The client also checked an assumption-dependent fill
under both policies. Core and standalone ELF agreed on the recorded split
boundaries, the successful seeded batch and both retained failing inputs.

Later focused checks bind implementation assumptions to the ordinary checked
method signatures, expand explicit law references across verified imports,
and retain ground abstract law dependencies through conditioned callable
postconditions. The schema check preserves a private defining template
through a public re-export diamond. Hole inspection can show a pending
imported precondition and checked active assumptions at a terminal `Unit`
hole in the supported source profile.

The paired working-tree probe compares the assumption-dependent fill and
the distinct transitive assumption under both policies. It also compares
the exact selected-law property and the split observations from the typed
case entry through both execution lanes. Link evidence comes from the
ordinary build's text reports.

A direct imported monomorphic method can be selected in a named proof or
an executable law instance. Test preparation checks every generated method
call against the original checked selection, including selections through
renamed imports and mixed implementation selectors. The client now names
`P.combine` directly in the connected property. Focused tests cover two
different methods, two names for the same method, and public nominal types.

A dependent implementation law can carry the exact selected prerequisite
condition through publication to a caller. The focused case records the
single assumption used by that law. A separate direct call proves the
actual returned value using the checked prerequisite body. Named proofs
and executable properties preserve both selected identities. The
property regression observes the actual counterexample after changing
the prerequisite, and verifies stale replay and strict refusal. Total
logical matches use the ordinary coverage query and can execute in
generated property entries.

The clean checkpoint `6c65dd440510428a0d4500f75d602434dcb276f1` passed
all seven fresh workspace stages and the real client and paired execution
workflow. The final candidate repeated those checks with the direct
selected-method path.

## Acceptance evidence

### Main qualification

Late Stage-0 passed the integrated [DN-0080 delivery target](../design/DN-0080-late-stage-0-readiness.md#delivery-target)
on `main` at `f95540a226cebb86c7d02738969c373e75b765fd`. All seven workspace
stages passed without reusing stage results. The workspace test log reports
3,893 passed, 0 failed, and 82 ignored. The qualification ran the focused
native and paired cases separately.

| Capability | Verified observations |
| --- | --- |
| Propositions, laws, and contracts | The Inspector exposed the imported split contract at the hole, rejected a type-correct bad fill, and replayed the accepted fill to `257 : Int` through ordinary checking and independent Core validation. The selected-interface case verified the law against the exact selected implementation and rejected the wrong instance. |
| Explicit trust | A private transitive assumption and an assumption-dependent fill were exercised under allowing and strict policies. Warm checking and an existing allowing-policy result did not bypass strict admission. Paired checks covered execution and native emission. |
| Typed hole inspection and checking | Contract goals, residual `Plan` index equations, row, Scope, and remaining linear uses were inspected. Ordered candidate checks and exact replay ran through ordinary checking. A stale selection was rejected. |
| Compiler harness | MCP Inspector 2.18.0 completed skeleton checking, inspection, candidate checking, replay, and explicit test execution against the same CLI services. The client also checked that an incomplete entry could not execute. |
| On-demand tests | The split proposition passed with its checked subject and found a counterexample with a separately well-typed faulty subject. The client exercised fresh seed persistence, seeded replay, concrete replay, a cache hit, and invalidation after a provider-body edit. The paired property run included the failing inputs `11034` and `1`. |
| Specification and qualification | The full workspace gate and focused corpus, continuation, scalar ABI, and native-provider checks passed. The paired workflow recorded 43 successful checks of expected outcomes, and the property lane compared 17 concrete observations in Core and standalone ELF. |

The paired report pins the clean `main` commit and the Inspector report hash.
Receipt paths below are relative to the repository root.

| Receipt | SHA-256 |
| --- | --- |
| `target/verification/run-1796576580194756224-28.json` | `1b82fb7faae4593cc830bcd618069835e246d4d5adc7d96aa9d61e6e5e3336d3` |
| `target/stage0-qualification/main-f95540a2/client/result.json` | `3cf2a00db7c089dd2e92ee943f1a5ff31be0c0278e6979d518d4f0e62957c8b4` |
| `target/stage0-qualification/main-f95540a2/paired/result.json` | `59b750ad6a52f71c0a1460a5e75eb8d4e986075933476bd248e645fceac06b3c` |
| `target/stage0-qualification/main-f95540a2/property-links.json` | `8d8d4d45d3569e5a3bc34afc4b2143638c6c3bbbd3696306e2d1447bb3040dc7` |
| `target/stage0-qualification/main-f95540a2/scalar/result.json` | `1d59e999132c7a9106af40ef14e5bb12c8b11e457eccdac8820158ed2aa402e4` |

### Reviewed delivery candidate

The qualified delivery commit `358faa59803e24b349c398a7e4212dc94df5cf01`
passed all seven fresh workspace stages. The gate receipt is
`target/verification/run-1796574244178865107-27.json` with SHA-256
`41ba4e10f051567e6c2cd4704f01e5dc04aa3b298b84b6d6df42cfe53bb31d78`.
Independent review matched the workspace inputs, real-client transcript,
paired observations, and link reports to that commit.

MCP Inspector 2.18.0 rejected the type-correct bad split fill and replayed
the valid fill to `257 : Int`. The client exercised stale selections,
provider-body invalidation, and Allow and strict admission after warm
reuse. Core and standalone ELF agreed on 17 typed property observations,
including the selected interface law and the two faulty split inputs
`11034` and `1`. The paired cases also cover Plan, rows, Scope, and linear
use. The corpus, continuation, scalar ABI, and native-provider checks
passed. The receipts are under `target/stage0-qualification/final-358faa59/`.

## Discoveries

The independent reviewer returned recursive logical values and residual
property-oracle quantifiers to the governing artifacts. The delivery
required checked finiteness at crossings into the logic and limited case
substitution to leading universal binders. CP-0045 and AD-0022 were updated
and repinned. [DN-0081](../design/DN-0081-stage-0-laws-and-contracts.md#delivery-findings)

The delivery authorization also retains independent source-free Core as a
runtime-only input. Strict and proof-bearing admission require authenticated
producer provenance. CP-0045 recorded that boundary and the stripped
artifact regression.

The first client property probe reached the parser depth limit in a
generated oracle. A shallower generated entry reached ordinary contract
checking, which exposed the need to check the guard against the exact
selected subject and resolved argument at the generated call.

### Known compiler bug at the 256 KiB worker limit (resolved)

The compiler previously aborted during source checking when a 256 KiB debug
worker expanded this ordinary Prelude expression:

```ash
main : Unit -> Int
main () = 1 + 41
```

Isolated the phase frames in `compile_graph_with_report`, `check_module_attempt`,
and `project_expression_with_escape_reads` (`#[inline(never)]` `isolated_frame`
boundaries + boxed `ResolvedModule`), restoring `ADDITION_TEST_WORKER_LIMIT` to
`256 * 1024` for `minimal_prelude_addition_fits_256_kib_worker`,
`small_recursive_group_compiles_with_direct_and_prelude_addition`, and
`deep_recursive_group_and_call_chain_use_explicit_work_stacks`.

## Verification

Use the CP-0045 required evidence, AD-0021 and AD-0022 verification sections,
DN-0080 capability and connected-case lists, and DN-0084 corpus and lane
observations. The sole full-gate checkpoint is the integrated candidate.
The developer runs the focused checks and `cargo xtask verify` on pinned
inputs. The reviewer checks receipts, source and tool documentation, and
coverage. Keep every acceptance criterion open until its scope passes on
the retained candidate.

The split client probe accepts the pinned compiler and MCP Inspector
`mcpdo` 2.18.0. It writes the exact fixture sources and requests, tool
responses, command paths and seed receipts to a new directory. Match the
compiler to the source-checking receipt used for the run.

```sh
python3 tests/qualification/stage0_client.py \
  --ash target/debug/ash \
  --mcpdo /absolute/path/to/mcpdo \
  --evidence target/stage0-qualification/split-client
```

Run the paired CLI observations against that client receipt and the same
compiler build. The runner checks the source hashes, preserves the selected
expressions and source offsets in its local fixture copies, and compares
ordinary Core execution with a standalone build. It also checks the
private transitive assumption under both policies with a warm cache.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 tests/qualification/stage0_paired.py \
  --ash target/debug/ash \
  --client-evidence target/stage0-qualification/split-client \
  --evidence target/stage0-qualification/split-paired
```

The paired run also rechecks the client's Scope finisher selection, builds
both lanes with the explicit native provider, and records each host's
ordinary result display. Its split-property manifest carries the client's
boundary cases, failing typed cases, seed, selected expression, source
hashes and admission policy. Use it with the ignored LLVM qualification test.

```sh
ASH_STAGE0_PROPERTY_MANIFEST="$PWD/target/stage0-qualification/split-paired/split-property-inputs.json" \
  cargo test --locked -j1 --all-features --lib \
  driver::spec_property_entry::tests::split_property_uses_the_same_concrete_cases_in_core_and_standalone_elf \
  -- --ignored --exact --nocapture
```

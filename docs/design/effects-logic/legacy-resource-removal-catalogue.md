# Wholesale legacy resource removal catalogue

This informative record belongs to
[TASK-0065](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md).
The [archived removal plan](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans)
and [CP-0032](../../proposals/CP-0032-row-indexed-handler-contexts.md#foundation-acceptance-and-wholesale-removal-checkpoint)
record the delivery and transition. The specification defines current Ash.

The tables below describe the inspected legacy baseline at
`23cd784809422f1551ddeb91e1b4f564dc6b7dbc`, not a retained API contract.
Historical links preserve removed rules and experiments for design comparison.
The [accepted checkpoint](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#retained-integration-and-acceptance-2026-11-21)
removed these facilities, dedicated test machinery and resource-dependent
libraries. The checkpoint retained ordinary qualified values, Scope,
interfaces, managed construction, exact native primitives and authenticated
compiler macros.

## Public facilities to retire

| Facility and authority reference | Source and producer | Consumer/disposition to account for |
| --- | --- | --- |
| Integer cells, [scoped-cell rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cells-and-resource-dependencies) | `@builtin.cell`, `resource cell<R>`, generated Handle/Provider/Ops/read/write in [module source](../../../src/module.rs) and [resolution](../../../src/resolve.rs) | Remove defining identities, acquisition/evidence creation, cell lowering/interpreter and dedicated dependency/completion paths. Do not migrate this API to another builtin merely to preserve it. |
| Generic cells, [generic-cell foundation](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#generic-cell-foundation) | `@builtin.generic_cell`, named Cell<R,T> acquisition and sealed provider/effect | Remove the generic family too; it is not the replacement destination for integer cells in this instruction. Catalogue ordinary applications and test guarantees separately from identity-specific behavior. |
| Former regions and selected construction, [historical region rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#lexical-regions-and-construction-dependencies) | Retired `region`, allocation `using` and `@builtin.regions` facade; private Region carriers remain deletion targets. | [Managed construction](../../../spec/static-semantics.md#managed-construction-and-dependencies) removes Source provider selection and ordinary allocation requirements. Remaining internal Region forms are later deletion work, without a replacement resource builtin. |
| Scoped retained control, [Store rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-retained-control) | `@builtin.retained_control`, Store/Key/Drive/Probe, retain/advance and handler-Store association | Remove the compiler-owned storage/key/continuation-ownership API and its exact identities, admission and restoration paths. Ordinary explicit coroutine state supplies evidence for selected examples, not a mandatory replacement Store API. |
| Pinned worker resources, [network rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#pinned-worker-networks) | `@builtin.network`, resource `Pair<N>`, Worker/Registration and sealed IO/Join | Remove resource-owned worker admission/interpreters and high-level builtin API. Do not infer concurrent replay or a replacement worker runtime from sequential coroutine tests. |
| Scoped cleanup, [cleanup rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cleanup-actions) | `cleanup` syntax, callback owner and generated cleanup lowering | Remove the language-owned completion form with its consumers. Name which outcomes and guarantees are retired or retained through ordinary typing; do not silently keep a hidden cleanup builtin or require all abnormal-outcome features before deleting an obsolete API. |

The earlier [CP-0031](https://github.com/dikini/ash-lang/blob/a06ef8423fe338b11f9f7513289649282e86b098/docs/proposals/CP-0031-remove-legacy-integer-cell.md)
proposed migrating integer cells to generic cells. The accepted wholesale
removal superseded that migration. The proposal preserves earlier consumer
evidence.

## Crossed compiler boundaries

The main paths are concrete consumers rather than a filename-based deletion
list. General identifiers, bounds and work accounting with similar names remain
until their actual dependencies are resolved.

| Boundary | Inspected producer/consumer | Required disposition |
| --- | --- | --- |
| Syntax and resolution | [grammar](../../../src/parser/grammar.rs), [syntax projection](../../../src/parser/project.rs), [surface](../../../src/surface.rs), [resolve](../../../src/resolve.rs), builtin namespaces/image module roles in [module](../../../src/module.rs) | Remove acquisition/control grammar, generated declarations, defining-identity authentication and resource-only provenance. Keep ordinary scopes, nominal types, interfaces and imports, including the shared work/depth budgets in [syntax accounting](../../../src/syntax_resource.rs). |
| Types, evidence and summaries | [resolved registry](../../../src/resolved.rs), ResourceAcquisition/StoreApi/NetworkApi/RegionApi and resource-owned method evidence in [Core dialect](../../../src/core/dialect.rs) | Remove resource-only fact producers and consumers together, including opaque import/image records. General q, support, Names, lexical Scope and ordinary evidence remain part of the new foundation. |
| Core operations | [EffectOperation](../../../src/core/effect.rs): Resource, Store, Network, Cleanup, Continue, RetainedRoot, Retain and Region families | Delete legacy variants/builders and their metadata, child order and effect equations with all consumers. Request/Handler/Resume/Discard/Registration are coupled effect-control retirement decisions, not automatically covered by a cell rename. NativeInterpret is a general FFI consumer, not a resource name to erase mechanically. |
| Construction/storage | [region Core](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/src/core/region.rs): RegionAllocate, RegionValueRequest, RegionBuffer, RegionTuple and RegionClosure | At the original baseline, ordinary values used these records and a generated Host handler. The managed slice replaces ordinary construction with common nodes and actual prepared backing. Delete remaining Region records, validators, transforms, images and runtime consumers in the later removal step; retain no compatibility provider API. |
| Static checking | [elaboration](../../../src/elaborate.rs), [cleanup rows](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/src/elaborate/cleanup_rows.rs), [Core capture](../../../src/core/capture.rs), [capture control](../../../src/core/capture/control.rs), [independent validation](../../../src/core/validate.rs) | Retire resource/control-specific analyses and summaries with explicit guarantee dispositions. Preserve ordinary typing, exact rows, FFI authenticity, q/support/Names and phase/frame checks used by retained programs. |
| Transforms and private images | [transforms](../../../src/core/transform.rs), [image codec](../../../src/build/image.rs), Core relocation/catalogue inventories | Remove wire records, relocations and replay/reconstruction paths for deleted forms. Refresh image identity and rejection tests; an old image is not an authorization to execute a removed facility. Preserve the AD-0013 trust boundary for retained native programs. |
| Runtime | [machine](../../../src/eval/machine.rs), [region execution](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/src/eval/region.rs), [values](../../../src/eval/value.rs), executable metadata in [driver](../../../src/driver.rs) | Remove resource activation records, special interpreter frames, retained slots, worker ownership and close/restore dispatch tied to retired forms. Keep ordinary closure environments, actual allocation needed by retained values, and general checked foreign invocation. |
| Documentation and tools | Current syntax/name/static/dynamic/elaboration specs, diagnostics, compiler work reports, corpus and architecture inventories | Update implemented truth with deletion, including diagnostics and removed import spellings. Do not keep obsolete behavior current because a test or historical design describes it. |

## Retained concepts and evidence

The [facts catalogue](../effects-resources/first-slice-facts-and-obligations.md)
and [implementation map](../effects-resources/first-slice-catalogue-and-map.md)
index the original obligations and observations. They do not require feature
parity with removed facilities. Dedicated cleanup, Store, worker, hook, handler
and allocator-provider tests leave with their implementation. There is no
legacy fixture-rehabilitation target or per-test accounting requirement.

Retained ordinary construction, captures, nominal identities, native ABI,
Bytes backing, explicit release, generic evidence and macro hygiene keep their
existing distinct observations. Resource-free network data and codec remain;
legacy scheduling and network protocol libraries are removed. Ordinary
[coroutine fixtures](../../../tests/fixtures/generic-capture/) exercise explicit
continuation protocols independently of Store and implicit stack capture.

The historical scheduling corpus remains useful comparison evidence: its
[coroutine](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/tests/fixtures/scheduling/coroutine.ash)
returns `(42,123456)` and its
[cooperative queue](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/tests/fixtures/scheduling/cooperative.ash)
records `123142567`. These results do not establish native lifetime validity,
concurrent replay, or permission to retain the old runtime.

The surviving primitive boundary is synchronous `Request` plus exact lexical
`NativeInterpret`. Compiler Syntax uses canonical typed operation inventory
and invocation-owned host state; runtime and image admission reject host
operations. Runtime linking uses checked initializer/evidence dependencies to
exclude unused compile-time definitions without weakening that phase boundary.
Review these retained interfaces and elimination of executable legacy ingress;
use the final coherent checkpoint for regression observations, not as a proof
of type-system or runtime soundness.

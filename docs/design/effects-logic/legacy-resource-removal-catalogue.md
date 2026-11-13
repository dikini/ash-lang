# Wholesale legacy resource removal catalogue

This is preparation for the user's wholesale-removal instruction, linked from
[TASK-0065](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md)
and the [generic-capture plan](../../tasks/generic-capture-and-coroutines-plan.md).
It records current consumers and deletion boundaries; it does not remove them,
define replacement semantics or authorize retaining a successor built-in API.
Current language authority remains [the specification](../../../spec/README.md).

The inspection baseline is main/checked-in HEAD
`23cd784809422f1551ddeb91e1b4f564dc6b7dbc`, with the locally accepted ordinary
control work still uncommitted. Reconstruct exact live consumers before deletion.
The new coroutine corpus is independent of these legacy facilities.

## Public facilities to retire

| Facility and current authority | Source and producer | Consumer/disposition to account for |
| --- | --- | --- |
| Integer cells, [scoped-cell rules](../../../spec/static-semantics.md#scoped-cells-and-resource-dependencies) | `@builtin.cell`, `resource cell<R>`, generated Handle/Provider/Ops/read/write in [module source](../../../src/module.rs) and [resolution](../../../src/resolve.rs) | Remove defining identities, acquisition/evidence creation, cell lowering/interpreter and dedicated dependency/completion paths. Do not migrate this API to another builtin merely to preserve it. |
| Generic cells, [generic-cell foundation](../../../spec/static-semantics.md#generic-cell-foundation) | `@builtin.generic_cell`, named Cell<R,T> acquisition and sealed provider/effect | Remove the generic family too; it is not the replacement destination for integer cells in this instruction. Catalogue ordinary applications and test guarantees separately from identity-specific behavior. |
| Regions and selected construction, [region rules](../../../spec/static-semantics.md#lexical-regions-and-construction-dependencies) | `region`, `using`, `@builtin.regions` facade and private `@builtin.region_service`; [region elaboration](../../../src/elaborate/region.rs) | Retire public acquisition/selection/provider authority. Separately decide how ordinary value construction obtains real storage after the language facility is gone; current default Host lowering shares these internals. |
| Scoped retained control, [Store rules](../../../spec/static-semantics.md#scoped-retained-control) | `@builtin.retained_control`, Store/Key/Drive/Probe, retain/advance and handler-Store association | Remove the compiler-owned storage/key/continuation-ownership API and its exact identities, admission and restoration paths. Ordinary explicit coroutine state supplies evidence for selected examples, not a mandatory replacement Store API. |
| Pinned worker resources, [network rules](../../../spec/static-semantics.md#pinned-worker-networks) | `@builtin.network`, resource `Pair<N>`, Worker/Registration and sealed IO/Join | Remove resource-owned worker admission/interpreters and high-level builtin API. Do not infer concurrent replay or a replacement worker runtime from sequential coroutine tests. |
| Scoped cleanup, [cleanup rules](../../../spec/static-semantics.md#scoped-cleanup-actions) | `cleanup` syntax, callback owner and generated cleanup lowering | Remove the language-owned completion form with its consumers. Name which outcomes and guarantees are retired or retained through ordinary typing; do not silently keep a hidden cleanup builtin or require all abnormal-outcome features before deleting an obsolete API. |

The earlier [CP-0031](../../proposals/CP-0031-remove-legacy-integer-cell.md)
proposes migrating integer cells to generic cells. It remains proposed and
does not govern this wholesale-removal direction. Its useful consumer evidence
can transfer; its selected replacement destination does not.

## Crossed compiler boundaries

The main paths are concrete consumers rather than a filename-based deletion
list. General identifiers, bounds and work accounting with similar names remain
until their actual dependencies are resolved.

| Boundary | Actual current producer/consumer | Required disposition |
| --- | --- | --- |
| Syntax and resolution | [grammar](../../../src/parser/grammar.rs), [syntax projection](../../../src/parser/project.rs), [surface](../../../src/surface.rs), [resolve](../../../src/resolve.rs), builtin namespaces/image module roles in [module](../../../src/module.rs) | Remove acquisition/control grammar, generated declarations, defining-identity authentication and resource-only provenance. Keep ordinary scopes, nominal types, interfaces and imports, including the shared work/depth budgets in [syntax accounting](../../../src/syntax_resource.rs). |
| Types, evidence and summaries | [resolved registry](../../../src/resolved.rs), ResourceAcquisition/StoreApi/NetworkApi/RegionApi and resource-owned method evidence in [Core dialect](../../../src/core/dialect.rs) | Remove resource-only fact producers and consumers together, including opaque import/image records. General q, support, Names, lexical Scope and ordinary evidence remain part of the new foundation. |
| Core operations | [EffectOperation](../../../src/core/effect.rs): Resource, Store, Network, Cleanup, Continue, RetainedRoot, Retain and Region families | Delete legacy variants/builders and their metadata, child order and effect equations with all consumers. Request/Handler/Resume/Discard/Registration are coupled effect-control retirement decisions, not automatically covered by a cell rename. NativeInterpret is a general FFI consumer, not a resource name to erase mechanically. |
| Construction/storage | [region Core](../../../src/core/region.rs): RegionAllocate, RegionValueRequest, RegionBuffer, RegionTuple and RegionClosure | Ordinary tuples, nominals, closures, integers and buffers currently consume this route, including authenticated default Host construction admitted by the new judgment. A separate general allocation/lowering contract is required before removing the shared representation. This does not require a replacement resource builtin. |
| Static checking | [elaboration](../../../src/elaborate.rs), [cleanup rows](../../../src/elaborate/cleanup_rows.rs), [Core capture](../../../src/core/capture.rs), [capture control](../../../src/core/capture/control.rs), [independent validation](../../../src/core/validate.rs) | Retire resource/control-specific analyses and summaries with explicit guarantee dispositions. Preserve ordinary typing, exact rows, FFI authenticity, q/support/Names and phase/frame checks used by retained programs. |
| Transforms and private images | [transforms](../../../src/core/transform.rs), [image codec](../../../src/build/image.rs), Core relocation/catalogue inventories | Remove wire records, relocations and replay/reconstruction paths for deleted forms. Refresh image identity and rejection tests; an old image is not an authorization to execute a removed facility. Preserve the AD-0013 trust boundary for retained native programs. |
| Runtime | [machine](../../../src/eval/machine.rs), [region execution](../../../src/eval/region.rs), [values](../../../src/eval/value.rs), executable metadata in [driver](../../../src/driver.rs) | Remove resource activation records, special interpreter frames, retained slots, worker ownership and close/restore dispatch tied to retired forms. Keep ordinary closure environments, actual allocation needed by retained values, and general checked foreign invocation. |
| Documentation and tools | Current syntax/name/static/dynamic/elaboration specs, diagnostics, compiler work reports, corpus and architecture inventories | Update implemented truth with deletion, including diagnostics and removed import spellings. Do not keep obsolete behavior current because a test or historical design describes it. |

## Reuse and test dispositions

The [facts catalogue](../effects-resources/first-slice-facts-and-obligations.md)
and [implementation map](../effects-resources/first-slice-catalogue-and-map.md)
are informative indexes of guarantees and prior evidence. They do not require
the current mechanisms or automatic feature parity. For each affected test,
record whether it checks a retained general guarantee, a deliberately retired
facility, or an unresolved semantic decision.

The shipped [scheduling module](../../../libraries/scheduling.ash) imports
retained control; [network protocol](../../../libraries/network_protocol.ash)
imports retained control and Network and uses Store, Pair and cleanup. Give
these consumers and their [library documentation](../../../libraries/README.md)
explicit dispositions. Classify the ordinary [network types](../../../libraries/network_types.ash),
[codec](../../../libraries/network_codec.ash) and [codec tests](../../../tests/network_codec.rs)
separately; they do not import the resource APIs.

- [Resource scope tests](../../../tests/resource_scope_typing.rs), [runtime](../../../tests/resource_scope_runtime.rs), [modules](../../../tests/resource_scope_modules.rs) and [Core](../../../tests/resource_scope_core.rs): separate alias/escape/order guarantees from deleted acquisition/provider identities.
- [Region storage](../../../tests/region_native_storage.rs) and [scope runtime](../../../tests/region_scope_runtime.rs): retain actual construction/storage observations where ordinary values still need them; retire region selection cases with the removed feature.
- [Cleanup interactions](../../../tests/cleanup_interactions.rs), [abandonment](../../../tests/cleanup_abandonment.rs) and [partial acquisition](../../../tests/cleanup_partial_acquisition.rs): catalogue exact normal/abnormal outcome and surviving-context observations before removing their machinery.
- [Retained control](../../../tests/retained_control.rs), [pinned network](../../../tests/pinned_network.rs) and [scheduling](../../../tests/scheduling.rs): distinguish explicit-state coroutine evidence from implicit stack retention and physical worker behavior.
- [Synchronous typed hooks](../../../spec/static-semantics.md#synchronous-typed-hooks) expose `hook` and `register`: give their [syntax](../../../tests/hooks_syntax.rs), [typing](../../../tests/hooks_typing.rs), [Core](../../../tests/hooks_core.rs) and [runtime](../../../tests/hooks_runtime.rs) tests explicit dispositions alongside the parallel effect-control retirement decision.
- [Surface macro fixtures](../../../tests/fixtures/surface-macros): region/cleanup macros depend on deleted surface forms. Give those fixtures explicit dispositions while preserving unrelated macro work; this inventory does not authorize changing it now.

Existing coroutine observations are especially useful: scheduling's
[coroutine](../../../tests/fixtures/scheduling/coroutine.ash) returns
`(42,123456)`, [suspended cleanup](../../../tests/fixtures/scheduling/suspended-cleanup.ash)
returns `(42,1234156178)`, and its resume/repeated tests record
`123415678`/`1213145`. The [cooperative queue](../../../tests/fixtures/scheduling/cooperative.ash)
records `123142567`, observing requeueing after other ready work. These are
independent observations to tailor into
ordinary-continuation fixtures, not permission to import legacy Store/cell
authority into the new corpus. The new connected native corpus separately
tests real resource completion.

## Deletion checkpoint to prepare

Prepare one reviewed wholesale semantic delta and a connected removal plan
from this inventory. Resolve shared default construction and coupled effect
control explicitly; trace each removed Core/runtime record to its final
consumer. No replacement built-in resource API is required, and finishing every
possible support/usage/transition extension is not a deletion prerequisite.
Run retained ordinary examples and precise removed-feature refusals through
Source, imports, independent Core, transforms and native/image consumers, then
use the agreed fresh full gate. Main integration remains a separate action.

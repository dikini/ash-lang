# Ordinary sequential continuation control

This is the implementation contract for the 2026-11-13 user-authorized
[CP-0032 slice](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-sequential-continuation-control-slice),
owned by [TASK-0065](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md).
It specializes the [common judgments](common-typing-judgments.md) using the
implemented [qualified capture and authority rules](qualified-capture-and-fresh-authority.md).
It is transition/design authority, not current language truth or a compiler
soundness theorem. The [archived execution plan](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans)
records delivery and verification.

## Selected boundary

Operations take actual service values, ordinary payloads and an explicit
continuation. Continuations are qualified closures or ordinary nominal state
with methods. A call captures no unpassed stack segment. The compiler checks
the same value, call, construction, evidence, support and transition rules for
search code as for other code. Library names have no special authority.

The selected fragment is sequential and checks normally returning paths.
Structural linearity does not establish termination. Native realization remains
an explicit primitive assumption. Rollback, overlapping replay, arbitrary heap
placement, abnormal cleanup and compatibility with old dynamic handler
selection are separate contracts. Legacy builtins remain removal targets.

Keep permissions of code values separate from permissions of arguments.
Fixed-permission ordinary interfaces suffice for the first checkpoint; Scope
parameters can remain generic under their existing formation rules. An
unrestricted Type parameter cannot silently accept a linear receiver. A more
general abstract-receiver API requires a concrete expressivity argument and
explicit permission/support/result contracts before its rules are added.

## Entry, close and successor contracts

For an operation payload P, reply Q and answer A, the schematic ordinary
contract is `operation : (H, P, K) -> A`. H is the actual service. K accepts Q
and returns A; an operation may execute additional work after entry returns.
All these shapes carry their actual permissions, support, requirements and
phase contracts. No hidden answer polymorphism is inserted.

A linear K permits one consuming use on each normally completing path. Its
consuming use may enter, transfer or settle it; promising exactly one body
entry requires an operation contract proving that stronger fact. Affine K
permits structural omission without copying. Reusable K permits sharing and
omission when actual retained fields support them; every entry still checks
live support and its phase preconditions.

Alternative methods `enter(K,q)` and `close(K)` consume one ordinary receiver.
Their dictionary contains method code, not a second copy of K. Two separately
owned closures cannot each capture that same exclusive receiver. A typed
close operation executes or transfers every mandatory field and satisfies its
requirements in the actual surviving service context. Structural omission
performs no completion action.

An owned sequential replay contract has the schematic shape
`replay : (K, Q) -> (K_next, A)`. The method consumes K and constructs its
successor from actual moved fields. Publishing the same receiver type again
requires re-establishing that type's complete invariant. The answer and
successor cannot own the same exclusive authority. An answer may retain
support only while its corresponding backing remains valid. Final settlement
consumes the remaining successor and checks the held outside frame.

The implementation must use ordinary data and checked methods to realize these
contracts. A marker, phantom state or written phase endpoint does not prove
entry, actual completion, authority restoration or backing validity.

The selected native receiver is an opaque linear `Template<S>` containing one
`Ready<S>`, reusable code of shape `(Ready<S>, Bool) -> (Ready<S>, Int)`,
and one saved linear completion action of shape
`Ready<S> -> (Ready<S>, Address)`. Both callables retain `{S}` and require
`Read<S>` with a `Live -> Live` contract. The reusable code captures the first
native View; the saved action captures the second. Start acquires, allocates
and performs a read before yielding this ordinary state. Entry moves Ready
through the reusable code and reconstructs Template with the same saved action.
Close arms and settles that actual action through the existing completion
interface, then releases Ready.

The module publishes `start` with `Unissued -> Live`; fixed `Control<H>` methods
publish entry with `Live -> Live` and close with `Live -> Closed`, retaining their exact
native requirement rows. The implementation adds 100 after the reply-dependent
entry code returns 11 or 20. Two entries therefore yield independent answers
111 and 120, summed to 231. A second fresh activation executes its prefix,
yields state, and closes it after an ordinary search decision selects pruning.
The exact native probe observes generation-labelled prefix/yield/entry/
completion/release order for both activations. It does not establish an
existentially scoped owned-job scheduler.

## Reuse and discriminating examples

The existing examples provide independent baselines, not a proof of all these
contracts. The current CLI reproduced DFS 11, BFS 20, minimax
`((5, 3), (5, 3))`, and seven true minimax checks. A temporary DFS input with
both left leaves changed to Failure reproduced 20; its source was discarded.

| Evidence | Reuse and required extension |
| --- | --- |
| [DFS Amb](../../../tests/fixtures/amb/depth_first.ash) | Preserve the ordinary interface and add forced failure/retry, fixed-permission callbacks and method-suffix observations. |
| [BFS Amb](../../../tests/fixtures/amb/breadth_first.ash) | It stores and enters the same outer continuation twice. Observe queue ordering and pure omission separately from owned close. |
| [Minimax](../../../tests/fixtures/recursion-schemes/minimax.ash) and [checks](../../../tests/fixtures/recursion-schemes/minimax_checks.ash) | Preserve game trees and expected turn scores. Pruning must decide before invoking the delayed child; changing only the eager fold algebra cannot skip work. |
| [Opaque Ready/Pending](../../../tests/fixtures/value-usage/scoped_resource.ash) | Reuse real authority, supported views and mandatory actual action. Execute a native prefix, return suspended state, then enter or settle that same state. |
| [Native probe](../../../tests/fixtures/value-usage/scoped-native-resource.c) | Preserve its exact two-replay/one-completion discriminator. Use a separate exact trace fixture if other schedules need different observations; do not weaken the original assertion. |
| [Scoped native production harness](../../../tests/scoped_resource_program.rs) | Reuse independent Core admission and source-removed image/native execution for the connected control example. |

Acceptance must distinguish actual same-K entry from calling two unrelated
thunks. It must also distinguish unstarted work from a suspended job that has
already executed an observable prefix and retains unfinished completion.
Pruning that job consumes its close/settle path before release.

Counterexamples include duplicate or omitted linear receivers, duplication via
two alternative closures, a skipped mandatory suspended job, authority in both
successor and answer, an un-restored successor, and stale/held supported answers
or outside mandatory work across retirement. Selected evidence must retain
its actual captures. Contracts must survive opaque publication and import
without a consumer reopening dependency bodies.

## Contract and gap checkpoint

The first fixture checkpoint distinguished two incomplete consumers of existing
rules from missing language features. The focused results below do not replace
the final frozen seven-stage gate.

| Case | Classification and current evidence |
| --- | --- |
| Existing DFS, forced retry and BFS same-K entry | Supported ordinary library encoding. Baseline DFS/BFS return 11/20; DFS forced failure returns 20, then 0. BFS forced outer-right failure returns 11, first-inner failure returns 12, and all failures return 0, exposing the actual earlier queued entry. See the [15-test Source suite](../../../target/codex-continuation-control/verification/owned-source-rules-final.log). |
| Existing minimax entry and seven independent checks | Supported ordinary library encoding; the Source suite passes these baselines. |
| Delayed alpha-beta pruning | Integrated [U-callback traversal](../../../tests/fixtures/recursion-schemes/minimax_pruned.ash) preserves both oracle scores, visits 4/3 leaves and returns exact visit traces `[3,5,2,9]` / `[3,5,2]`. Its reusable captures permit omission. Seven independent checks pass. |
| Fixed Once/Optional/Replay callback methods | Ordinary encoding, now passing `(111,121,7,131)`. The first internal InvalidState exposed missing Qualified/chi equality in publication. Exact comparison, budget and Source regressions pass. |
| Unused generic callback implementation plus affine client | Ordinary application bug, now repaired. Declared call-result validity was missing in inference and independent checking. Actual generic result use, repeated calls and method calls pass; state controls check stale facts, branch intersections and charged failure-atomic introduction. This adds no abstract receiver permission. |
| Affine minimax with generic captured values | Separate retained-support expressivity boundary. The rebuilt CLI still refuses the staged variant. A pinned minimal pair rejects a bare `Unit -> A` closure capturing a generic value when qualified checking is active, but accepts one capturing only U callback code and obtaining A by a checked call. The abstract-support spelling probe is parser-refused, not semantic evidence. See the [source/tool receipt](../../../target/codex-continuation-control/verification/generic-capture-gap/receipt.json). The U pruning fixture does not resolve this boundary. |
| Native suspended Template, pruning and successor replay | [Opaque ordinary receiver](../../../tests/fixtures/continuation-control/owned.ash) and [shared search decision](../../../tests/fixtures/continuation-control/owned_entry.ash) pass Source and source-removed image/native execution, returning `(231,20,true)`. Exact native traces distinguish prefix/yield, two entries, saved completion, pruning and release. Native realization remains an explicit assumption. |
| Independent Core and transforms | Four [direct controls](../../../src/core/continuation_control_tests.rs) pass: declared generic results in pure/row Core, revalidation after supported transforms, rejection of widened result metadata, and transformed validation of the actual native-interpreter-bearing owned program. The [private driver control](../../../src/driver/continuation_control_tests.rs) folds and independently revalidates that program, then executes it after Source/image/facts removal and observes `(231,20,true)`. |
| Actual ownership and retirement counterexamples | The [Source suite](../../../tests/continuation_control.rs) rejects omitted/duplicated receivers, split alternative closures, omitted yielded completion, authority duplicated into the answer, an unrestored successor, held supported answers and outside mandatory work across close. Refusals are ValueUsage before publication; valid paired controls pass. An unbounded generic K cannot accept the L receiver. |
| Ordinary continuation composition proof | New [Lean kernel](OrdinaryContinuationControl.lean) and five dependencies compile with warnings denied. Independent review and the [191-theorem root audit](../../../target/codex-continuation-control/verification/proof-root-audit/receipt-final.json) pass with standard axioms only. The [proof report](../../../target/codex-continuation-control/verification/proof/contract-and-evidence.md) limits substitution to demand algebra and keeps full source/Core/native correspondence open. |

The callback-header refusal was traced to interface publication's paired type
comparer: it lacked a Qualified case and its effectful-function comparison
omitted chi. The repair compares and charges all canonical metadata while
preserving the existing no-metadata work tariff. Exact, short-budget and
mutation controls cover equality and publication.

The generic callback boundary is also reproduced by unused ordinary
`apply<A> : (Unit -> A) -> A`; it does not require an interface adapter.
The qualified judgment seeds symbolic support validity from the function's
ordinary input. A callback retains no result support merely because its
result is A, so that input supplies no `support(A)` fact. Successful application
must introduce validity from the authenticated declared result after checking
the argument and applying chi. This is the ordinary call rule's result
guarantee, not a rule that all Type parameters are live.

The selected algorithm introduces only Type-parameter support facts from the
declared callable result; it checks concrete Scope support live in the actual
poststate. It grants no fact from a widened stored annotation. Successful phase
changes clear old symbolic facts; branch joins keep their intersection.
Evidence and unresolved Scope projections remain refused, and unknown support
cannot justify apartness or survive an invalidating held frame. Authority
inference and independent Core must implement the same introduction/timing.
State-level controls are required even when whole-program formation rejects a
more complex adversary earlier. The finite replay proof does not prove this
symbolic inference algorithm.

A source failure must be explained at its actual type/evidence boundary before
adding a general rule. The affine/import failure above is retained as pressure
for expressible abstract captured-support contracts, not waived by the U pruning
encoding. Fixed receiver contracts do not claim abstract-K permission polymorphism.

## Proof and validation obligations

Reuse [capture and ownership](../direct-effects/one-shot/OneShot.lean),
[retained-owner restoration](GenericReplayLifecycle.lean), and
[lending/return/close framing](GenericLifecycleTransferLaws.lean) within their
stated premises. The [proof catalogue](redesign-catalogue-and-proof-plan.md#concept-reference)
remains the concept index. A new derivation must show how actual ordinary
methods supply those premises rather than assuming the desired safety result.

Prove the selected composition kernels: structural demand substitution,
live-frame preservation, conservation/partition of exclusive authority,
successor replay for arbitrary finite entry lists and actual completion before
dependent retirement. Distinguish demand-algebra substitution from full Ash
value substitution. General value substitution, source inference soundness,
typed elaboration and Rust/Core/native simulation remain explicit obligations
where the supplied model does not establish them.

The replay model's read event identifies scope and fixed read code, not an
arbitrary callback identity. Its universal retirement lemma therefore proves a
scoped entry occurred; the constructed close derivation separately exposes and
enters the exact saved field. The native probe distinguishes first-view replay
from the second-view completion action. These are complementary observations,
not a universal callback-provenance theorem for arbitrary source programs.

Source and independent Core must check the same general rules on actual
bodies and authenticated declarations. Imported metadata and transformed
capture/transition facts cannot invent permissions. Private-image admission
retains the [AD-0013 trust boundary](../../decisions/AD-0013-generated-native-bridges-and-program-builds.md).
Execution tests establish the selected observations; they do not replace the
calculus proofs or native assumptions.

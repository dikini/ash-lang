# Effects and resources: requirements-to-implementation gap audit

Retained audit for [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
started 2026-11-14. This records implementation evidence and proof limits.
The [specification](../../spec/README.md) defines current Ash.

## Baseline and method

The signed checkpoint `checkpoint/effects-foundation-2026-11-14` names commit
`c3e826a15a6f36648a903e20324e2238f6d1e697`. Local-main merge
`0dfcfb947d2a7f71f162266cf4299f70644a13f3` retains its exact tree
`dc39af33332869ed8176ec42d6cf3cd07ca68a12`. Independent review confirmed that
the [successful seven-stage gate](../../target/codex-managed-construction/legacy-removal-gate/final-gate-10.json)
and its 3,489 passing tests cover this unchanged tree. The initial audit ran no builds,
tests or probes. Two read-only passes compared the requirements with current
specification, prior obligations and actual Source/Core/runtime consumers;
the independent integration reviewer checked the retained refs and findings.

The bounded sequential implementation, nominal support repair, graph fixture
and reviewed acceptance witnesses are retained on local `main`. The task owner
accepted this scope with the existing reviewed Lean proof and moved the wider
proof obligations to [TASK-0069](TASK-0069-effects-foundation-proof-correspondence.md).
[Bounded scope acceptance](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21).

## Requirement dispositions

| Requirement | Current disposition and evidence | Remaining boundary |
| --- | --- | --- |
| Ordinary types, interfaces and impls express services and explicit control | Delivered within the [ordinary callable/interface rules](../../spec/static-semantics.md#interfaces-and-constrained-schemes). Checked impls supply evidence; qualified schemes and authenticated evidence cross opaque imports. [Core](../../spec/elaboration.md) checks actual composition. | Opaque clients use published contracts without reopening hidden bodies or forging authenticated facts. |
| L/A/U values, arrows and actual captures | Delivered under [value usage](../../spec/static-semantics.md#value-usage-permissions) and [qualified capture](../../spec/static-semantics.md#qualified-values-and-lexical-authority). Capture transfer is distinct from latent argument use. | Generic Type actuals remain U-only; restricted recursive/type-abstraction and unresolved evidence capture cases reject. |
| Lexical lifetimes, support, fresh authority and early close | Delivered. Full Names differ from retained support; `Scope` activation and monotone phases govern current validity. [Opaque resource](../../tests/fixtures/value-usage/scoped_resource.ash) owns actual authority and a saved linear action. | Native freshness, isolation and release laws remain primitive assumptions. Lexical identity alone creates no owner. |
| One-shot, discardable and multi-shot control | Delivered fixed-permission sequential contracts in [modes](../../tests/fixtures/continuation-control/modes.ash) and [owned replay](../../tests/fixtures/continuation-control/owned.ash). | A consuming use can enter, transfer or settle; it does not promise body entry. Affine omission runs no cleanup. Owned replay returns a successor; owning-stack cloning, overlap and rollback are excluded. |
| Actual completion through opaque interfaces | Delivered explicit saved-action settlement in [resource](../../tests/fixtures/value-usage/scoped_resource.ash), [coroutine](../../tests/fixtures/generic-capture/coroutine.ash) and [non-memory Ticket](../../tests/fixtures/generic-capture/pure_coroutine.ash) cases. | Normal paths only. Termination and abnormal/cancellation completion are not established. |
| Imports, transforms, images and real native consumers | Delivered connected [continuation](../../src/driver/continuation_control_tests.rs), [coroutine](../../src/driver/generic_capture_tests.rs) and [resource](../../src/driver/scoped_resource_tests.rs) paths, including execution after Source removal. | Typed elaboration and runtime correspondence remain open. |
| Minimize compiler forms and remove legacy builtins | Delivered wholesale retirement without successor resource builtins. Effect Core retains synchronous `Request` and lexical `NativeInterpret`; managed backing and compiler Syntax have explicit consumers. | Retired dynamic handler, Store, cell, cleanup, hook and worker behavior has no compatibility guarantee. |
| Verification aligned with general types and witnesses | Source and Core check actual usage, support, Names, evidence and phase composition. The [published-contract map](#foundation-obligation-and-witness-map) identifies producers and consumers. | General rule, inference and elaboration soundness remain open. |
| Learn from experiments and reuse meaningful fixtures | [F01–F23 map](#foundation-obligation-and-witness-map), [concept catalogue](../design/effects-logic/redesign-catalogue-and-proof-plan.md#concept-reference) and existing Amb/minimax/coroutine examples retain bounded evidence. | Historical models keep their original premises. |
| Macro syntax and user-facing ergonomics | Separate [TASK-0066](TASK-0066-effects-resources-syntax-and-dx.md); syntax was explicitly secondary. | Ordinary contracts must stand before new surface sugar. |

## Foundation obligation and witness map

The [F01–F23 inventory](../design/effects-resources/first-slice-facts-and-obligations.md)
and [common judgments](../design/effects-logic/common-typing-judgments.md#disposition-of-the-current-fact-inventory)
are informative cross-references, not current rules. The
[usage and qualified-value specification](../../spec/static-semantics.md#value-usage-permissions)
states the implemented bounded rules. Earlier plans' initial-slice exclusions
are historical where later slices demonstrably replaced them.

In this table, demonstrated means the named bounded behavior has retained
evidence. It does not mean all of its generalizations are complete. The bounded
removal transition is integrated. Positive and refusal cases share the linked suites.

| Obligation / facts | Producer, published witness and actual consumer | Retained evidence and remaining boundary |
| --- | --- | --- |
| Callable operations, reply/answer and requirements; F01–F04, F06 | Checked declarations publish complete constrained schemes, qualified domain/result, exact rows and evidence. Ordinary application, import instantiation and independent Core consume those contracts. | [Fixed modes](../../tests/fixtures/continuation-control/modes.ash) distinguish Bool reply, Int answer and suffix; [Core controls](../../src/core/continuation_control_tests.rs) reject forged result contracts. Demonstrated ordinary fragment; rows do not prove order or multiplicity. |
| L/A/U capture and latent demand; F06–F08, F10 | Actual fields/evidence determine callable permission and support. `Type::Qualified` and nominal usage cross summaries; [qualified checking](../../src/core/qualified.rs) checks transfer separately from each latent invocation. | [Source cases](../../tests/qualified_capture_rules.rs) and [Core cases](../../tests/core_qualified_capture.rs) cover capture, duplication, omission and forged U bounds. Concrete captures demonstrated; general permission polymorphism and unsupported restricted recursion remain excluded. |
| Retained support versus complete Names; F12, F14–F15 | Nominal support templates and complete callable types retain actual dependencies. Core derives Names from actual fields and code; there is no trusted Names boolean. | [Dormant-code escape](../../tests/scoped_resource_rules.rs) and [generic Core cases](../../src/core/generic_capture_tests.rs) distinguish empty support from latent Scope names. Bounded formation demonstrated; arbitrary symbolic evidence/nominal Names transformers remain unsupported. |
| Lexical identity, fresh activation; general F13, F18 | Constructorless Scope, authenticated ordered formals and scope-site inventory are consumed by substitution, lexical exit and runtime fresh activation. | [Registry controls](../../src/core/validate/qualified_registry_tests.rs) reject forged scope sites; [resource rules](../../tests/scoped_resource_rules.rs) reject reissue. Identity freshness implemented; native allocation freshness is a separate assumption. |
| Live authority and substitution; F13–F15 | Checked bodies or authenticated primitive assumptions produce `ComputationType.authority`, with steps and apartness. Calls, branches and scope exit consume the actual substituted contract. | [Resource rules](../../tests/scoped_resource_rules.rs) cover divergent branch phases and outer close through inner exit; [Core contract cases](../../src/core/validate/qualified_contract_tests.rs) reject unsupported written endpoints. Bounded monotone phases demonstrated; distinct formals never prove apartness. |
| Early close and held frames; F11, F14–F15, F20–F21 | Ordinary consuming calls change phases. General usage checking protects evaluated operands, callee backing and outside linear completion before executable metadata is issued. | [Paired Source controls](../../tests/scoped_resource_rules.rs) distinguish inert unused U values from held/outside obligations; [native resource driver](../../src/driver/scoped_resource_tests.rs) validates transformed/source-removed execution to `21`. Normal-path behavior demonstrated; full frame/runtime correspondence unproved. |
| Fixed-U generic capture; F06, F12, F15 | Inference retains `support(A)` and a full free A occurrence; publication settles private inference debts. Invocation derives actual capture/argument validity without changing stored chi. | [Generic Source cases](../../tests/generic_capture.rs) and [Core cases](../../src/core/generic_capture_tests.rs) check live Views, stale support, carrier loss, substitution and budget refusal. Demonstrated fixed-U fragment; L/A actuals remain inadmissible through an unrestricted Type formal. |
| One-shot, discardable and repeated entry; F07–F08 | Fixed L/A/U callable or nominal receiver contracts are checked by ordinary calls. Consuming use may enter, transfer or settle; exact entry requires its actual method protocol. | [Control suite](../../tests/continuation_control.rs) observes `(111,121,7,131)` and rejects omitted/duplicated L state or separately owned alternatives. Omission performs no cleanup; no abstract permission-polymorphic K is inferred. |
| Owned replay and successor/answer partition; F10–F11, F19 | Opaque linear [Template](../../tests/fixtures/continuation-control/owned.ash) retains authority, reusable code and the actual L action. Entry reconstructs the successor and an independent answer. | [Control suite](../../tests/continuation_control.rs) rejects duplicated authority/unrestored successor; [accepted native path](../../target/codex-continuation-control/verification/acceptance/final-acceptance.md) observes `(231,20,true)`. Sequential replay demonstrated; no owning-stack clone, overlapping replay or rollback. |
| Settlement and coroutine remainders; general F20–F22 | Ordinary nonweakenable data stores an actual L action. [Coroutine methods](../../tests/fixtures/generic-capture/coroutine.ash) separate generic A from an A-free consuming settlement carrier; close invokes the action before release. | [Pure coroutine cases](../../tests/generic_capture.rs) cover replies, suffixes, delegation/interleaving and dropped/repeated remainders; [native driver](../../src/driver/generic_capture_tests.rs) observes `(151,140,160,135,true)` after transform/revalidation/source removal. Includes a non-memory Ticket; excludes automatic or abnormal cleanup. |
| Legacy control and builtin identity behavior; F05, F09, builtin parts of F13–F22 | The original baseline had dedicated handlers, cells, Store, workers and cleanup. Their producers and consumers are deleted in the integrated checkpoint. | Explicit retirement replaces any equivalence claim. The final gate passed; historical tests describe only their original inputs. |
| Ordinary backing and construction; F23 | Common tuple/nominal/function nodes and authenticated intrinsics prepare actual managed storage; supported evaluation/observation ownership retains backing. Exact native pair preparation no longer depends on Host topology. | Source region/provider selection, ordinary DefaultAlloc requirements and private legacy Core records are deleted. Retained transformed/source-removed native and storage controls passed the final gate; this is not a compiler/native preservation theorem. |

Published witnesses live in [types](../../src/types.rs),
[authority contracts](../../src/types/qualification.rs), and the sealed
`ExportedGlobal`/`ExportedType`/`ExportSummary` records in
[resolved metadata](../../src/resolved.rs). They are not user-asserted
certificates. Imports consume authenticated schemes; linked Core checks actual
nodes, fields, evidence, names, sequencing and contracts independently.

## Nominal summary support repair, 2026-11-21

The clean handoff was `codex/effects-foundation-gap-audit` at
`ed3b583015fb57c634571b4d0af901d4c0293958`, with local `main` at
`0dfcfb947d2a7f71f162266cf4299f70644a13f3`. The handoff includes the labelled
graph backtracking fixtures.

[Summary publication](../../src/resolved.rs) calls
`ExportSummary::freeze_with_providers`, which collects private facts and
runs `authenticate_with_provider_commit` before returning a summary. The
test-only `authenticate` entry calls that same check. A unique nominal header
previously supplied its own support. Alias checks compared duplicate facts,
and deferred kind and provenance checks authenticated representations, leaving
a mismatch between a unique header and that representation possible.

The repair derives expected support from each defining-module representation
after its kind and provenance checks. It uses the existing transient summary
qualification registry and cumulative type-work meter. Unsupported projections
keep their unknown support. A derived empty template must match a present
empty header. An inconsistent fact returns `InvalidState` and type work
exhaustion returns `TypeResource`. Imported opaque types continue to use
defining-module facts without access to hidden constructors or representation
bodies. The repair checks this representation-to-header relationship. Source
and Core foreign correspondence and checked-image expected facts continue to
cover their own ingress boundaries.

### Verification receipts

The reproduction ran the existing summary test on the handoff plus the
historical mutation. The foreign Scope fixture replaced the unique exported
`Authority` support with `Some(empty)` and kept `F.Address @ {S}` and its
provenance intact. The rejection assertion failed at mutation 5 with exit 101.
The paired input snapshots match. [Command](../../target/codex-task-0065/verification/red.command),
[patch](../../target/codex-task-0065/verification/red.patch),
[fixture](../../tests/fixtures/value-usage/foreign_scope_summary.ash),
[log](../../target/codex-task-0065/verification/red.log).

The first run with the guard passed that mutation and the opaque image case, and
rejected three hand-built newtype summaries that omitted established support.
The fixture corrections supply the actual empty or Type-parameter template.
The transparent fixture also verifies that unknown support fails against a
known-empty representation and checks exhaustion and exact retry.

The [focused receipt hashes](../../target/codex-task-0065/verification/candidate-2/SHA256SUMS)
cover the patch, matching input snapshots, exact commands, environment and logs.
The inputs use Rust 1.97.1, one Cargo job, the existing qualified-capture
cache, a fresh temporary directory and tracked native fixture inputs. The
[opaque import check](../../src/build/qualified_image_admission_tests.rs)
evaluates to `42` through both supported transforms, independent Core
revalidation and checked-image restoration after Source removal. The same
focused run covers real native scoped resource, continuation and coroutine
consumers, budget/refusal and retry checks, and transparent, opaque and
re-exported declaration paths. [The library log](../../target/codex-task-0065/verification/candidate-2/library.log)
and [integration log](../../target/codex-task-0065/verification/candidate-2/integrations.log)
record the results.

Formatting, affected Clippy and the CLI build passed. The run passed 1,806
library tests and 151 tests across 13 integration targets, with zero failures
or ignored tests in either suite. Sequential STM returned `(31, 11, 20)` and
passed all ten checks using immutable transaction state. Both graph commands
failed with `type.value-usage` at the bare generic closure in `search.ash`.
That failure made the focused run exit 1 overall.

The [graph fixture](../../tests/fixtures/backtracking-graph/README.md) now passes
immutable context explicitly to a closed continuation. It preserves the
public `choose` contract and retry order. The [fixture receipt](../../target/codex-task-0065/verification/graph/SHA256SUMS)
pins the matching inputs, CLI, commands and outputs. The entry returned the
first depth-first route through `ToB`, `ToC` and `Finish`. All ten checks pass.
The graph uses ordinary reusable continuation calls with explicit context.
The existing concrete-closure check demonstrates actual capture replay.

The 3,489-test gate covers the original removal tree. The
[fresh retained gate](#retained-integration-and-acceptance-2026-11-21) covers the repair and later witnesses.

### Review and retention

The independent Ash reviewer reported no actionable findings on these local
commits on `codex/effects-foundation-gap-audit`.

| Reviewed commit | Evidence and verdict |
| --- | --- |
| `8934d815f0c545bcdbeeca3609a7c02ce2d66ae3` | Nominal summary support. The reviewer matched the reproduction and focused receipts to the exact Rust sources and checked publication, opacity, support and budget behavior. |
| `3fdbbac12b9a6fbe5e9a917aaabadf5b6d23cab6` | Graph fixture only. The reviewer matched the pinned CLI, fixture blobs and input snapshots and confirmed the existing path/order and public `choose` contract. |

[Retention readback](../../target/codex-task-0065/verification/retention.md)
records the focused evidence transfer. The two deliveries are included in the
[verified local-main merge](#retained-integration-and-acceptance-2026-11-21).

## Original acceptance criteria

The table follows [the original checklist](TASK-0065-effects-through-ordinary-interface-composition.md#acceptance-to-establish-on-the-replacement-path).
All eight criteria are accepted on local `main` for the bounded scope.
[Scope acceptance](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
and [retained integration](#retained-integration-and-acceptance-2026-11-21).

| Criterion | Delivered on local main and remaining gate |
| --- | --- |
| 1. Joint contracts and delivery plan | The task owner accepted the bounded joint contract, semantic delta, delivery plan, and reviewed application/frame proof. The [boundary map](#foundation-obligation-and-witness-map) and [archived plans](TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans) preserve consumers, owners, estimates, and checkpoints. |
| 2. Explicit ordinary execution | Complete on local `main`. Fixed-mode methods, owned search, native coroutine and scoped resource exercise ordinary Source, checked imports, linking, independent Core and execution. Tests retain source-owned typing failures and provenance through revalidation. |
| 3. Callable types and mismatch rejection | Complete on local `main`. Tests cover actual arguments, returned callables, stored continuations and generic substitution. The reviewed [imported callable matrix](#imported-callable-mismatch-matrix-2026-11-21) rejects answer type, latent row, Scope and evidence mismatches. |
| 4. Lexical services, retained installations and backing | Complete on local `main`. The reviewed [returned-reader witness](#returned-readers-and-independent-backing-2026-11-21) distinguishes invocation-supplied services, deliberate retention and backing validity. Scoped evidence and opaque qualification preserve distinct evidence, names and support. |
| 5. Resource backing, access and escape | Complete on local `main`. The reviewed [scoped access witness](#scoped-access-and-younger-backing-2026-11-21) distinguishes delayed read and snapshot, splits access to one of two real allocations and checks younger Scope escape through a reader or selected method. |
| 6. Completion and control | Complete on local `main`. The reviewed [completion witnesses](#completion-paths-and-disposal-order-2026-11-21) cover normal return, resume, admitted abandonment, suffix work, disposal order and unfinished cleanup. The native oracle checks stream close before arena release. |
| 7. Reuse and retirement | Complete on local `main`. The reviewed F01–F23 map and removal dispositions identify the final cleanup and Store consumers and the retained managed-allocation, native-call and compiler-Syntax paths. The accepted gate covers the retained tree. |
| 8. Connected verification and acceptance | Complete on local `main`. The reviewed [retained integration](#retained-integration-and-acceptance-2026-11-21) records the exact candidate and merge, full inputs, seven fresh stages and 3,496 tests. The connected controls cover imports, supported transforms, independent Core and native/private-image execution. The candidate retains the same `spec/`. |

## Imported callable mismatch matrix, 2026-11-21

The existing opaque owned-continuation client now stores the callable yielded
by imported `Control.enter` at its ordinary type. It invokes that callable
twice with transferred `Template<S>` values and settles the returned owner
through the existing imported close method. The nested lexical Scope names a
distinct `T` for the Scope mutation. Independent Core validation passes on the
positive client after each supported Row Core transform. Its folded native
executable runs after Source removal and returns
`(231, 20, true)`. [Provider](../../tests/fixtures/continuation-control/owned.ash),
[client](../../tests/fixtures/continuation-control/owned_entry.ash),
[native oracle](../../src/driver/continuation_control_tests.rs).

Each matrix case changes one client occurrence and retains the original
checked provider, resource and native modules. The driver checks the client
against the imported interface and opaque type facts. The failures occur in
Source checking before final elaboration or independent Core validation.
[Matrix test](../../tests/continuation_control.rs).

| Mismatch | Client mutation | Required evidence |
| --- | --- | --- |
| Answer type | Expect `Bool` in the successor-and-answer product where `enter` returns `Int`. | `type.binding-initializer` at `enter(C.Host)` with the changed annotation as a related span. |
| Latent row | Expect `Raw.Allocate<S>` in place of `Raw.Read<S>`. | The same initializer rejection and annotation provenance. |
| Scope | Expect `Template<T>` in the result while the domain, row and phase contract still refer to `S`. | The same initializer rejection and annotation provenance. |
| Wrong receiver evidence | Supply `R.Host` in place of `C.Host` while both `Complete<R.Host>` and the original `Control<C.Host>` evidence are imported. | `constraint.unsatisfied` at `enter` with the provider's exact method declaration as a related span. |
| Unavailable evidence | Omit only `impl Control` from the targeted import. Method names and unrelated `Complete` evidence remain visible. | The same unsatisfied obligation at `enter` with provider provenance. |

The [focused receipt](../../target/codex-task-0065/verification/imported-callable-matrix/SHA256SUMS)
pins the inputs, commands, exit statuses and logs. The focused run passed
26 integration tests and 5 continuation-control library tests. Rust formatting,
Ash indentation and affected Clippy checks passed. The independent reviewer
verified the exact source and receipt pins, reran the matrix, and reported no
actionable findings at `a3c6728fc72daf247dada42d03da6e8107173886`.

Local `main` retains the accepted evidence for criterion 3.
[Retained integration](#retained-integration-and-acceptance-2026-11-21).

## Returned readers and independent backing, 2026-11-21

The resource fixture now has an imported reader provider over the existing
opaque `Ready<S>` and `View<S>` types and the same native arena implementation.
It supplies two ordinary reader factories and one shared `ReadWith`
implementation. The client builds two opaque `Installation<I>` values over
different allocations in the younger arena, with tags 11 and 22. Every call
threads the service and backing owners explicitly.
[Provider](../../tests/fixtures/value-usage/scoped_reader.ash),
[client](../../tests/fixtures/value-usage/scoped_reader_entry.ash).

| Path | Data and lifetime contract | Observation |
| --- | --- | --- |
| Invocation-supplied | The returned reader captures the first outer `View<S>` and has support `{S}`. Each call supplies an installation and both owners. Both calls use the same reader and backing view. | The first call returns 11 and the second returns 22. |
| Deliberately retained | The other returned reader captures the second outer view and the first installation. Its support includes both `S` and `I`. The call supplies both owners. | The result is 11 after the invocation reader used the second installation. |
| Independent enclosing backing | Closing the installation arena leaves the invocation reader movable while `I` is still in lexical scope. After the `I` scope exits, the client copies the outer view and releases its still-live owner. | The two arenas complete and the native program returns `(11, 22, 11, true)`. |

The invocation reader's contract still names `I` for its argument, latent
read row and phase requirements. Its value use after closing `I` checks
retained support. Calling it still requires live authority for the installation.
The paired Source cases reject moving the retained reader after closing
`I`, and moving the outer view after closing `S`. Each changes the matching
positive use and fails with `type.value-usage` before final elaboration.
[Qualified values and lexical authority](../../spec/static-semantics.md#qualified-values-and-lexical-authority),
[Source controls](../../tests/scoped_resource_rules.rs).

The existing native oracle checks that each read uses a view owned by the
supplied arena and that each arena has two reads of its first payload and one
of its second before release. The integers in the result are installation tags.
The shared driver harness folds literal arithmetic, independently revalidates
the rebuilt Core, and runs the embedded program after deleting the Ash sources
and generated image sidecars. The original resource result `21` still passes.
[Native oracle](../../tests/fixtures/value-usage/scoped-native-resource.c),
[connected driver](../../src/driver/scoped_resource_tests.rs).

The focused run passed 13 integration tests and both transformed native tests.
Rust formatting, Ash indentation and Clippy passed. The receipt pins the
inputs, exact commands, statuses and logs. The independent reviewer verified
the pins and reran the Source controls, with no actionable findings at
`a7ee117490ea0a04687e1b03dcae86fce94a6b38`.
[Verification receipt](../../target/codex-task-0065/verification/returned-reader/SHA256SUMS).

Local `main` retains the accepted evidence for criterion 4.
[Retained integration](#retained-integration-and-acceptance-2026-11-21).

## Scoped access and younger backing, 2026-11-21

The access provider wraps the same opaque `View<S>` in unrestricted combined,
read-only and write-only values. Splitting produces both restricted views.
The client still uses the combined value to read a snapshot. The writer
then changes that allocation, and a delayed reader created inside a younger
scope observes the set flag through the read half. The second allocation's
flag remains unset. The client releases the owner, then invokes the saved
scalar closure. The C host checks the supplied owner against each actual
referent and reports completion. The native program returns
`(10, 11, 10, true)` after literal folding, independent Core revalidation,
and deletion of the Ash sources and image sidecars.
[Access provider](../../tests/fixtures/value-usage/scoped_access.ash),
[native client](../../tests/fixtures/value-usage/scoped_access_entry.ash),
[native oracle](../../tests/fixtures/value-usage/scoped-native-resource.c),
[driver test](../../src/driver/scoped_resource_tests.rs).

The Source controls reject setting with the read half and creating a
reader with the write half. Both fail with `type.argument`. The lifetime
controls change the delayed reader to retain the real younger view, and
separately change the selected lexical method's exact application and
backing contract to the younger Scope. Each fails with
`type.local-nominal-escape` at the returned value, with the younger
`scope` as related provenance, before final elaboration. The paired
controls independently validate in Core. An enclosing-backed reader and
selected method each cross the younger boundary. The local control checks a
call that supplies the younger-selected method with its live owner and access.
The selected method receives its view as an argument. The escape test checks
the younger dependency in the selected method's contract. Its image
preparation probe reports `RegistryMetadata`. That fixture's positive
evidence covers Source and independent Core.
[Selected evidence fixture](../../tests/fixtures/value-usage/scoped_access_evidence.ash),
[Source tests](../../tests/scoped_resource_rules.rs),
[image preparation probe](../../target/codex-task-0065/verification/scoped-access/evidence-image-probe/SHA256SUMS).

The focused run passed 49 integration tests and 1,808 library tests. Rust
formatting, Ash indentation and affected Clippy passed. The receipt records
the input pins, commands and exit statuses. The independent reviewer
verified the exact inputs and reran the Source controls, with no actionable
findings at `f14a702e77d5672286a2839dd4af6b17a97be95e`.
[Verification receipt](../../target/codex-task-0065/verification/scoped-access/SHA256SUMS).

Local `main` retains the accepted evidence for criterion 5.
[Retained integration](#retained-integration-and-acceptance-2026-11-21).

## Completion paths and disposal order, 2026-11-21

The scoped resource, pure Ticket and owned search fixtures exercise ordinary
completion with the same usage and phase rules. The owned search host now
opens and writes a C temporary stream for each arena owner. The imported
`Control.close` operation invokes the saved action with the real authority,
calls `FinishTicket` to close the stream, then releases the arena. The C
oracle checks the success of `fclose` and the event order for each owner.
The transformed program returns `(231, 20, true)` after removing the Ash
sources and generated image sidecars.
[Owned provider](../../tests/fixtures/continuation-control/owned.ash),
[native contract](../../tests/fixtures/continuation-control/native.ash),
[C oracle](../../tests/fixtures/continuation-control/continuation-native-resource.c),
[transformed driver](../../src/driver/continuation_control_tests.rs).

| Obligation | Observation |
| --- | --- |
| Normal return | The ordinary scoped client calls its saved completion before releasing the owner and returns `21`. Its C host checks both allocations' read counts before release. |
| Resume and suffix work | The owned search resumes twice. The two imported method suffixes add `100` to callback answers of `11` and `20`, giving `231`. The pure Ticket fixture also checks that the closure built by `Suspend.emit` appends its `99` marker after its `next` call returns and tests delegation and interleaving. |
| Admitted abandonment | The owned search prunes the second yielded branch and returns `20`. The oracle admits its executed prefix, saved action, stream close and arena release, with zero replay reads after the yield. The fixed-permission fixture's affine omission returns `7` through the branch that skips the optional call. |
| Cleanup order | Each owned path reads the second allocation in the saved action, closes its actual temporary stream and releases its arena, in that order. The existing nested coroutine oracle also checks child settlement and release before the parent's final resume and release. |
| Unfinished cleanup | Omitting only `R.finish_ticket` leaves the declared row and authority flow intact. The saved action runs, and the native oracle refuses the attempted release with an open stream. Moving the close before the saved action triggers the event-order check before `fclose` runs. Both mutations independently validate after the transform, run without source or image sidecars, and produce no successful result. Source separately rejects dropping the mandatory yielded remainder or the pure Ticket's restricted capture with `type.value-usage`. |

[Scoped client](../../tests/fixtures/value-usage/scoped_entry.ash),
[pure Ticket](../../tests/fixtures/generic-capture/pure_coroutine.ash),
[fixed-permission client](../../tests/fixtures/continuation-control/modes_entry.ash),
[nested coroutine oracle](../../tests/fixtures/generic-capture/coroutine-native-resource.c),
[Source controls](../../tests/continuation_control.rs),
[pure controls](../../tests/generic_capture.rs).

The stream lives behind the fixture's authenticated native authority. The
normal-return usage and phase judgments govern the transfer of actual values
and live backing. The native oracle establishes physical disposal for these
executions. Affine omission skips the optional body. Abnormal termination
and cancellation remain outside the normal-return contract.
[Usage and lexical authority](../../spec/static-semantics.md#qualified-values-and-lexical-authority),
[native execution](../../spec/dynamic-semantics.md#native-symbol-execution).

The focused receipt records the input pins, commands, statuses and logs.
Rust formatting, Ash indentation, the standalone C host, 48 integration
tests, 1,809 library tests and Clippy passed. The independent reviewer
verified the pins and reran the standalone, pure, Source and Core controls,
with no actionable findings at `c3249e0279c64f69b38fdbb2fc6768889bb9dcab`.
[Verification receipt](../../target/codex-task-0065/verification/completion/SHA256SUMS).

Local `main` retains the accepted evidence for criterion 6.
[Retained integration](#retained-integration-and-acceptance-2026-11-21).

## Retained integration and acceptance, 2026-11-21

The user authorized local Main integration of the reviewed `c4e11acd102da42b7afd7e5dab2ed93355b5506c`.
Merge `5c847c74406578f22166ccd6f9329d72c40dc7ea` has parents `0dfcfb947d2a7f71f162266cf4299f70644a13f3` and
`c4e11acd102da42b7afd7e5dab2ed93355b5506c`. The merge and candidate share tree
`b071a3595e6c267c6867e6515d9880d143caabef`.

The prior reviewed gate's environment fingerprint differed at integration
preflight. The [fresh full gate](../../target/codex-task-0065/verification/main-integration/run-1795241378837172328-241173.json) executed all
seven stages and passed 3,496 tests across 124 harnesses, with zero failures
or ignored tests. Full input snapshots taken in the same shell before and
after merging match for all 9,822 files, Cargo configuration, environment,
tools and the runner. Independent review confirmed the retained tree and
the receipt. [Merge verification](../../target/codex-task-0065/verification/main-integration/merge-verification.json).

The gate covers imports, supported transforms, independent Core validation,
required native and private-image controls, and source-removed execution.
The selected lexical evidence case reaches Source and independent Core.
Its private image probe reports `RegistryMetadata`. The candidate has no
`spec/` delta against the prior integrated foundation. The acceptance-only
documentation follow-up records this result. The seven-stage receipt pins
the merge tree.

This checkpoint accepted criteria 3 through 6 and 8. The original removal
checkpoint accepted criteria 2 and 7. The later
[owner decision](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
accepted criterion 1.

## Formal bridges

The bounded application model connects fixed-U argument and capture
substitution to qualified execution, following Ash's strict application order.
Each operand consists of a prefix of kernel steps and a typed return form.
Evaluation keeps the exact typed callee and argument. It projects them into
kernel roots for support and ownership checks. Application places the
evaluated callee's actual capture roots in the argument frame. The kernel's
release rule rules out closing any Scope supported by that callee while the
argument is being evaluated, before beta entry.
[Application proof](../design/effects-logic/OrdinaryApplicationFrame.lean),
[generic substitution kernel](../design/effects-logic/GenericCaptureSubstitution.lean),
[qualified execution kernel](../design/effects-logic/QualifiedCaptureExecution.lean),
[application specification](../../spec/dynamic-semantics.md#application).

The fixed-U body uses the actual argument and captured environment. The
changing body consumes the authority in its argument and returns a view of
an apart Scope. Aliasing the actual Scope identities prevents that release.
For valid predecessors, the application theorem establishes the declared
result type, live support and unique ownership in the tracked roots, and the
declared phases from the actual entry world. The unchanged outside roots
represent protected backing and required completion in this model.

The examples accept an apart close during argument evaluation after weakening
an unused unrestricted view. They also accept a same-Scope close after the
call returns and the unused result is weakened. A same-Scope close during
argument evaluation has no derivation. A concrete witness closes Scope 0
and keeps a valid view of Scope 1.
[Concrete witness](../../target/codex-task-0065/verification/application-frame-typed/concrete-valid-close.lean.txt).

The proof uses explicit typed return forms and supplied kernel prefix steps
for operand evaluation. Full admission of arbitrary type actuals, general
value and Scope substitution, whole-language progress and preservation,
inference soundness and typed elaboration/execution correspondence are wider
proof obligations tracked in [TASK-0069](TASK-0069-effects-foundation-proof-correspondence.md).
Native freshness, isolation and physical release remain ideal primitive
assumptions.

### Verification and review

The [final proof receipt](../../target/codex-task-0065/verification/application-frame-typed/receipt.json)
records Lean 4.33.1 with warnings denied, eight modules built and 250 public
theorems audited, including 14 new ones. The seven inherited source hashes
match the previous proof chain. The audit found only `Classical.choice`,
`Quot.sound` and `propext`. Three existing Ash controls passed, covering the
held callee, unused unrestricted values and outside mandatory completion.
[Source controls](../../tests/scoped_resource_rules.rs),
[control commands and logs](../../target/codex-task-0065/verification/application-source-controls/).

Independent review at `7e2596c157e6bca39d797f6e624ec8a5970d3afb` found
that an erased root could stand for distinct callable code or distinct
dormant argument types. The revised proof preserves the returned value's
identity. Its regression rules out rebinding a dormant argument to different
latent Scope names. Its positive examples establish validity from valid
predecessors. On re-review, the independent reviewer
rebuilt the exact proof at `3fbe18477804f48ddbe44a0866fe0839e2a67753`,
verified the receipt hashes and ruled out the original witness. The reviewer
reported no remaining findings within the bounded model.

## Extensions requiring a concrete API

General permission/support/phase polymorphism, permission-aware restricted
generic actuals, supported restricted recursion, explicit qualified impl heads,
loans, abnormal control, concurrent replay and indexed heap placement remain
unsupported extensions. They are not confirmed blockers for the delivered
sequential cases.

For example, a generic Type formal cannot accept linear `Template<S>`; fixed
receiver protocols work today. A generic phase-changing close cannot assume an
unknown payload is apart from the closing Scope. Existing coroutine `finish`
returns the payload and an A-free settlement carrier, which concrete code
settles before close. Qualified impl heads require matching/coherence rules
because distinct heads can coincide after substitution. These restrictions
need an expressivity case before additional type forms are selected.

## Follow-up work

[TASK-0069](TASK-0069-effects-foundation-proof-correspondence.md) tracks wider
call and frame proofs, soundness, and compiler correspondence. The task owner
selects and authorizes future proof slices. Cases requiring new semantic rules
return to design and proposal work.

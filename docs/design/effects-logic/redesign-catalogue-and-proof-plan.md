# Effects and resources redesign: catalogue and proof plan

This research record belongs to [DN-0063](../DN-0063-resources-through-typed-capabilities-and-handlers.md)
and [DN-0064](../DN-0064-logical-account-of-ash-effects.md). It records the
2026-11-11 design brief, the inspected evidence and a proposed investigation.
It does not accept a calculus, change current Ash or authorize product work.

The [dated design and implementation report](design-and-implementation-report.md)
summarizes the selected contracts, concrete syntax examples and demonstrated
implementation extent. It is a dated snapshot, not current language authority.

## Design brief and authority

Investigate a wholesale replacement of effects and resources through Ash types,
interfaces and checked evidence. Minimize compiler forms and align language
rules, compiler checking and user-defined witnesses. Surface macros supply
later syntax; explicit underlying programs must establish the guarantees.

The design includes one-shot, multi-shot and discardable continuations from
the start. An implementation may deliver a narrower subset. Compare linear
and affine values and arrows, including their consequences for explicit
closures and implicitly captured continuations. These are design questions,
not accepted extensions.

The continuing discussion uses lexical scope as the baseline for lifetime
validity. Captured values must retain the restrictions and disposal obligations
of their linear, affine or unrestricted contracts. Future placement may select
among a lifetime-indexed family of heaps, with a similar interpretation of stack
storage to investigate. These directions reuse the results indexed below;
they do not select a heap representation or allocation-selection procedure.

The 2026-11-12 foundation includes early close and live-authority transitions.
Lexical visibility alone must not justify access after release. The
[common typing judgments](common-typing-judgments.md) develop the first
concrete fragment, including held frames, sequential state transitions and
the limits of reusing earlier retained-reference theorems.

The current built-in resources are removal targets, with no replacement API
required. Their implementations provide examples and contrary evidence, not
compatibility requirements. In particular, the integer-to-generic-cell migration
in [DN-0061](../DN-0061-effects-and-resources-first-slice.md#remove-the-legacy-integer-cell),
[CP-0031](https://github.com/dikini/ash-lang/blob/a06ef8423fe338b11f9f7513289649282e86b098/docs/proposals/CP-0031-remove-legacy-integer-cell.md)
and the older
[catalogue](../effects-resources/first-slice-catalogue-and-map.md) is not a
requirement of this brief. Those artifacts have not been rewritten or accepted
by this research record. The authorized
[managed-construction slice](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-managed-construction-slice)
has since retired Source region/allocation-provider selection and implicit
allocation rows.
Cell, Store, effect/control, cleanup and Network APIs remain; typed compiler-host
replacement and blanket legacy deletion are still proposed. The current
specification governs that narrower transition.

The inspection baseline is Main `23cd784809422f1551ddeb91e1b4f564dc6b7dbc`.
Existing uncommitted design/proposal/task edits were read as working evidence:
DN-0059 and DN-0061 are modified; DN-0063, DN-0064 and `effects-logic/` are
untracked. Their contents are not immutable evidence at that Main pin.
[Specification](../../../spec/README.md) claims remain current language truth;
accepted [decisions](../../decisions/README.md) govern current architecture.

## Concept reference

The [generic-capture/coroutine contract](generic-capture-and-coroutines.md)
records the next authorized representation comparison and corner-case matrix.
It distinguishes abstract retained support from actual lexical Names and
compares ordinary environment data before adding type-system forms.

The [legacy-resource removal catalogue](legacy-resource-removal-catalogue.md)
maps the actual API and shared implementation deletion boundary. It prepares
wholesale removal with no replacement resource API requirement; it does not
authorize deletion or treat shared ordinary construction as already replaced.

The [ordinary continuation-control contract](ordinary-continuation-control.md)
indexes the reused Amb DFS/BFS, minimax and opaque native-resource fixtures.
It records same-continuation replay, pre-invocation pruning, actual suspended
completion and successor-state discriminators for the authorized 2026-11-13
implementation. These examples are evidence under general rules, not privileged
control forms or a replacement for the proof obligations below.

Use this lookup before reopening a concept or proposing another experiment.
Read the result and its premises, then identify the specific uncovered case.
Reuse definitions, derived laws, proofs and counterexamples within their stated
scope. The statuses below distinguish checked results from design exploration.
This lookup indexes those results; it does not replace their linked receipts,
acceptance records or remaining premises.

| Concept | Read first | Existing result or exploration and reuse boundary |
| --- | --- | --- |
| Lexical validity and suspension | [DN-0055: lifetime order](../DN-0055-algebra-of-regions-lifetimes-and-ownership.md#lifetime-order), [placement and usable lifetime](../DN-0055-algebra-of-regions-lifetimes-and-ownership.md#placement-ownership-and-usable-lifetime) | Derived inclusion/intersection laws; lexical owner activation supplies the candidate region lifetime, including suspension. Identity and physical backing remain separate. These laws are not a complete source-checking algorithm. |
| Captured dependencies and projection | [DN-0055: dependency bounds](../DN-0055-algebra-of-regions-lifetimes-and-ownership.md#dependency-bounds-and-projection), [ScopedTyping](../direct-effects/one-shot/ScopedTyping.lean) | The design derives validity bounds from actual retained dependencies. Existing annotated-calculus theorems `typed_value_support` and `typed_return_excludes_resource` establish support bounds under their typing premises; they do not supply general Ash capture inference. |
| Completion cannot leave retained references | [Access](../direct-effects/one-shot/Access.lean), [one-shot proof status](../direct-effects/one-shot/README.md#current-proof-status) | `access_run_no_completed_retained_reference` excludes completed owners from retained-frame dependencies, including dormant captures, for the closed locally checked run and initial access/ledger premises. Reuse the invariant; do not infer arbitrary implementation coverage. |
| Capture, resume and discard preserve support | [OneShot](../direct-effects/one-shot/OneShot.lean), [kernel guide](../direct-effects/one-shot/KERNEL.md) | `capture_wellFormed`, `resume_wellFormed` and `discard_wellFormed` preserve the annotated model's support and ownership relationships. `captured_private_access_cannot_cross` separately protects private captured access from the outside recipient. Discard has a separate `Discardable` premise. These are one-shot results. |
| Linear, affine and unrestricted captures/arrows | [DN-0038: usage permissions](../DN-0038-resource-properties-and-mutable-variable-usage.md#usage-permissions), [composition and inference](../DN-0038-resource-properties-and-mutable-variable-usage.md#composition-and-inference), [comparison in this record](#linear-and-affine-types-arrows-and-captures) | Existing design separates argument use, closure permissions, captured authority and completion. Its general usage/capture rules remain exploration and proof obligations; ordinary duplicable access does not duplicate an owner. |
| Resource types, capability interfaces and impls | [DN-0063: no special resource construct](../DN-0063-resources-through-typed-capabilities-and-handlers.md#working-direction-no-special-resource-construct), [capability decomposition](../DN-0063-resources-through-typed-capabilities-and-handlers.md#capability-decomposition-and-access-polarity) | Existing comparison uses ordinary representations and interface relations; no example establishes a primitive resource kind necessary. Invocation requirements, retained service instances, backing, access and release are distinct relationships. |
| Placement selection and lifetime-indexed heaps | [DN-0055: sequential placement inference](../DN-0055-algebra-of-regions-lifetimes-and-ownership.md#sequential-placement-inference), [state and reclamation](../DN-0055-algebra-of-regions-lifetimes-and-ownership.md#state-and-reclamation) | Existing candidate selects an admitted enclosing region before allocation from construction and required-use constraints. It does not relocate afterward or extend captured dependencies. Lifetime-indexed heap/stack composition is continuing exploration, not a consequence proved by this heuristic. |
| Finite region/control preservation | [Lexical-region model](../lexical-regions/README.md#modules-and-invariant), [correspondence and assumptions](../lexical-regions/correspondence.md) | Retained `transition_coherent_preserves` and `trace_coherent_preserves` preserve the aggregate `Coherent` invariant from concrete updates and local guards. Historical model controls cover capture/resume/discard, closure residency, dependency-sensitive views, cleanup and bulk close. Source/Core admission and physical allocator behavior remain premises; this does not prove the managed replacement. |
| One-shot versus reusable support | [Multi-shot structural witnesses](multishot-structural-witnesses.md#bounded-replay-evidence-experiment), [MultiShotWitness](MultiShotWitness.lean) | `replayable_all` covers every finite reply list; `same_interface_different_support` gives same-shaped captures with different replay support. The counterexample is relative to its Boolean owner model, not a universal prohibition on replay with resources. |
| Lending exclusive authority during replay | [Replay lifecycle model](GenericReplayLifecycle.lean), [parametric transfer laws](GenericLifecycleTransferLaws.lean), [replay support](replay-support-and-interpreters.md#1-replay-changes-the-support-state) | `relocate_refs_live`, `retained_return_restores_owners` and `lending_return_close` give existing checked relocation/restoration results under their reference, branch and framing premises. The template can lose access while the branch holds authority. These toy models omit real lifetimes and full access permissions; they are not general linear/affine Ash typing results. |
| Repeated replay with captured cleanup | [Single-cleanup preservation](single-cleanup-preservation.md#bounded-proof-experiment), [SingleCleanup](SingleCleanup.lean) | `step_preserves`, `reachable_invariant` and `completed_trace` establish the model invariant, fresh branch/rebinding behavior and the ordered `n + 1` cleanup events for finite sequential replay plus close. Resource-specific realization and compatible interpreters are assumed. |
| Policy, aliases and residual demand | [Generic witness evidence](generic-witness-calculus.md#6-evidence-experiment-and-retention), [regular policies](GenericRegularPolicy.lean) | Existing checked sublemmas cover finite alias coherence, derivatives, policy coverage and strict schedules; a finite automaton recognizes all finite `R* D F` traces. Policy coverage alone does not establish progress or actual support. |
| Composing captured support and closing interpreters | [Generic support composition](generic-support-composition.md#5-conditional-composition-and-preservation), [replay support and interpreters](replay-support-and-interpreters.md) | Conditional preservation and schedule derivations already identify coverage, interference, authority, freshness, framing and interpreter premises. Reuse them as the contract boundary; their construction from general Ash remains open. |
| FFI, allocator contracts and isolation | [Lexical-region assumptions and isolation countermodel](../lexical-regions/correspondence.md#omitted-isolation-countermodel-outside-the-admitted-module-contract), [current foreign boundary](../../../spec/static-semantics.md#source-foreign-declarations) | The countermodel shows that per-owner checking cannot certify a provider that releases another owner's backing. Native signature/behavior assertions remain trusted in current Ash. An interface implementation or ordinary method type does not prove them. |
| Checked facts and independent Core validation | [DN-0059: proposition facts](../DN-0059-compositional-contracts-and-evidence.md#subject-indexed-proposition-facts), [AD-0007](../../decisions/AD-0007-typed-core-dialects.md) | Subject-indexed witness validation is exploratory; independent validation is accepted architecture. Established constituent facts can be reused, while changed composition, evidence authenticity and explicit assumptions still need checking. |
| Capture-derived continuation permissions | [Structural capture typing](#structural-capture-typing), [DN-0038 usage permissions](../DN-0038-resource-properties-and-mutable-variable-usage.md#usage-permissions), [captured support composition](context-support-and-close.md#3-compositional-derivation) | The continuing design seeks general inference and validation rules deriving continuation permissions from captured support. The conservative move-capture rule below specializes existing contraction/weakening distinctions; its general typing and preservation bridge remains to prove. |
| Separation logic and scope/context modalities | [Logical foundations to compare](#logical-foundations-to-compare), [DN-0064 modal account](../DN-0064-logical-account-of-ash-effects.md#contextual-modal-account) | Investigate ownership composition, lexical validity and suspended computation requirements. Existing Ash support proofs remain reusable; no particular separation logic, modality or combination is selected. |
| Current capability gaps and route to complete typing | [Assessment and replacement criteria](#assessment-from-current-ash-to-type-system-verification), [existing fact catalogue](../effects-resources/first-slice-facts-and-obligations.md) | The 2026-11-12 assessment distinguishes current expression, dedicated checking and model evidence, then judges the typing additions and the condition for retiring each check. The destination is all required verification expressed by typing rules. |
| Common judgments and early close | [Candidate typing fragment](common-typing-judgments.md#judgment-basis), [live authority](common-typing-judgments.md#lexical-validity-and-live-authority), [F01–F23 dispositions](common-typing-judgments.md#disposition-of-the-current-fact-inventory) | The first derived fragment separates lexical parameters, evolving authority, qualified values and protected frames. It includes early close; general inference, substitution, loans, outcomes and runtime realization remain open. |
| Explicit linear token evaluation | [Evaluation and transfer limits](explicit-linear-token-evaluation.md), [protocol](ExplicitTokenProtocol.lean), [demand checker](ExplicitTokenDemand.lean), [control](ExplicitTokenControl.lean) | Checked sequential primitive transitions derive ready-close/no-stranded completion without a global close guard. The demand checker is exact for normal syntactic paths; concrete traces project to existing GenericMode. Source realization, native conformance and full compiler correspondence remain open. |
| Qualified capture and fresh native authority | [Selected bounded contract and results](qualified-capture-and-fresh-authority.md), [QualifiedCapture](QualifiedCapture.lean), [QualifiedCaptureExecution](QualifiedCaptureExecution.lean), [CP-0032 extension](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-qualified-capture-and-fresh-authority-slice) | The finite sequential model derives capture partition, support/unique-owner preservation and actual completion before retirement, with inhabited L/A/U replay. Distinguish type names, support and authority. General source/Core inference, alias-safe full callable contracts, native physical realization and all-outcome cleanup remain separate bridges. |
| Ordinary successor replay and started pruning | [Control contract and fixture map](ordinary-continuation-control.md), [OrdinaryContinuationControl](OrdinaryContinuationControl.lean) | The checked kernel connects one prefix read, arbitrary finite replay, preservation of the actual saved L action, settlement and release in one run. Demand substitution, framed ownership and result partition have explicit finite-model premises. Fixed ordinary Source/native examples supply separate evidence; no theorem proves full Ash inference, arbitrary callback identity or compiler/native correspondence. |
| Symbolic support validity after a call | [Call-result gap and repair](ordinary-continuation-control.md#contract-and-gap-checkpoint), [qualified value judgment](../../../spec/static-semantics.md#qualified-values-and-lexical-authority) | Authenticated declared results establish normal-return validity after the call's checked transition and frame; they do not establish empty support, apartness or new permission. Changing phases invalidate earlier symbolic facts and branch joins intersect them. Generic captured values still require expressible retained-support contracts. |
| Generic actual capture, substitution and full Names carriers | [Selected generic/coroutine contract](generic-capture-and-coroutines.md), [GenericCaptureSubstitution](GenericCaptureSubstitution.lean), [proof evidence](../../../target/codex-generic-capture/verification/proof/contract-and-evidence.md) | Forty-five new checked theorems derive typed environment closing, support instantiation, independent Names carriers, current capture-entry validity and fixed-U actual restrictions. The grammar has no lambda invocation, effect or phase operation; ordinary coroutine/native execution and compiler correspondence require separate evidence. |
| Raw generic callback bounds versus stored job environments | [Projection inference boundary](generic-capture-and-coroutines.md#projection-instantiation-boundary), [recursive job adaptation](generic-capture-and-coroutines.md#existing-recursive-jobs-retain-their-full-environments), [CP-0032 realization contract](../../proposals/CP-0032-row-indexed-handler-contexts.md#selected-private-projection-inference-contract) | A full-result callback can spell existing support(A), but implicit actual inference needs private deferred projection and authenticated discharge. Void jobs retaining H/P instead use complete ordinary environments. Six fixed-U Sequential sorting/minimax/pruning programs preserve their oracles in staged evidence; generic linear jobs, all implementations and compiler correspondence are not proved. |
| Contextual returned callbacks versus higher-order row inference | [Paired row limit](../../../target/codex-generic-capture/verification/nested-row-limitation/receipt.json), [recorded disposition](generic-capture-and-coroutines.md#projection-instantiation-boundary) | The directly context-checked generic factory executes to 42. The older returned-callback probe exposed expected DefaultAlloc versus found pure row under the former allocation expansion. That is historical evidence at its recorded pin, not a current failure claim or general row theorem. Ordinary managed construction removes that implicit member; general higher-order row conversion is not established by the old receipt. |
| Source projection debts and publication | [Consumer/publication boundaries](generic-capture-and-coroutines.md#canonical-consumer-and-publication-boundaries), [private realization contract](../../proposals/CP-0032-row-indexed-handler-contexts.md#selected-private-projection-inference-contract) | Solved debt entries do not normalize old method snapshots automatically. Every retained metadata root must be discharged before publication. Failure must preserve selected occurrences and retry obligations while retaining the spent work prefix. Pure relocation cannot repair a leaked private marker. |
| Source support kinds and hidden occurs edges | [Selected kind/occurs boundary](../../proposals/CP-0032-row-indexed-handler-contexts.md#source-private-support-kinds-and-occurs-dependencies), [measured inference path](generic-capture-and-coroutines.md#complete-inferred-callables-before-committing-their-expected-type) | An issued support marker may borrow kind Type only from its exact registered inference actual and only in metadata. Source occurs checking follows that debt edge; a marker cannot hide a recursive solution. Genuine formal registries and canonical Core remain strict. This compiler bookkeeping is not covered by the bounded Lean substitution proof. |
| Qualified candidate heads versus projected ordinary requirements | [Contextual inference/head comparison](generic-capture-and-coroutines.md#contextual-inference-and-qualified-heads), [27 pinned probes](../../../target/codex-generic-capture/verification/consumer-probe/cases/measurement-report.md) | Explicit qualified candidate heads need coherent post-substitution matching and overlap; an empty support bound already exposes the earlier admission restriction. Ordinary nominal/generic candidates have a separate Source requirement-instantiation debt path. Annotated patterns pass; bounded-graph activation also makes ordinary unannotated Plain patterns require context before generalization. The standalone Plain positive does not establish the same result in that graph. These are separate from native execution or compiler correspondence. |
| Generated constructor liveness | [Callable contracts](qualified-capture-and-fresh-authority.md#three-distinct-contracts), [proof boundary](qualified-capture-and-fresh-authority.md#mechanized-results-qualified-capture-experiment), [finite execution](QualifiedCaptureExecution.lean) | Packing preserves actual fields and ownership; `typed_step_supported_result` and `live_identity_contract` justify unchanged liveness for each concrete retained scope. Extracting the complete constructor contract from authenticated nominal support, symbolic `support(A)` and Source/Core realization remain correspondence obligations. |
| Hidden nominal Names versus retained support | [Qualified formation boundary](qualified-capture-and-fresh-authority.md#live-support-and-the-outside-frame) | A lexical newtype can hide S in a closed callback contract while its retained support is empty. A changing contract naming that type still needs apartness from S. Existing local-newtype nonescape does not establish this conservative formation rule. The bounded implementation refuses hidden lexical dependencies; general nominal Names transformation or finite expansion remains required. |
| Local nominal free Type formals versus explicit actuals | [Three-route factory comparison](generic-capture-and-coroutines.md#local-nominal-actuals-and-lexical-names) | A support header reaches a separate Names refusal when local nominal definitions hide free A outside their own formals. Ordinary `Outer<B>`/`Inner<B>` actuals retain A explicitly and all three staged public routes return 42. This selects a representation under existing rules, not a new abstract Names projection; product/transform evidence remains separate. |
| Inferred captures versus provisional expected arrows | [Measured nested-function gap](generic-capture-and-coroutines.md#complete-inferred-callables-before-committing-their-expected-type), [selected completion contract](../../proposals/CP-0032-row-indexed-handler-contexts.md#completion-of-inferred-callable-metadata) | Private support debt discharges to support(A), but eager bare-arrow exposure leaves the expected root stale. Delay only the genuine unsolved root's commit until ordinary unification with the complete callable; preserve written contracts, rows and final checking. This is Source sequencing, not a new canonical form or a proved compiler inference theorem. |

For the current product rules, consult the linked specification rather than
promoting these model results or candidate rules into language authority.
For branch-local implementation extent and exact pins, use the
[worktree catalogue](#worktree-catalogue).

## Current semantic and implementation boundaries

Current Ash combines ordinary interface methods with separate effect,
dependency and control checks. The relevant distinctions are:

| Boundary | Current fact and source | Redesign question |
| --- | --- | --- |
| Requirements versus execution | [Exact rows](../../../spec/static-semantics.md#computation-types-and-effect-rows) bound effect instances; they do not describe request order, actual captures or handler activations. | Which information belongs in types, constraints, values or operational semantics? |
| Operation versus interpretation | [Effect rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#effects) type requests separately from nearest exact handler selection and deep restoration. | Choose the replacement's selection and restoration semantics explicitly; current behavior is a comparator. |
| Ordinary function versus continuation | Current clauses have hidden, nonescaping, once-consumed capabilities; ordinary arrows are duplicable values. | Express each admitted continuation policy and its captured support without a separate per-effect checker. |
| Access versus ownership | [Resource rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cells-and-resource-dependencies) distinguish duplicable access, unique scope release and actual dependencies. | Which general properties remain useful after deleting the APIs? |
| Permission versus completion | [Cleanup](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cleanup-actions) owns an invocation obligation; running cleanup cannot be abandoned. | What permits dropping control, and what must dropping execute or transfer? |
| Type versus retained support | Closures, evidence and mutable contents can carry dependencies absent from ordinary exposed types. | Produce sufficient contracts across opaque calls, data and module boundaries. |
| Construction versus service API | Ordinary managed construction uses actual prepared persistent backing, without an Ash allocation service; actual fields/captures and explicit Scope obligations remain. The [former Region contract](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#lexical-regions-and-construction-dependencies) is historical. | Later resource replacement does not require a successor region API. |

The compiler's [EffectOperation](../../../src/core/effect.rs) has 19 variants:
`Request`, `Handler`, `Resume`, `Discard`, `Cleanup`, `Registration`,
`Resource`, `Store`, `RetainedRoot`, `Retain`, `Continue`, `Network`,
`Region`, `RegionAllocate`, `RegionValueRequest`, `RegionBuffer`,
`RegionTuple`, `RegionClosure` and `NativeInterpret`.
This is an implementation inventory, not a lower bound on a replacement.

Ordinary [interface elaboration](../../../spec/elaboration.md#interface-evidence-lowering)
already turns constraints into method-function parameters and applications.
Cell Provider evidence remains sealed, and capture/completion obligations are
checked separately in [source elaboration](../../../src/elaborate.rs), shared
[capture analysis](../../../src/core/capture.rs) and independent
[Core validation](../../../src/core/validate.rs). An ordinary-looking API does
not establish that its guarantees arise from ordinary type rules.

[AD-0007](../../decisions/AD-0007-typed-core-dialects.md) requires independent
validation after construction and transformation. It does not require these
19 forms or repeated inference over already certified constituents. A new
composition still needs validation against its constituents' authentic
contracts. The redesign must explain the trust and invalidation boundary.

## Design and proof catalogue

| Study | Transferable result | Limit |
| --- | --- | --- |
| [DN-0038](../DN-0038-resource-properties-and-mutable-variable-usage.md), [DN-0055](../DN-0055-algebra-of-regions-lifetimes-and-ownership.md) | Separate use, access, ownership, lifetimes and storage policy; compare affine/linear restrictions and mutable access. | Exploratory property maps, not adopted general usage or borrowing rules. |
| [DN-0059](../DN-0059-compositional-contracts-and-evidence.md), [DN-0060](../DN-0060-typed-data-and-control-roadmap.md) | Identify boundary contracts for dependencies, control, completion, state observations and compositional checking. | Subject-indexed facts, their validation, erasure and reuse remain proposed. A declared fact does not validate itself. |
| [DN-0061 audit](../effects-resources/first-slice-catalogue-and-map.md), [rule-resolution ledger](../effects-resources/first-slice-rule-resolution.md) | Detailed current rules, producers, consumers and failure cases. | The ledger explicitly retains design gaps. Its old narrow slice and resource migration do not bound this redesign. |
| [DN-0063](../DN-0063-resources-through-typed-capabilities-and-handlers.md), [CP-0032](../../proposals/CP-0032-row-indexed-handler-contexts.md) | Explicit service values, ordinary interface evidence and CPS; distinguish invocation requirements, retained services and backing validity. | Missing general usage, lifetime and completion contracts. Worker/`Comp` assumptions are withdrawn. Proposed capability rows are not established as necessary. |
| [DN-0064](../DN-0064-logical-account-of-ash-effects.md), [credibility assessment](credibility-assessment.md) | Separate computation requirements from delimited contexts. Seven recorded operation-tree/Ash comparisons discriminate several incorrect control readings. | Untyped host callbacks and returned-value comparisons; resources, allocation and full trace equality are excluded. No general typed translation or Ash simulation. |
| [One-shot kernel](../direct-effects/one-shot/README.md#current-proof-status) | Constructive admitted-state preservation, progress and fuel-bounded execution in its annotated model; exact capture, restoration and ownership accounting. | Not arbitrary raw-step preservation, termination or compiler correctness. Multi-shot and escaping control are excluded from that model. |
| [Generic witnesses](generic-witness-calculus.md), [guarded use](guarded-use-derivation.md), [regular policies](GenericRegularPolicy.lean) | General use-policy inclusion, alias coherence, residual languages and finite-state recognition of all finite `R* D F` traces. | Recognition does not produce actual capture support, synchronized demand or an available execution step. Finite trace lists do not cover the whole unbounded policy. |
| [Replay and interpreters](replay-support-and-interpreters.md), [completed products](completed-product-traces.md) | Bounded lending, restoration, transfer and close models; counterexamples for stale demand, branch identity and reference safety. | Conditional component contracts, supplied paths/replies and framing premises remain. No extraction from arbitrary checked Ash or complete product soundness. |

The current [specification](../../../spec/README.md) also rules out treating
experimental `ResourceApply` and resource-declaration carriers in the
implementation as an existing general resource language.

## Worktree catalogue

Pins identify inspected snapshots, not fresh build results. Paths below are
worktree names; inspect a retained file with `git show PIN:PATH` when needed.

| Worktree and exact HEAD | Classification and transferable evidence | Exclusions |
| --- | --- | --- |
| `ash-lang-effects-interfaces`, `38692c7b9fdf8d4c20ecdaa9810d42b047c804e5` | Clean frozen TASK-0063 delivery. Bounded ordinary operation/continuation methods, generic adapters, row relay and evidence publication. Caller-context allocation, reply/answer distinction and clause suffixes exposed real bugs. | Whole-task acceptance unchecked. Worker forms add `Done`, `DirectRegion`, `Bind`, `Run`, `Widen`, `Root`, `Project` while old resources remain. Recursion, contextual cleanup, ownership, abstract evidence and native/image consumers remain incomplete. Reuse cases and repairs selectively. |
| `.worktree/core-alignment`, `657f6c0c3d674cd09802bb555f25364f1acfac68` | Clean branch-local observer and correspondence experiment. Actual Rust-loop traces exercise exact prefix restoration, cleanup ordering, dynamic identity and fallible preparation. | General Core admission and execution simulation open. Target excludes multi-shot and other broader features. HEAD checkpoints two unverified draft Lean files; constructor checking remains 14/16. |
| `.worktree/proof-coverage`, `eb8fc7e9b317eba208c14ea25397a4fcbbf4f334` | Clean catalogue distinguishing calculus theorems, conditional Core results, finite examples and Rust observations. | Covers older Core snapshot `985caff50223a146f7b3ce6d0be9c0d71060bdd0`; counts measure an inventory. It expressly reports no full Ash implementation coverage. |
| `.worktree/proof-tooling`, `fad115a1fcd2f5868810a7a0aa55ec8edc48dc64` | Clean tooling study; bounded builds and authenticated receipt reuse already adopted through `3bce540282a686c2a69ac5e9ca76c6a7e34f9a65`. | Main has later changes. Reuse current tooling, not an old checkout or its performance numbers as a forecast. |
| `ash-lang-task-0068`, `476b5ca9e4b4c7fdfacf7baa27e43094d8551d9b` | Partial declaration-macro implementation. Protected syntax, collection and identifier-template paths have component/driver evidence. | Untracked `tests/declaration_type_capture.rs` is outside the pin. Committed public expansion rejects non-identifier captures and procedural implementations. Full derives, quotes, escapes and generators are not demonstrated. |
| `.worktree/expression-macro-delivery`, `5852a97775d284ab186db9ef264ac094f61d429a` | Clean ancestor of Main; integrated expression-macro evidence. | Not an outstanding semantic implementation. |
| `t3-52b7133d`, `f63d7a1e809043ddecaf8d619a0805c9f5759afe` | Clean ancestor of Main; retained declaration-macro proposal/planning study. | Not a second unmerged implementation. |

The [current task index](../../tasks/README.md) pauses TASK-0063 and assigns
replacement delivery to [TASK-0065](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md),
starting with the 2026-11-12 nominal-usage slice after explicit token evaluation.
Old branch-local task status does not override that disposition. The
[macro task](../../tasks/TASK-0068-top-level-declaration-macros.md) prohibits
effects redesign inside macro implementation; generated code goes through
ordinary semantic checking.

## What an expressibility claim must establish

Use four separate questions: can ordinary terms implement the behavior; can
types distinguish permitted clients; can elaboration preserve the intended
behavior; and can each compiler consumer validate the relevant contract?
Success at one does not establish the other three.

Start from a named fragment of current Ash: ordinary nominal data/newtypes,
tuples, first-class functions, rank-1 schemes, fixed higher kinds, interfaces
and their method-local parameters. Explicitly list any use of legacy rows,
control or resource authority. A CPS signature still containing `! E` has not
demonstrated elimination of the current row mechanism. Source arrows also carry
default allocation today: a resource-free control experiment can assume its
success but cannot claim that allocation has been removed.

| Observation | Supported conclusion | Conclusion not established |
| --- | --- | --- |
| A service method accepts an explicit continuation. | Ordinary application can express an explicit continuation call and remaining method work. | A bare arrow enforces once-only use, nonescape, close or implicit capture. |
| The same arrow permits calling `k` once, calling it twice, or dropping it. | Its current unrestricted rules do not distinguish those uses. Adding an interface name with ordinary methods does not change that fact. | No ordinary encoding can represent the behavior, or linearity is the unique remedy. |
| Two functions have the same public type/row but different capture behavior. | That boundary does not determine the exact capture; see [the opaque-call example](correspondence.md#5-checked-calls-module-boundaries-and-validation). | A conservative contract covering both functions is impossible. |
| Same-typed closures retain different backing. | The exposed arrow omits a relevant dependency; see [correspondence cases](correspondence.md). | A primitive resource kind, capture row or particular lifetime scheme is necessary. |
| A toy owner fails on its second entry. | That owner transition cannot support replay without an additional operation or policy. | All resources forbid multi-shot control; lending, reconstruction or restricted captures cannot work. |
| Current source checking rejects uncertain discard. | The current analysis did not establish the obligation. | The program is operationally unsafe under every possible type discipline. |

For a negative result, specify the fragment, observations, abstraction boundary
and allowed translation. Give a same-typed counterexample or a formal
non-definability argument under those conditions. A counterexample to a bare
interface proves an information gap, not universal non-expressibility.
Every proposed extension must close a named gap with introduction,
elimination, substitution and evidence-validation rules.

## Linear and affine types, arrows and captures

Keep four questions distinct:

1. How does the function body use its argument?
2. How may clients use the function value itself?
3. Which uses can its actual captured environment support, and for how long?
4. How often may control enter an implicitly captured remainder, and what
   settles its support after each entry?

An annotation on an arrow has no fixed meaning until its typing rules answer
these questions. [Linear Haskell](https://arxiv.org/abs/1710.09756) attaches
linearity to argument use. [Affe](https://arxiv.org/abs/1908.09681) provides a
different comparison, including closure multiplicity and borrowing. Neither
notation should be imported without its introduction and application rules.

The following are comparison criteria for structural usage, not chosen Ash
rules. A use may transfer ownership; it need not execute a destructor.

| Regime | Contraction: duplicate a binding | Weakening: omit a binding | Capture consequence to investigate |
| --- | --- | --- | --- |
| Unrestricted | Permitted. | Permitted. | Ordinary unrestricted reuse requires compatible captured authority; copying a reference is different from copying its owner. |
| Affine | Forbidden. | Permitted. | Moving an affine value into a closure must not make it duplicable. Dropping that closure needs no use-count proof, but may still need resource completion. |
| Linear | Forbidden. | Forbidden. | Moving a linear obligation into a closure must preserve exactly one discharge or valid transfer on admitted completion paths. Merely consuming the closure's name is insufficient. |

For a simple move-capture discipline, a closure capturing a linear owner cannot
be freely duplicated or silently dropped; a closure capturing an affine owner
cannot be freely duplicated. This is a baseline to compare, not a universal
law that forbids borrowing, explicit duplication witnesses, state-threading or
other justified protocols. Capturing unrestricted access to a scope still
retains a lifetime dependency. Usage and lifetime are independent obligations.

The comparison must cover these rules and counterexamples:

- **Closure introduction and partial application:** split or account for the
  environment; propagate restrictions through tuples, recursive closures,
  interface dictionaries, returned functions and stored callbacks. A method
  adapter must not erase the restrictions on its captured evidence.
- **Application and higher-order use:** distinguish a function consuming its
  argument once from a client consuming that function once. A function can use
  each argument linearly yet remain reusable when its environment permits it.
  Conversely, a closure can have an unrestricted parameter while consuming a
  captured owner and therefore require restricted use as a value.
  Repeated sequential invocation can also be permitted without permitting
  independently usable copies or reentrant invocation.
- **Branching and substitution:** exclusive branches are alternative paths,
  not sequential duplication. Substitution must preserve usage accounting and
  environment restrictions; aliases share authority rather than reset budgets.
- **Continuation capture:** include pending control, held owners, retained
  evidence, handlers and completion actions, not only syntactically free value
  variables. An implicit capture needs the same protection as an explicit closure.
  A helper can request an operation before its caller's one textual use of an
  owner: replay then executes that use twice, while abort executes it zero times.
- **Multi-shot use:** calling the saved remainder again can repeat use of its
  environment. Require reusable support or an explicit sound protocol for each
  branch; copying memory does not duplicate ownership. Sequential replay,
  overlapping replay and rollback are separate choices.
- **Discard:** affine weakening alone does not run cleanup. A linear token can
  instead be consumed by an admitted close operation, but close's effects,
  interpreter validity, order and residual obligations need checking. A linear
  capture may expose a separate discard operation only with those premises.
- **Termination:** a linear discipline can prevent silent loss on admitted
  completion paths without proving that a divergent computation ever closes.
  Separate safety, eventual completion, external interruption and totality.

[Soundly Handling Linearity](https://arxiv.org/abs/2307.09383) supplies a
particularly relevant warning: value linearity must interact with control-flow
linearity when handlers duplicate or discard a captured continuation. Its
qualified-type calculus is a comparison for shared usage constraints, not a
proof for Ash. The existing [multiplicity study](multiplicity-and-witnesses.md)
likewise distinguishes body demand, operation permission and actual support.

## Assessment from current Ash to type-system verification

The 2026-11-12 clarification makes the destination explicit: all required
effect/resource verification must be expressed and justified in the type
system. Current Ash is an intermediate state. Its dedicated continuation,
dependency and completion analyses are evidence and possible implementation
material, not the intended permanent verification boundary.

Here, the type system includes general judgments about contexts, usage,
lexical scope, computations and checked evidence. The target does not require
encoding every fact as an ordinary monotype or inventing a constructor for
every existing check. Source inference derives the information and obligations;
typed Core retains enough to check new composition using established constituent
judgments. A private behavioral graph or a trusted Boolean permission alone
does not satisfy that target.

### What is available now

Ordinary nominal types, functions, tuples, interface relations, implementations
and explicit service values already express bounded CPS programs. A method
accepting `Int -> Int` can ignore that continuation, call it once or call it
twice without changing its ordinary signature. That demonstrates control-flow
expression, not verification of those different policies. Method-local type
parameters supply some answer polymorphism; stronger quantification is not yet
established as necessary.

Current declared effects already have result and row typing. Hidden handler
continuations have a specific input/answer/row contract, structural once-only
completion and checked discard. They are not ordinary source values, and their
general capture, dependency and completion obligations still depend on dedicated
rules and analyses. Multi-shot invocation of that hidden capability is absent.
Existing local nominals and scoped evidence express some identity and scope
relationships, while general usage- and capture-polymorphic contracts remain
missing.

The [facts catalogue](../effects-resources/first-slice-facts-and-obligations.md)
F01–F23 and the [rule catalogue](../effects-resources/first-slice-catalogue-and-map.md)
E1–E10/R1–R10 remain the detailed before-state inventory. The following
assessment groups the missing general capabilities; it does not duplicate or
replace that inventory.

### Gap judgments

| Area and current boundary | Required type-system capability | Assessment and existing basis |
| --- | --- | --- |
| Operation signatures, exact requirements and interface evidence: already typed, but split between effects and ordinary interfaces. F01–F05. | An ordinary capability/interface contract whose introduction, application and interpretation rules establish the selected effect semantics and requirements. | Reuse existing identity, kind, row and evidence rules where they apply. An ordinary CPS call is expressible now; complete general capture/handling correspondence is not. Making `EffectRow` an interface argument is one possible representation, not an established requirement. |
| Function/continuation value use: ordinary values are unrestricted; hidden capabilities have special structural use checks. F07–F08. | General context splitting, moves, contraction, weakening, branch joins and substitution for linear, affine and reusable values, separately from argument use per invocation. | Required for the requested static distinctions. DN-0038 already supplies the comparison and cases; the general source rules are not implemented or proved. Usage kinds, qualified arrows and binding annotations are alternatives to assess. |
| Retained support and lexical validity: actual dependencies are analyzed but ordinary exposed arrows can hide them. F13–F15, F19, F23. | General capture/dependency contracts and lexical validity constraints, preserved by functions, aggregates, selected evidence, abstraction and scope exit. | Required for compositional verification. Reuse `typed_value_support`, scope-exclusion and retained-reference results. Scope parameters, capture-qualified arrows and contextual judgments are possible presentations; a new resource kind is not established as necessary. |
| Latent control across calls: a helper can request an operation that captures its caller's obligations without storing them. F06, F09–F12. | Callable and operation contracts carry the relevant control-use constraints. Request typing checks the actual continuation support against the admitted handler policy; opaque calls preserve those constraints. | Essential beyond value-usage checking. Reuse current control-summary counterexamples and exact-selection results. An effect label alone omits the relationship. The general contract producer and substitution/composition rules remain open. |
| Capture transfers authority: current special capture rules preserve actual cuts and owners. F09–F10, F14, F19. | Capture introduction splits/transfers the restricted context and derives continuation permissions from complete support; invocation checks and preserves the resulting contract. | Existing one-shot support and ownership theorems are reusable evidence. Permission intersection is a conservative move-capture bound; deriving complete support and compatible composition from general typing is the missing bridge. |
| Abandonment and completion: current discard invokes specialized ownership, interpreter and cleanup checks. F11, F20–F22. | Typed elimination/close contracts account for effects, ordered completion, running phases, result dependencies and surviving interpretation. Structural weakening remains distinct. | Necessary whenever abandonment performs required work. Reuse `discard_wellFormed` and cleanup/interpreter counterexamples. Affinity alone does not discharge this gap; neither a universal Resource interface nor a new close primitive is yet forced. |
| Multi-shot support: ordinary CPS can call a function repeatedly; safe retained-control replay is not a general current type contract. | A replay and settlement contract preserves support after each admitted entry/return, including authority and dependencies transferred to answers. | Must be designed with one-shot/discard from the start. Existing lending, residual-policy and cleanup models provide bounded results. Repeated invocation need not duplicate the owning template: consuming state succession or borrowing may express the protocol. A duplicable arrow alone is insufficient. |
| Implementation laws and witnesses: method types establish their stated callable contract, while stronger laws and FFI behavior need justification. | Rules for checking the law actually required, tying evidence to its subject and preserving premises. Foreign assumptions remain explicit until discharged. | Needed for each law on which typing relies. Ordinary typing may prove some laws; other cases may need restricted certificates, semantic witnesses or admitted primitive contracts. A general dependent type system or proof language is not yet justified. Merely asserting a fact is insufficient. |
| Publication, linking, transforms and independent Core checking: facts already cross these boundaries, sometimes through private summaries and reconstruction. | Complete scoped typing interfaces, authentic evidence, substitution/relocation laws and validation of new compositions without reopening unchanged constituents. | Required to replace all mandatory in-scope reconstruction. Reuse AD-0007 and existing summary/evidence mechanisms. An annotation alone does not prove its producer or consumer correct; source-to-Core and runtime correspondence remain obligations. |

Current builtin cell, Store, Network and other resource-specific contracts
are removal inputs, not a list of capabilities to rebuild. F13–F19 contain
both API-specific facts and transferable ownership/dependency observations;
classify those separately. Backing validity and construction remain relevant
where the replacement retains stored values. A lifetime-indexed heap/stack
selection algorithm is future work, not a prerequisite to establish the basic
effect typing rules.

### Recommended route and replacement criteria

The [common typing record](common-typing-judgments.md#state-of-the-four-step-route)
tracks the work now underway against these four steps. It contains candidate
rules and derivations, rather than an implementation acceptance receipt.

The strongest starting candidate is a general substructural typing discipline
with lexical capture/dependency contracts. It addresses demonstrated gaps
without first selecting a resource kind, dedicated continuation constructor,
worker representation or general proof language. Separation logic and contextual
modalities should be assessed as foundations for those rules, using the
existing results indexed above. This is a design recommendation, not acceptance
of a particular calculus.

1. **Define the common judgments and interfaces.** Include value use, argument
   use, lexical validity, captured support, computation requirements and
   completion. Give introduction/elimination rules for functions, data and
   evidence, alongside operation and continuation rules. Design all three
   continuation policies and reusable-template settlement together. A prior
   slice's opaque function/data boundary can consume established facts, but
   cannot establish missing producers by leaving them outside the slice.
   Readiness: every fact used by a composition has an identified typing rule,
   subject, scope and premise; unsupported cases remain explicit.
2. **Derive and justify the rules from the existing evidence.** Reuse positive
   and negative cases and model theorems before adding experiments. Establish
   substitution, context splitting, lifetime preservation, safe capture,
   admissible replay and completion for the selected calculus. Relate source
   inference to those judgments and the judgments to operational behavior.
   Readiness: preserved premises and uncovered cases are explicit; a one-shot
   theorem is not counted as a proof of the multi-shot rule.
3. **Specify the complete Core boundary and consumer dispositions.** For each
   existing F/E/R obligation, name its typing producer, retained judgment and
   consumers. Decide which builtin-specific obligations disappear with removal.
   Independent validation checks the new composition's rules and evidence.
   Readiness: each mandatory analysis query is either justified by a typing
   derivation, removed with its semantic consumer, or explicitly still open.
4. **Implement connected subsets and retire the displaced checks.** A first
   implementation may admit fewer policies than the design. Each supported
   subset must reach real source, imported/opaque calls, Core validation and
   execution. Remove a legacy check only after its retained obligation has a
   sound typing replacement at every actual consumer, or its API/semantics has
   been deliberately removed. Record unsupported design scope; do not call a
   partial subset the ultimate result. Add surface macros over the checked base.

The final acceptance condition is stronger than ordinary examples typechecking:
every retained static effect/resource obligation follows from the type system,
and no required safety decision is delegated to an unexplained parallel
verifier. The compiler's type inference may still analyze terms to construct
derivations; inference algorithms and formal typing rules are different parts
of that same account. Soundness and compiler correspondence justify the system
rather than being rediscovered per program. Explicit environmental or native
assumptions must never be reported as proved implementation laws.

## Structural capture typing

The requested direction is to make capture itself participate in type inference
and validation. Capturing ownership of a linear value makes the continuation
linear: one use, with ordinary discard forbidden. An affine capture similarly
restricts the continuation to at most one use. This is the conservative
move-capture baseline to derive from the existing
[usage permission table](../DN-0038-resource-properties-and-mutable-variable-usage.md#usage-permissions),
not a newly established soundness result or selected source notation.

Let `Perm(s)` contain the structural rules admitted by a checked support
component `s`. Linear support has neither contraction nor weakening; affine
support admits weakening; unrestricted support admits both. For a capture `K`,
let `S(K)` be its complete captured support: moved values, retained method
evidence, saved frames and any owned completion obligations. A candidate
structural rule must satisfy:

```text
Perm(K) subset_of intersection(Perm(s) for s in S(K))
```

This bound means that duplicating or dropping the continuation must be
permitted by every component it retains. Under ordinary move capture and the
three listed classes, it gives these conservative classifications:

| Captured support | Continuation-value classification |
| --- | --- |
| Any linear component | Linear: one use, no structural discard or duplication. |
| No linear component, at least one affine component | Affine: at most one use, no duplication. |
| Only unrestricted components | Unrestricted reuse is possible, subject to the typed control contract. |

The annotation concerns the continuation value's use, separately from how one
invocation uses its reply argument. Capture transfers the moved restricted
context into the continuation; the surrounding computation cannot retain an
independently spendable copy. Capturing a borrowed or mediated access value
instead uses that value's own checked contract and lexical dependency.

The permission bound is not a sufficient rule for arbitrary support graphs.
Existing [support composition](context-support-and-close.md#3-compositional-derivation)
requires compatible identities, authority, interpreter contexts and dependency
relationships. Those premises must follow from the selected general typing
rules, rather than remain an unspecified extra verifier. The existing
[generic composition derivation](generic-support-composition.md#5-conditional-composition-and-preservation)
identifies the conditional preservation boundary.

Lexical validity is checked alongside usage: every admitted entry and required
completion must remain covered by the captured dependencies' validity. Closure
storage placement cannot lengthen those dependencies. Existing
`typed_value_support`, `capture_wellFormed` and
`access_run_no_completed_retained_reference`, indexed above, supply model
results to reuse when proving this typing bridge.

Ordinary discard here means structural weakening. A separately admitted close
operation would consume a continuation and discharge or transfer every captured
obligation under its own effects and lifetime contract. It would be a consuming
elimination rule, not permission to erase a linear value. Reusable control with
mandatory final settlement also needs a settlement obligation; the three usage
classes alone do not describe that lifecycle. Existing lending and cleanup
results remain the comparison for broader replay policies.

## Logical foundations to compare

Investigate a substructural type calculus with lexical validity bounds, using
the existing support and ownership results as requirements on its rules:

- **Linear and affine structure:** determine context splitting, capture,
  application, branch joins, contraction and weakening. Derive the continuation
  restriction above from typing, and preserve it through substitution.
- **Separation logic:** compare semantic accounts of owned support composition,
  framing, borrowing and scope completion. RustBelt's
  [lifetime logic](https://people.mpi-sws.org/~dreyer/papers/rustbelt/paper.pdf)
  is a concrete comparison for lifetime tokens and temporary ownership, and for
  proving that an implementation satisfies the interpretation of its interface.
- **Contextual modalities:** compare how a suspended computation states its
  required context and how a handler transforms that context. The existing
  [DN-0064 account](../DN-0064-logical-account-of-ash-effects.md#contextual-modal-account)
  and [ECMTT](https://arxiv.org/abs/2103.02976) already supply this comparison.

These roles can be combined. Neither the phrase separation logic nor a modal
symbol selects the desired structural or lifetime laws. In particular, an
affine proof rule must not silently discharge an Ash linear completion
obligation, and a contextual modality does not automatically establish lexical
validity. Select the particular rules against the existing cases and proofs.

The target is that source inference constructs the relevant usage, scope and
context information, and typed Core validates its composition by general rules.
Soundness proofs justify those rules; implementations relying on FFI retain
their stated primitive assumptions. This does not require a general theorem
prover to rediscover semantic soundness for each ordinary program. How much
evidence can be inferred, and which implementation laws need supplied witnesses,
remain separate questions within that target.

## Candidate comparisons

These are investigations to compare before selecting extensions:

| Candidate | What to test first | Cost or limit to expose |
| --- | --- | --- |
| Ordinary explicit CPS and interface evidence | Services and continuations as ordinary values/calls; different reply/answer types, nested handling and post-resumption work. Recommended first baseline. | Current unrestricted types do not establish all usage/lifetime contracts. State answer polymorphism and allocation assumptions; avoid hidden worker conversions. |
| Ordinary operation data and interpreters | Represent a bounded signature as data and interpret it; compare the same control examples. | Open signatures, reply typing, higher-order operations and existential packaging may exceed the selected fragment. Resource support still needs rules. |
| A general typed computation/context calculus | Compare a modal or delimited-control account with the gaps left by the two ordinary encodings. | Requires justified type rules and a translation; do not select primitive capture, resource kinds or proposition registries in advance. |

Compare unrestricted, affine and linear usage within these candidates rather
than equating an encoding with one usage regime. Type-level computation
descriptions do not alone implement external operations or effectful cleanup;
the operational and trusted host boundary must also be explicit.

## Proof obligations and discriminating cases

| Obligation | Required result or witness | Discriminating cases |
| --- | --- | --- |
| P1: type and evidence formation | Well-kinded ordinary contracts; admitted quantification and exact evidence identities. | Reply differs from answer; multiple instances; generic substitution; an attempted unsupported row argument. |
| P2: operation/control correspondence | Defined selection, clause scope, continuation entry/return and restoration order. | Nested same/different operations, clause-local requests, forwarding, work after continuation return. |
| P3: usage and capture | Sound closure/continuation introduction, elimination, substitution, contraction and weakening conditions. | Drop/duplicate/move through aliases, tuples, partial applications, recursion and method evidence. |
| P4: full continuation spectrum | One-shot, multi-shot and discardable contracts in the common account; policy checked against actual support. | Reusable capture; affine/linear capture; two sequential entries; discard before/after replay; no implicit rollback. |
| P5: lifetime and dependency | An opaque contract preserves retained service/backing requirements and admissible escape. | Same arrow with different captures; returned reader; independent snapshot; younger reference in mutable storage. |
| P6: completion and interpretation | Each owned obligation is completed or validly transferred; close uses admitted interpreters and preserves outside work. | Armed/running cleanup; abandoned suffix; removed inner handler with same-instance outer handler; nested close. |
| P7: compositional abstraction | Consumers use sufficient boundary facts without reopening certified constituents; invalid evidence cannot fabricate authority. | Separate modules; higher-order calls; stale observations; changed method body; forged witness. |
| P8: model safety and availability | Preservation plus progress for reachable admitted states, with external premises stated. | Stale demand; reused branch identity; uncovered close; alias coherence; outside framing and live references. |
| P9: compiler correspondence | Typing/elaboration soundness and runtime simulation for the chosen fragment; independent validation after changed composition. | Real source-to-Core-to-runtime path, malformed Core, transforms, serialization and supported host/image consumers. |
| P10: simplification and retirement | Account for every retained/deleted form and analysis by its real consumer; preserve only deliberately selected properties. | Built-in resource APIs absent; no compatibility wrappers required; fewer forms without equivalent hidden special cases. |

An interface-method implementation proves its method type today. A future
law-bearing witness needs a sound derivation, a checkable certificate or an
explicit trust premise tied to the correct subject. Merely accepting an
`impl`, closing a set of Boolean facts, or rejecting contradictions does not
prove its behavioral laws. Conversely, do not require a general proof language
if ordinary typing can establish the needed law.

The existing logical studies often assume total computations, complete support,
sound seed facts or framing. Preserve those premises in every reused theorem.
The common design should distinguish assumptions needed for type safety from
those needed for stronger no-error or eventual-completion claims.

## Proposed investigation order

Use the [recommended route and replacement criteria](#recommended-route-and-replacement-criteria)
as the dependency order. Within that route, compare explicit CPS and bounded
operation-data encodings against the named ordinary-language fragment before
selecting additional forms. Reuse existing cases first. A failed derivation
must identify its missing relationship and abstraction boundary; a proposed
extension must close that gap and have a smaller alternative considered.
P1–P10 above remain the evidence obligations, with source/Core/runtime
correspondence and consumer retirement included in completion.

No implementation estimate is supported before the encoding and rule gaps are
resolved. Counts of Lean modules, passing examples or changed lines do not
estimate that remaining chain.

## Evidence checked in this review

Three parallel read-only investigations inspected current specification and
compiler paths, design/proof boundaries, and worktree source/receipts. Proof
statements and selected counterexamples were inspected; existing recorded
results were not relabeled as fresh verification. No product or Lean build
ran, and no worktree or implementation was changed. This record's verification
covers documentation links, source references and authority boundaries.

Useful external comparisons, in addition to the usage papers above, are
[Effects, Capabilities, and Boxes](https://pl.cs.uni-tuebingen.de/publications/brachthaeuser22effects.pdf)
for captured capability tracking,
[Contextual Modal Types for Algebraic Effects and Handlers](https://arxiv.org/abs/2103.02976)
for effects internal to a type calculus, and
[Typed Equivalence of Effect Handlers and Delimited Control](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2019.30)
for the importance of specifying polymorphism in a typed translation. None
proves an Ash encoding, a necessary extension or compiler-size reduction.

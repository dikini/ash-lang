# Generic captured support and ordinary coroutines

This is the design/experiment contract for the 2026-11-13 user-authorized
generic-capture milestone under [CP-0032](../../proposals/CP-0032-row-indexed-handler-contexts.md)
and [TASK-0065](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md).
The [archived execution plan](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans)
records delivery. This note evaluates when a new type form is necessary.
The preceding [ordinary-control milestone](ordinary-continuation-control.md)
has a separate [accepted local receipt](../../../target/codex-continuation-control/verification/acceptance/final-acceptance.md).

## Question and alternatives

Can generic values be captured, suspended, resumed and settled through ordinary
types and interfaces while preserving their actual use permission, retained
support and lexical Names? First distinguish representation, inference,
annotation expressibility and missing checking rules.

Compare the same operation in three forms:

1. A closure with a written bare `Unit -> A` header. It claims empty retained
   support; refusal alone does not prove a missing language rule.
2. An unannotated closure whose actual captured field has type A. Determine
   whether current inference records `support(A)` and which later consumer
   first refuses it.
3. An ordinary nominal environment `Saved<A>` with an actual A field and closed
   method code taking that environment. Its authenticated nominal actuals can
   carry both support and Names without generic closure capture.

Retain an ordinary representation when it supplies the required abstraction.
Add a general typing rule only for a demonstrated missing contract. Existing
`SupportAtom::TypeParameter` metadata is the first representation to assess;
new support, usage or transition quantifiers are not assumed.

## Required capture contract

Closure creation checks the validity of each actual captured value and
transfers each restricted field once. The stored permission must reflect the
actual fields. The stored support must include their retained support, including
authenticated type-parameter projections; an unknown projection is not empty.
Captured evidence and backing retain their independent obligations.

The latent body receives validity premises justified by its actual captured
fields and ordinary argument on each invocation. It cannot inherit arbitrary
ambient phase or symbolic facts from creation. Invocation still checks the
callable's current support, requirements, phase contract and protected frame.
Changing transitions must not revive stale facts; branch joins retain only
facts established on every arm.

Names are distinct from support. An actual A may be closed code mentioning S
in a latent parameter/result/transition while retaining no S-backed value.
Substituting `support(A)` can therefore erase mention of S. A full stored type
or authenticated nominal actual must expose the actual lexical dependency;
otherwise the bounded rule must refuse it. A support projection alone is not
a general Names transformer or an apartness proof.

The conservative candidate requires free type dependencies of actual captured
fields and latent code to have a surviving full type occurrence in the callable
shape or authenticated nominal actuals, independently of support projections.
For example, `Unit -> A` retains A in its result shape; a void-returning closure
that mentions A only through `support(A)` does not establish that carrier.
This is a formation condition to review and prove under substitution, not a
claim that every occurrence of a parameter has the same information.

Start with existing fixed permissions and identity transitions where they
answer the question. Check the design against L/A/U fields and changing
transitions from the outset. An unrestricted Type parameter does not acquire
permission to accept a linear actual. Abstract-K, usage and chi polymorphism
require separate concrete contracts before implementation.

## Coroutine fixture contract

Coroutines are ordinary effect/interface operations with explicit continuations
or ordinary suspended state. No implicit stack capture, new coroutine Core
form, automatic cleanup, concurrent execution or stack cloning is assumed.
Yield payload, resume reply and final answer may have different types. A
suspension must execute a discriminating prefix before yielding its remainder.

| Case | Required observation or refusal |
| --- | --- |
| Bidirectional yield | Resume supplies a reply; work after resume affects a later yield and the final answer. Observe the exact order, not only a constant result. |
| Multiple yields and method suffix | Two suspension points and work after continuation return distinguish genuine sequencing from unrelated callbacks. |
| Linear suspension | One consuming resume or close; omission, duplication and two separately owned alternative closures reject. |
| Affine suspension | Omission is permitted only for actually discardable fields; omission performs no mandatory completion. |
| Reusable continuation | Enter the same admissible U continuation with different replies; preserve actual captured support on every entry. |
| Started mandatory work | After a real prefix/yield, early close invokes or lawfully transfers the actual saved completion before dependent retirement. |
| Delegation and sequential interleaving | Preserve per-coroutine state, reply routing, suffix order and ownership when another coroutine yields between steps. No overlapping replay claim. |
| Scope and frame boundaries | Reject stale resume, younger escape, support erasure, held supported answers and outside mandatory work across close. |
| Generic environment | Compare scalar, supported View and aggregate captures through an opaque provider; retain actual Names and support after instantiation. |

Tailor the existing [Amb](../../../tests/fixtures/amb),
[minimax](../../../tests/fixtures/recursion-schemes) and
[owned native control](../../../tests/fixtures/continuation-control) examples.
The affine minimax refusal is a discriminator, not a reason to loosen a bare
header. If a safe representation requires an explicit environment, record that
change and preserve the old independent score/trace oracle.

## Proof and connected acceptance

The new proof target is typed environment/value substitution and support
instantiation for the selected fragment, beyond the earlier demand-algebra
substitution. State actual premises for Names coverage, capture validity,
permissions, latent body validity and frame preservation. Map them to the
Source producer, exported summary/import consumer and independent Core checker.
Do not claim full Ash inference or compiler/native correspondence from a finite
model. Reuse earlier ownership/replay proofs only within their stated premises.

The new [GenericCaptureSubstitution kernel](GenericCaptureSubstitution.lean)
now has 45 independently reviewed theorems. Its
[pinned evidence](../../../target/codex-generic-capture/verification/proof/receipt.json)
checks all 236 named theorems across seven files with Lean 4.33.1, warnings
denied and standard axioms only; the inherited 191-theorem sources are unchanged.
Root separately [recompiled the same chain and audited all 236 theorems](../../../target/codex-generic-capture/verification/proof-root-execution/receipt.json)
against the same source pins; both receipts remain immutable evidence.
It derives typed environment closing and all-evaluation preservation for
variables, unit, products, wrappers, let and alternatives, plus support
instantiation, full Names carriers and current-rho capture-entry validity.
The [proof contract](../../../target/codex-generic-capture/verification/proof/contract-and-evidence.md)
maps its producer premises and omissions. There is no lambda invocation,
effect, phase operation or quantified binder syntax in this grammar. The
wrapper is unit paired with payload, not a proof of arbitrary nominal
authenticity. Fixed-U weakening followed by inherited saved-action settlement
does not establish generic changing-phase control.

One connected path must consume the selected generic environment through
ordinary coroutine operations, opaque publication/import, independent Core,
supported transforms and actual source-removed native execution. Preserve the
preceding `(231,20,true)` control as a regression. Positive examples require
paired ownership, scope, metadata and exact/short-budget counterexamples.

The first checkpoint records observed outcomes for the three representations
before selecting a compiler rule. The final checkpoint requires independent
review, updated demonstrated specification, proof evidence, frozen inputs and
seven fresh successful verification stages. Staged probes are disposable;
retain only causal discriminators, the selected fixtures and pinned evidence.
Legacy resource removal is inventoried separately with no replacement built-in
resource API; this milestone does not silently make every future extension a
deletion prerequisite.
The [removal catalogue](legacy-resource-removal-catalogue.md) records that scope.

## Observations and selected rule

The [first pinned representation checkpoint](../../../target/codex-generic-capture/verification/representation-checkpoint/receipt.json)
ran 16 cases through the existing post-gate CLI, without rebuilding or changing
product sources. Its outcomes are:

| Case | Observation |
| --- | --- |
| Concrete scalar | Written closure, inferred closure and nominal environment all execute to 43. |
| Generic A | Written and inferred closures reject as Source ValueUsage; the nominal environment executes to 43. |
| Concrete supported View/aggregate | Bare written closure rejects; inferred closure and nominal environment pass. |
| Generic nominal instantiated with View/aggregate | Both pass while the backing Scope remains live. |
| Latent Names with void result | Inferred closure rejects; nominal actual carrier passes. |

These cases establish useful ordinary environment reuse and a real generic
closure limitation beyond the bare annotation. They do not yet select the
producer repair or justify a Names, usage or phase quantifier. `resume` is
reserved syntax; ordinary methods use `enter`. Parser spelling corrections
were separated from semantic conclusions.
The View/aggregate probes type-check their latent bodies while main returns 1;
they establish Source/Core admission, not native access execution. The connected
coroutine path must execute the selected generic representation separately.

Independent contract review selects fixed-U symbolic capture with unchanged phases,
validated support inclusion and a surviving full-type Names carrier. Unchanged
phases do not remove invocation-time liveness requirements. Latent validity must
come from the actual captures, not the creation context's arbitrary facts.
The [selected transition](../../proposals/CP-0032-row-indexed-handler-contexts.md#selected-bounded-symbolic-capture-contract)
bounds product implementation. The Source producer and independent checking
failures are reduced before editing their consumers.

The concrete rho/identity discriminator exposes a private body-entry/frame
requirement. Combine declared chi with stable live premises derived from
authenticated callable/domain support, adding Live-to-Live only for absent
concrete scopes. Reject conflicting declared prephases; preserve declared
transitions and require every added scope unchanged/live at exit. Keep exact
postcondition-domain checking and the stored chi/equality intact. Symbolic
facts remain justified by actual captured fields and ordinary input, not a
copy of the outer phase context. The paired domain-only identity and secretly
closing-body controls must distinguish this rule from broad postcondition
relaxation.

Raw generic callback publication is a separate expressibility discriminator:
inferring a local closure does not make a bare nested arrow describe its
support. Compare opaque `Env<A>` transport first. If a public raw closure needs
an explicit bound, assess spelling the existing support-projection atom before
adding any quantifier or distinct callable form.

The first broader library run passed 2,011 tests and exposed five pre-existing
bare generic callback headers. The contextual raw-callback inference test needs
to retain its generic T result and open row; an Env rewrite would remove that
specific inference case. The
[selected spelling](../../proposals/CP-0032-row-indexed-handler-contexts.md#selected-support-projection-spelling)
therefore admits `support(T)` only for an already bound kind-Type formal inside
the existing support bound. This spells an existing atom, not a new quantifier.
The other void-returning callbacks need honest concrete contracts or an actual
full-type carrier; adding a projection alone cannot expose their latent Names.

Generic changing-phase close is also separate. A contract that changes S while
mentioning unresolved A may still fail the existing Names/apartness formation
rule. Compare a generic identity-phase advance returning an A-free fixed
settlement packet; the concrete caller can then settle actual mandatory work.
No generic-capture admission silently waives that changing-phase obligation.

The [formation checkpoint](../../../target/codex-generic-capture/verification/contract-checkpoint/receipt.json)
confirms this distinction: `Job<S,A> -> Unit` closing S refuses with unresolved
symbolic support; identity-phase splitting into A and `Ready<S>`, then fixed close
in a concrete caller, passes. A concrete captured View with rho={S} and a written
empty identity chi also refused at that checkpoint. Its Source/Core
discriminators now pass with the selected entry premise: unchanged phases can
still require current support validity, independently of explicit chi steps.

The measured producer boundary was Source's U/no-new-contract fast path, which
omitted actual support inference. Temporary Core publication then met the
unconditional symbolic-capture refusal and supported-polymorphic guard. New
inferred support can activate the bounded checker across an imported graph;
existing generic helpers with bare callback headers must retain their actual
contracts. Record and discriminate that pressure rather than hiding the metadata,
silently widening headers or waiving work charges.

### Projection instantiation boundary

The first written-projection Source run passes nine controls and exposes one
public-factory failure. The
[pinned first-failure trace](../../../target/codex-generic-capture/verification/projection-red/trace-invalid.log)
reaches generic instantiation before argument shape inference has solved its
fresh type actual. Shared support substitution correctly refuses an unresolved
Inference or an unauthenticated nominal projection; the Source caller maps this
Missing result to InternalInvalidState. This is an inference-transport gap,
not evidence that `support(A)` is empty or that a formal can remain unbound.

The realization must defer that projection against the exact actual type,
resolve its ordinary inference, then derive retained support using authenticated
nominal facts. The final support and full actual-type Names must agree before
publication or successful body/Core checks. The selected Lean substitution
theorem assumes a fully instantiated actual; it does not prove this elaborator
algorithm or discharge its transaction, work and diagnostic obligations.

The later five-case published-factory control now passes live View and aggregate
transport, repeated invocation, inert-before-close, stale-callee refusal and
latent-Names nonescape. It checks Source/import/Core admission, not native
foreign access. The selected private inference and authenticated canonical
consumer contracts now pass the
[19-test Source checkpoint](../../../target/codex-generic-capture/verification/source-projection-green-14.log)
and [17 focused inference/publication/provenance controls](../../../target/codex-generic-capture/verification/projection-lifecycle-green-10.log).
All 12 direct Core controls pass in the
[complete library checkpoint](../../../target/codex-generic-capture/verification/library-projection-green-4.log),
including actual nominal/aggregate substitution and supported transforms. That
diagnostic also refreshes the transformed/source-removed native path with
concrete View/aggregate raw factories and the unchanged 8,000-member/256 KiB
stack stress before the final row-normalization repair. All 2,040 tests pass,
including identity/folding transformation and
independent revalidation of the ordinary projected requirement. The
[five row-normalization controls pass](../../../target/codex-generic-capture/verification/row-projection-zonk-green-1.log).
The later [all-feature workspace diagnostic](../../../target/codex-generic-capture/verification/workspace-diagnostic-3.json)
passes all 2,045 current library tests, including the direct Core,
requirement-transform, three native and unchanged deep-recursive-group
controls, plus 20 main, 47 architecture and eight checked-wrapper tests. The
reviewed direct function-check dispatch removes the retained dispatcher frame
without changing limits or task order. The run then finds one generic-discard
cleanup integration failure; ten other cleanup tests pass. That capture/header
and lexical-row boundary remains under diagnosis. Later integrations, complete
workspace verification and the frozen full gate remain outstanding.

The subsequent [integration-only diagnostic](../../../target/codex-generic-capture/verification/integration-diagnostic-1.json)
completes all 121 selected targets and finds twelve failing tests across nine
targets. Reviewed fixture repairs preserve their generic row, evidence and
transform obligations while making capture contracts explicit. A plain nested
function additionally exposes support inference before local generalization;
its possible bounded capture-debt realization remains under investigation.
This is separate from the active-qualified-graph pattern limit below. The full
gate remains pending.

### Canonical consumer and publication boundaries

The connected projected-newtype control exposed a separate resolution gap:
`check_newtype_representation_cycles` rejects every qualified representation
before Source inference. The selected repair traverses its underlying shape and
matching provenance after kind checking, preserving metadata, cycle detection
and cumulative work. This is a canonical representation consumer, not evidence
that a fresh projection must be erased or a new inference rule added. The
consumer controls distinguish rigid generic payloads from concrete View
payloads, export-summary method substitution from nested interface-head
substitution, and semantic refusal from resource exhaustion.

Known concrete constructor payloads also expose an unauthenticated substitution
in pattern coverage: nominal projection failure is reported as `WorkLimit`.
Coverage must use the strict registry contract on its existing cumulative ledger
and distinguish invalid typed metadata from actual exhaustion. Retained-fragment
relocation is a separate identity-mapping consumer; it must not gain nominal
substitution authority merely because it encounters projected metadata.

The retained method occurrence exposes one missed Source publication root:
`checked_value_type` is snapshotted before inference. Ordinary selection zonk
later changes its shape to Host while leaving a private support marker in rho.
The repair normalizes Source-owned selection Type/row metadata, including that
checked-value snapshot, before publication. Existing builder normalization and
strict guards remain in place. A solved debt registry alone is insufficient:
every published occurrence must contain its discharged support.
Pure relocation must continue rejecting the leaked marker.

The publication-prefix control also exposes destructive failure in selection
preparation: a failed attempt loses its selected occurrence, so retry performs
less work on incomplete input. The repair stages normalized owned metadata
before commit and preserves selections/snapshots on refusal. Failed prefixes
remain charged; equal fresh input must retain the same publication obligations.

The authenticated [row-ordering control](../../../target/codex-generic-capture/verification/row-projection-zonk-red-2.log)
confirms an intermediate normalization defect. A registered row solution
introduces a private projection after Type zonk's support pass. A solved actual
then retains the old marker, and an unresolved actual incorrectly reports no
pending debt. RowArg normalization and strict builder rewriting are passing
controls, so this is not a demonstrated publication leak. The existing support
pass now runs once after final ordinary Type/row expansion. Five focused
controls pass, retaining exact cumulative work, pending status and
every-short/fresh/same-elaborator retry obligations.

### Contextual inference and qualified heads

A separate [paired higher-order row checkpoint](../../../target/codex-generic-capture/verification/nested-row-limitation/receipt.json)
recorded a context-checked factory returning 42 and a returned locally inferred
callback rejected through its written nested header. At that historical pin,
the diagnostic expected nested DefaultAlloc and found a pure callable, even
with written `! {}`. The
[managed-construction transition](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-managed-construction-slice)
removes that implicit requirement. The old receipt is not a fresh rejection
claim or a general theorem about current higher-order rows. Its transport
controls used the passing context-checked body. Local inferred capture remains
a separate obligation; this historical result establishes no general
row-conversion rule or compiler correspondence theorem.

The [fixed-CLI consumer comparison](../../../target/codex-generic-capture/verification/consumer-probe/cases/measurement-report.md)
also distinguishes constructor-pattern inference. Standalone unannotated Plain
data/newtype patterns execute to 42 without activating qualified checking;
concrete and locally annotated projected patterns pass admission and execute a
separate scalar main to 1. The later Source integration control imports the
projected provider and activates the bounded checker: its Plain function also
receives a Source contextual refusal because authority inference precedes local
generalization. Preserve both graph contexts; the standalone positive does not
establish inference equivalence inside the qualified graph. Unannotated
projected patterns first fail at Source's strict payload substitution with an
unsolved actual. The projected payload is inspected before later application
solves that actual, and latent checking requires solved metadata at this
boundary. Retain a Source-owned contextual refusal requesting the expected
pattern/parameter type. The annotated behavior is expressible; this is an
algorithmic inference limit, not a proof that its typing is impossible. Keep
canonical coverage and Core strict. No pending marker grants validity, and this
milestone selects no general body/authority inference queue or q/chi
generalization.

The nested-head comparison separates two further boundaries. A plain structural
head with a closed callable passes, while adding an empty support qualification
to the candidate head fails initial evidence admission, even without projection.
Admitting that candidate would also require coherent qualified matching and
overlap after substitution; this milestone retains the restriction with a
Source-owned diagnostic. An ordinary generic `Keep<Carrier<T>>` candidate passes
on its own. Its projected relay initially failed Source requirement-owner
substitution before actual inference. The producer now uses existing private
projection staging. The
[explicit scalar/View controls](../../../target/codex-generic-capture/verification/consumer-probe-2/cases/measurement-report.md)
and current 19-test Source checkpoint pass that ordinary-candidate path. Its
invariant Carrier payload needs an explicitly qualified callback before packing:
the bare callback receives a Source argument diagnostic, explicit `@ {}` runs
to 42, and explicit nonempty View support passes latent checking. This adds no
nested payload coercion or qualified candidate matching. Native execution of
actual supported captures remains separately established by the coroutine path.

For example, candidate heads containing `(Unit -> A) @ {support(A)}` and
`(Unit -> Int) @ {}` coincide at A=Int. Comparing their support before binding
A can incorrectly classify them apart. A scope traversal alone cannot establish
coherence for those heads. This counterexample uses fixed unrestricted
permissions; it does not establish a need for permission polymorphism.

### Local nominal actuals and lexical Names

The public-factory integration comparison separates support from nominal Names.
Its bare returned callback first fails capture qualification. Adding the honest
`@ {support(A)}` header reaches a later Names refusal: local `Outer = Outer(A)`
and `Inner = Inner(Outer)` hide a free A of kind Type outside their own formals.
The bounded lexical nominal query derives concrete free Scope names; it does
not invent an abstract Names projection for that hidden A.

Explicit local formals retain the same generic construction as
`Outer<B> = Outer(B)` and `Inner<B> = Inner(Outer<B>)`, storing `Inner<A>`.
The full nominal actual carries A through the existing authenticated rule.
Frozen-CLI direct, facade and diamond routes each return 42 while retaining the
unused Hidden closure, nested lexical types and generic factory. This selects
an ordinary representation, not a new Names primitive or concretization. Keep
the original and header-only refusals distinct from this passing comparison;
product and transform verification remain separate obligations.

### Complete inferred callables before committing their expected type

The plain nested-function regression has no explicit qualified declaration.
Its captured actual is initially unresolved. A disposable producer probe shows
that existing private debt discharges after generalization: the completed
inner type is `(B -> A) @ {support(A)}`. The later value-boundary failure instead
compares it with bare `B -> A`, committed during initial function exposure.
The existing `infer` flag controls effect rows and cannot also decide whether
that initially unknown capture contract is written or inferred.

The [selected Source completion contract](../../proposals/CP-0032-row-indexed-handler-contexts.md#completion-of-inferred-callable-metadata)
holds the genuinely unsolved expected root until the complete callable can be
unified with it. Domain/codomain checking and row inference retain their current
rules. This avoids replacing an already authenticated bare solution, which
could have been observed through shared outer/result roots. Written bounds and
solved aliases remain ordinary checked contracts. Existing generalization,
support discharge and mandatory final checks remain the consumers; no whole
body-authority queue is selected.

The first delayed-root candidate reaches the Source candidate-kind boundary:
its structural visitor looks up an issued support-debt ID in the genuine
generated-formal registry. The measured owner is
`authenticate_inference_solution_kind` through `candidate_kind_environment`,
not the canonical Core checker. A Source-only kind interpretation of issued
support metadata has a separately reviewed
[kind/occurs contract](../../proposals/CP-0032-row-indexed-handler-contexts.md#source-private-support-kinds-and-occurs-dependencies).
Only an issued support occurrence backed by an exact registered Type inference
may borrow the temporary kind classification; all ordinary type, Scope, row
and binder roles remain strict. Source occurs checking follows the private
debt's actual inference, so the marker cannot hide recursive constraints.
Neither operation registers a genuine formal or establishes empty support,
validity or no-private publication.

Completion also needs atomic failure after type production. The selected order
stages fallible Core construction and effect cloning before ordinary root
unification. A failed attempt restores appended builder nodes/binders and
pending closure records before private debt rollback. Builder reachability
alone is not quarantine: freezing transfers the arena. The actual completion
prefix controls must cover these state changes, not only the smaller exposure
helper. No additional compiler theorem follows from the existing Lean model.
The mechanical rollback claim concerns appended nodes, pending closures,
support debts and completion unification. It does not promise whole-step retry
after earlier context or cleanup mutations; a failed public elaboration aborts.

### Existing recursive jobs retain their full environments

The repaired producer also exposes old bare jobs in the recursion-schemes
fixtures. Delayed fold/unfold/hylo callbacks capture H/P-bearing state behind
`Unit -> A`; a projection alone cannot retain every full lexical Names carrier.
The [staged adaptation and receipt](../../../target/codex-generic-capture/verification/recursion-schemes-adaptation/report.md)
replace those jobs with ordinary `Job<C,A> = Job((C,C -> A))`. Each recursive
job stores its complete call tuple and a runner whose full input type retains
H/P/S/A. `ForkJoin.par` still dispatches through the ordinary interface; the
sole measured Sequential implementation runs left then right once each.

Only schemes and the direct heterogeneous-job check change. Six pinned
interpreted programs preserve their original sorting/fusion/minimax/pruning
oracles, including `((5,3),(5,3))`, exact visited lists and four versus three
visited leaves. All tree, algebra, comparator and pruning sources are unchanged.
The original refusal is retained separately. The same reviewer has cleared the
staged two-file delta for product selection; current-product verification is
still required. This is fixed-U Sequential evidence, not a linear-job,
permission-polymorphic or arbitrary concurrent ForkJoin contract.

## Selected coroutine/native path

The selected ordinary representation uses an A-free acquisition/prefix route
first, then identity-phase attachment of U data A. Its opaque linear coroutine
owns actual `Ready<S>`, A, closed reusable method code taking `(Ready<S>,A,Bool)`,
one saved L completion action and its stage. Local generic capture uses a
full-carrier result `(A,Int)`; it does not capture Ready or the L action.
The concrete method can read a View passed as A, without capturing it in its
closed code. Any alternative that captures a View retains `{S}` explicitly.

Native advance transfers the owner through the method and returns its linear
successor plus an independent answer. Its stage selects the fixture's Yield
or Done observation; the ordinary type does not enforce a fixed number of
entries. A separate identity-phase finish splits out A and an A-free settlement
packet. Fixed close executes actual saved completion and release after the
caller consumes or omits A lawfully. This representation avoids inventing
resource-closing branches solely to make a generic sum exhaustive.

The exact native schedule starts parent 1 and child 2, interleaves them, settles
child 2, then finishes and settles parent 1. In `A,L,P,Y,E,D,M,R`, the letters
mean acquisition, second allocation, first-view prefix read, yield, first-view
entry read, terminal handoff, second-view mandatory action and release:
`1:A,L,P,Y; 2:A,L,P,Y; 1:E,Y; 2:E,Y; 2:E,D,M,R; 1:E,D,M,R`.
Both owners have three first-view reads and one second-view read. Parent state
depends only on its own backing; the routed child answer is independent.

The [standalone probe receipt](../../../target/codex-generic-capture/verification/native/receipt.json)
pins a strict C11 sanitizer-clean positive and nine assertion controls for this
20-event oracle. Ordering, extra entry and Yield/Done controls discriminate this
selected schedule; they are not general language prohibitions. Source traces
must separately establish reply routing, child Done before parent suffix, and
semantic ownership/support refusals.
The first broader library diagnostic now executes the transformed and
independently revalidated native coroutine after Source/image removal, returning
`(151,140,160,135,true)`. The four numeric answers distinguish Bool replies,
same-A replay and method suffix; child answer 160 selects the parent's final
reply. This component passes alongside the preceding native controls in a run
with five bare-callback failures elsewhere, so final acceptance still
requires the remaining repairs and full gate.
The original resource backing and earlier 14-event control probe are unchanged.

## Pure coroutine discriminator

The [eight-case interpreted checkpoint](../../../target/codex-generic-capture/verification/pure-coroutine-checkpoint/receipt.json)
uses a linear ordinary recursive `Step = Done(Int) | Yield(...)`, an interface
method and explicit continuation values. It needs no additional compiler rule.
Each callback receives a Bool reply and an explicit Int event trace, and returns
the successor, an independent Int method answer and the updated trace. The
method adds 100 after the callback returns and appends event 99. The first
continuation transfers an actual linear Ticket into the second; both terminal
paths consume it. This scalar Ticket proves use, not native resource release.

| Case | Observed result |
| --- | --- |
| Two entries, true then true | Answer 11, suffix summary 101101, trace 10991199. |
| Two entries, true then false | Answer 12 with suffix summary 101102 and the same entry order. |
| Early terminal on false | Answer 50, suffix 104, trace 1099; the Ticket is consumed. |
| Parent delegates to a child | Answer 1031, suffix summary 101201, trace 102099219999; child entry and return precede parent suffix. |
| Two interleaved activations | Answers 11 and 22, trace 1099209921991199; entry values are 10, 20, 21, 11, each followed by suffix 99. |

Four lawful variants change the exact oracle: changing the delegated first
Bool yields 1032/101202, changing the method suffix alters method answers,
resuming the parent before the child finishes changes the interleave trace,
and moving the parent suffix before the child changes the delegation trace.
The last argument in `drive(start_parent(10),true,false)` is unused because
that parent returns Done after its first entry; the first Bool reaches the
child's final entry. Omitted suspended state, repeated continuation use and
omitted terminal Ticket consumption all reject with Source ValueUsage.

The frozen CLI was copied after the focused capture repair; it is not the
preceding immutable full-gate binary. These are interpreted scalar traces,
without an initial-yield side effect or physical ownership claim. The connected
generic native fixture supplies separate prefix, suspension, live access and
completion observations. The product suite must retain these discriminators
before the final full gate.

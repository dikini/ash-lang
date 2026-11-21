# CP-0032: Effects and Resources through Typed Interfaces

- ID: `CP-0032`
- Status: bounded transition accepted and integrated; wider extensions proposed
- Related: [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [DN-0061](../design/DN-0061-effects-and-resources-first-slice.md),
  [DN-0059](../design/DN-0059-compositional-contracts-and-evidence.md),
  [TASK-0065](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md).

> [TASK-0065](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
> records acceptance of the integrated foundation and wholesale legacy removal.
> The sections below preserve the transition and its wider design proposals.
> [TASK-0069](../tasks/TASK-0069-effects-foundation-proof-correspondence.md)
> tracks deferred proof obligations. The [specification](../../spec/README.md)
> defines current Ash.

## Revision scope

On 2026-11-05 the user separated the base interface/function implementation
from syntax sugar and DX, and combined effects and resources in one design
path. [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md)
is the shared design record; this proposal owns their eventual joint semantic
transition. Its stable ID and path are retained from the earlier row-indexed
context proposal. Row-indexed contexts are now a candidate mechanism, not the
definition of the whole foundation.

The foundation must be expressible and checked using explicit Ash values,
functions, continuations, interfaces and implementations. Resources are a
primary use case: lexical service scope, typed access, backing validity and
completion guide the effect contracts from the start. Syntax expansion must
not supply missing semantics or privileged authority.

The former companion now records the separate
[syntax-sugar and DX follow-up](../design/effects-resources/effect-interface-elaboration-proposal.md),
planned by [TASK-0066](../tasks/TASK-0066-effects-resources-syntax-and-dx.md).
Its expansion rules, source compatibility and diagnostics are not prerequisites
for accepting the base implementation. Ordinary diagnostics for explicit Ash
code remain part of the base language contract.

The fixed-result workers, compiler-owned `Comp`, packet/`bind`/`run` machinery,
source/worker pairing and worker-specific construction rules remain withdrawn.
There is no requirement to preserve a composition rejected by its ordinary
callable and interface types. Each function has one published contract, not
context-dependent direct and CPS forms.

On 2026-11-12 the user authorized the
[four-step foundation investigation](../design/effects-logic/redesign-catalogue-and-proof-plan.md#recommended-route-and-replacement-criteria).
Its design target includes one-shot, multi-shot and discardable control,
linear/affine values and arrows, lexical lifetime validity, early close and
live-authority transitions. The
[common typing fragment](../design/effects-logic/common-typing-judgments.md)
records candidate rules, derivations and remaining proof bridges. That initial
investigation did not accept unfinished rules. Subsequent implementation
authorization is bounded by the slices below.
All current builtin resource APIs are removal targets without successor API
requirements. Their general ownership/backing observations remain evidence.

## Authorized initial nominal-usage slice

On 2026-11-12 the user requested evaluation of explicit linear access tokens
against Lean and implementation of step 4. Start with ordinary nominal-state
programs and general use typing. This bounded implementation does not accept
the whole foundation or claim that token names establish physical ownership.

The initial source contract is:

- Module declarations may use contextual `linear` or `affine` before `type` or
  `newtype`, following optional `pub opaque`. Omission preserves unrestricted
  usage. The modifier changes permissions of ordinary values, not their kind.
- Linear values forbid structural omission and duplication; affine values
  permit omission and forbid duplication. Products require the intersection of
  their fields' permissions. Every nominal constructor's payload must support
  its declaration's permissions; a wrapper cannot erase a restricted field.
- Ordinary function code remains reusable independently of its parameter and
  result usage. Parameters, patterns and sequential bindings account for
  restricted values pathwise. Alternative branches receive the same incoming
  obligations. Passing or returning a value transfers its consuming use; it
  does not promise invocation of a callback or physical release.
- Restricted capture into current unrestricted closures, recursive closures
  and materialized adapters is rejected. Qualified closure types are a later
  connected extension. An unrelated restricted binding outside the actual
  environment does not count as a capture.
- Current unconstrained type parameters admit unrestricted actuals. Reject
  restricted instantiation until parameter permission contracts exist. Concrete
  method signatures may still mention restricted nominals while quantifying
  unrestricted service/brand parameters.
- Restricted local nominal declarations and unsupported primitive/control
  combinations reject explicitly. Initial restricted programs admit only
  authenticated compiler-generated default-host construction. They cannot
  combine restricted state with legacy implicit capture, source handlers or
  custom region providers. A written empty row or `DefaultAlloc` label alone
  does not establish that boundary.

Local declaration/body usage rules apply before module publication. The complete
linked graph's control combination is a source-owned program typing check after
composition; an opaque consumer does not reconstruct dependency bodies. Both
judgments are independently checked from actual Core bodies and authenticated
declarations. Permission metadata survives
opaque imports, evidence, transforms and private images. No token-specific type,
resource family, Core operation or runtime packet is introduced.
Existing private-image representation limits still apply: the connected
image/native discriminator uses ordinary data, while newtypes retain their
existing image refusal.

The connected discriminator uses two modules with opaque ordinary linear state,
explicit successor values, an ordinary interface method, Bool replies, Int
answers, method work after continuation return and final settlement. It must
execute through the public driver and revalidated transformed Core; malformed
Core and images must not erase its permissions. Linear/affine omission,
duplication, branch, hidden-field, generic and capture cases supply negative
controls. The task-owned plan records precise interfaces and verification.

The Lean evaluation must distinguish use typing from primitive realization.
`Owner -> Access -> Owner` can serialize authority, while completion must
disable the ready-to-close state until its obligation is settled. A wrapper
around unrestricted Address cannot prove that correspondence. Backing, early
physical release, general lexical-support inference, failures/suspension and
restricted closures remain undelivered by this initial slice. Current builtin
removal follows verified replacement of retained obligations; this slice does
not declare them retired.

## Authorized qualified capture and fresh authority slice

The user's subsequent 2026-11-12 instruction authorizes completing qualified
capture, lexical support and fresh authority, followed by a connected resource
example with early close and actual completion through an opaque interface.
The [design contract](../design/effects-logic/qualified-capture-and-fresh-authority.md)
and [task-owned plan](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans)
bound this extension. This authorization does not accept the entire replacement
or waive its remaining proof and retirement requirements.

The semantic delta from the initial nominal-usage slice is:

- A general qualified value type retains shape, structural permissions and
  lexical support. Ordinary functions infer permissions and support from their
  actual captured values/evidence/backing. Creating a closure transfers each
  restricted capture once; its latent body is checked separately. A function's
  argument permissions do not determine its code-value permissions. Annotation
  may remove permissions or conservatively widen support, never invent them.
- Names appearing anywhere in a type/contract must be formed lexically, while
  retained support describes actual value dependencies. Type/evidence support
  projections are required where generic abstraction can hide dependencies;
  unsupported cases reject explicitly instead of losing support. Fixed nominal
  permissions remain supported by every retained field.
- Callable computation types preserve checked phase transitions alongside
  results and requirements, including first-class and opaque-returned callables.
  The general phases are Unissued, Live and Closed. Ordinary bodies compose
  transitions sequentially; branches agree on outgoing phases. Unmentioned
  scopes are unchanged. A written transition cannot invent authority.
  Contracts also publish checked scope-apartness obligations. Substitution may
  alias formals and must recheck these obligations and canonical phase-map
  collisions; distinct names cannot justify separate acquisition/retirement.
- Every use of a safe supported value requires live support. Early close
  invalidates future uses without removing the lexical name. Application
  protects the evaluated callee during argument evaluation and its actual
  active backing during execution, while transferring captured fields into
  the body. Required outside linear completion must survive retirement.
- A general Scope kind and constructorless lexical opening introduce a fresh
  activation on every execution, initially Unissued. The existing local
  nominal Core carrier receives the new checked rule; ordinary local newtypes
  do not issue authority. Exit requires Unissued or Closed and complete
  nonescape through types, contracts, evidence, requirements and retained roots.
  Frozen scope substitution distinguishes re-entry and nested activations.
- General foreign-abstract nominal types have authenticated ABI erasure,
  permissions and support, with no Ash construction or elimination even in
  their defining module. Native producer/access/release behavior remains an
  explicit external assumption. Checked source wrappers preserve authority by
  moving these actual restricted fields; a linear wrapper around raw Address
  is not an ownership proof.
- A foreign symbol may explicitly publish an ordinary callable while retaining
  its original native requirement identity. Scope-owned authenticated native
  boundaries discharge exact locally instantiated requirements without
  capturing an implicit Ash remainder. Generic helper contracts retain those
  requirements until discharge. Host/bridge discovery recognizes authenticated
  nested boundaries; source handlers cannot override this path.
- A flat pointer-pair native result supplies ordinary authority/view and
  authority/snapshot tuples. All fallible work required to accept and publish
  an owned reply is preflighted before invocation. Scope erasure and exact native
  contracts survive imports, transforms, independent Core checking and images.

The connected example uses actual native backing for at least two mutable
objects, an opaque interface and ordinary Ready/Pending wrappers. Pending
contains the real linear callable and unique authority. Its action retains a
View of S and takes/returns authority, so settlement must precede release.
The client includes reusable view capture/repeated invocation, linear capture,
affine discard, early close and an independent snapshot used after close.
Malformed imported contracts/Core/images, stale supported aliases, held-callee
invalidation and stranded completion provide negative controls. Native and
source-removed image execution must reach the same implementation.
Image controls require lossless metadata, exact generated expected facts and
malformed-record refusal. Under
[AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
independent Core validation precedes encoding; private-image startup does not
repeat that proof or authenticate arbitrary well-formed executable-graph edits.

The earlier native slice retained closures, tuples and evidence on the
then-authenticated default Host allocation route. The later
[managed-construction slice](#authorized-managed-construction-slice) replaces
that storage contract. Native code cannot accept/retain managed Ash values or
callbacks. Type abstractions and recursive closures with unsupported restricted
captures or lexical support, arbitrary heap placement, owning stack cloning,
rollback and concurrency are excluded
from this bounded product. The design considers one-shot, discardable and
multi-shot ordinary continuations together; sequential replay is not a claim
of those additional runtime facilities. Acquisition has an all-or-nothing
normal-success contract; later abort/quota/native-error/unwind cleanup remains
an explicit outcome obligation. Legacy builtin APIs are still removal targets,
with no successor API requirement, and are not declared removed by this slice.

Affected specification areas are type/kind and callable formation, closure and
aggregate introduction, application and branch typing, scope validity, foreign
declarations, source-to-Core admission, publication and native lowering. Update
them to demonstrated implementation only at the reviewed local checkpoint.
No new worker, resource family or recursive Core expression form is authorized.

## Authorized sequential continuation-control slice

On 2026-11-13 the user authorized the fixture-driven completion plan for normal,
sequential ordinary continuation control. The
[implementation contract](../design/effects-logic/ordinary-continuation-control.md)
and [task-owned plan](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans) bound this slice.
Reuse the existing Amb depth-first/breadth-first search, minimax and native
scoped-resource fixtures. Preserve their independent expected results.

The slice composes the existing qualified value, ordinary call, data, evidence,
lexical-support and authority-transition rules. It establishes concrete
fixed-permission interfaces first; a nominal receiver and method name confer no
control or resource authority. It introduces no implicit stack capture or new
Core expression form. Scope-polymorphic code remains subject to the actual
qualified contract. Abstract receiver/usage quantification is not inferred from
unrestricted Type parameters; a missing general rule must be justified by a
concrete contract and recorded here before product implementation.

An ordinary operation passes its service, payload and continuation explicitly.
Reply and answer types remain distinct, and method work after continuation
return is ordinary checked sequencing. One-shot means one consuming use on a
normally completing path; entry, forwarding and checked settlement are distinct
consuming operations. Exactly one body entry requires its stronger protocol.
Affine structural omission has no implicit completion effects.

Alternative entry and close consume the same owned receiver. Effectful close
must execute or lawfully transfer its actual mandatory work, preserve outside
completion and satisfy the surviving service requirements. A suspended-job
example must execute an observable prefix before returning its owned remainder;
omitting a never-started thunk is not that evidence.

Owned replay consumes its receiver and returns a checked successor plus an
answer. The successor and answer partition actual exclusive authority; neither
phase endpoints nor an interface declaration alone establish restoration.
Results retain their support and cannot become invalid when branch or template
backing closes. Reusable closure entry independently checks live support and
each invocation's full phase contract. Sequential replay implies neither
rollback nor overlapping execution.

The first fixture checkpoint exposed two incomplete consumers of existing
type rules. Interface publication must compare canonical qualified shape,
permission, support and callable phase contracts, charging their traversals;
equal qualified headers cannot fail solely because the comparator lacks that
case. Ordinary application establishes its authenticated declared result's
support validity after the domain, Names, phase and frame obligations succeed.
Symbolic Type-parameter facts are post-call validity facts, not empty support
or unrestricted permission. Concrete result scopes must already be live;
unknown/evidence support and apartness refusals remain. Phase changes invalidate
old symbolic facts and branches retain only facts established on every arm.
Inference and independent validation must agree on these implications of the
existing equality/application rules. These repairs introduce no new
quantifier, permission or continuation form.

Required evidence includes same-continuation repeated entry, minimax pruning
with skipped-work observations, L/A/U captures, actual owned suspension and
settlement, successor replay, positive/negative opaque imports, independent
Core checks, supported transforms and source-removed native execution. Reuse
existing proofs with explicit transfer premises; record composition,
substitution, inference and correspondence obligations separately. Native
realization assumptions, abnormal outcomes, legacy builtin retirement and main
integration remain outside this bounded slice.

## Authorized generic-capture and coroutine slice

On 2026-11-13 the user authorized the next generic captured-support milestone
and ordinary coroutine fixtures built around effects as explicit continuations.
The [design/experiment contract](../design/effects-logic/generic-capture-and-coroutines.md)
and [task-owned plan](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans) bound
this slice. First compare written and inferred closures with nominal
environments and closed method code. A bare arrow's justified empty-support
refusal is not evidence that a new quantifier or Core form is necessary.

The intended contract validates actual captured fields at creation, records
their full permissions/support, and justifies per-invocation latent validity
from those fields and the ordinary argument. Captured symbolic support is not
empty support, arbitrary ambient phase information or permission to accept a
restricted actual at an unrestricted Type parameter. Scope/phase-changing
cases retain their checked frame and apartness obligations.

Lexical Names remain independent of retained support. A projection `support(A)`
alone cannot carry every free Scope mentioned by an actual A. Generalising
capture must preserve an authenticated full type/nominal carrier through
substitution or refuse cases without one. Unknown support/evidence cannot
justify apartness or revive a stale value. Any selected additional rule is
recorded here and in the design before product implementation.

Coroutine fixtures use ordinary interface operations, explicit continuations
or actual suspended data. They must observe a prefix, bidirectional replies,
multiple yields and method suffixes, L/A/U permissions, actual mandatory
settlement, delegation/sequential interleaving and lexical/frame counterexamples.
They introduce no automatic stack capture, new coroutine expression form or
implicit cleanup. Generic q/chi polymorphism is not selected without a concrete
contract that existing fixed-permission representations cannot express.

Required evidence includes the three-representation gap table, selected typed
capture/substitution/frame proof, opaque imports, independent Core, supported
transforms, source-removed native execution, negative metadata/ownership/scope
and work-budget controls, demonstrated spec changes and a fresh frozen gate.
The preceding control milestone's receipt does not verify these new inputs.
Preparing the wholesale legacy-resource deletion catalogue is also authorized;
no replacement built-in resource API is required. Actual deletion, abnormal
cleanup semantics, full compiler correspondence and main integration remain
separate work unless explicitly included by a subsequent recorded contract.

### Selected bounded symbolic-capture contract

The first 16-case checkpoint distinguishes generic inferred capture from
ordinary nominal transport. Independent contract review selects the following
bounded extension, without a new quantifier or Core expression form:

- An ordinary fixed-U Type parameter may contribute `support(A)` to an actual
  closure's support. Its actual field must be valid at creation, and the stored
  bound must cover that projection. A written empty bound remains empty.
- Each invocation checks current callable support. The latent body may assume
  validity from its actual captured field types and ordinary parameter, not
  arbitrary creation-context symbolic or phase facts. Identity chi means no
  phase change, not absence of live-support premises.
- The private body-entry/frame judgment combines declared chi with the stable
  live premises of authenticated callable/domain support. An absent concrete
  scope receives Live-to-Live for this body check; a conflicting declared
  prephase rejects. Declared transitions remain unchanged, and every added
  scope must remain live at exit under exact postcondition checking. Stored
  chi and its structural equality are not widened or weakened.
- Free type dependencies in captured fields and latent code require a surviving
  full type occurrence in callable shape or authenticated nominal actuals.
  Mention solely in a support projection is insufficient. Substitution must
  retain actual lexical Names, including closed code with empty retained support.
- Evidence projections, unsupported recursion/abstraction and changing-phase
  use under unresolved support retain their existing refusals. Concrete L/A
  fields use their existing rules; abstract Type parameters do not gain usage
  polymorphism.

Source inference and independent Core must implement the same premise and
carrier distinction, with cumulative work charging and failure-safe publication.
Use existing symbolic support metadata. If a demonstrated public closure contract
requires spelling its projection, permit only projection of an already bound
kind-Type formal through that existing atom; reject unbound, Scope, row and
higher-kinded misuse. This adds no support variable or quantifier. The design
records whether that source spelling is actually needed and its exact grammar
before parser implementation.

### Selected support-projection spelling

The broader library run exposed a necessary public raw-callback contract in
`contextual_callback_inference_retains_known_rows_and_solves_only_the_residual`.
Its generic `relay` takes a `Unit -> T` callback under an open operation row;
the captured-method case supplies a callback retaining a value of type T.
Replacing it with a nominal environment would remove the callback-inference
case, and making T concrete would remove the generic-result case. Root and the
independent reviewer select spelling the existing TypeParameter support atom.

This proposed grammar extends only the entries of the existing finite support
bound. `scope_reference` keeps its existing meaning; `upper_identifier` names
an already bound, unqualified Type formal for the projection:

```ebnf
scope_support ::= "@" "{" [ support_atom { "," support_atom } ] "}" ;
support_atom ::= scope_reference | "support" "(" upper_identifier ")" ;
```

`support` is contextual only in a support bound. Resolution requires the exact
bound parameter identity to have kind Type; unbound names, nominal types,
Scope/row parameters, higher-kinded formals and arbitrary type expressions are
not admitted projections. Preserve source spans and order for authentication
and diagnostics. Normalize mixed concrete and symbolic entries using existing
finite support canonicalization, including repeated entries. Substitution
uses the existing actual-support rule. There is no new support variable,
quantifier, permission or phase contract.

The selected relay header is
`relay<R: EffectRow,T> : ((Unit -> T ! {| R}) @ {support(T)}) -> T ! {| R}`.
Its full T result remains a lexical Names carrier. A projection alone cannot
repair a void-returning callback that erases the captured actual's Names.
Retain written-empty and projection-only refusals. Required evidence includes
parser/projection spans, wrong-kind/unbound failures, mixed canonical support,
opaque publication/import, independent source-provenance authentication,
generic actual substitution and the original row-residual assertions.

### Selected private projection-inference contract

The public factory discriminator reaches support substitution with a fresh,
unsolved Type actual before ordinary argument inference. Shared substitution
correctly refuses this projection and projections requiring unauthenticated
nominal facts. Source must realize the existing substitution rule without
treating unknown support as empty or leaving a rigid formal unbound.

The selected implementation interface is private to Source candidates:

- A support-only `TypeParameter(Generated(private_id))` placeholder records one
  pending projection. A private registry maps it to the exact owned actual Type
  or Inference term. The ordinary type shape still receives its real actual;
  the placeholder never replaces that shape or becomes a genuine formal.
- Private IDs ascend separately from the existing descending genuine-formal
  allocator. Both check collision before mutation, preserving the existing
  identity-space and imported/generated-fragment invariants. Authenticate the
  disjoint ranges against current registry/import facts, without resetting or
  widening a work allowance. A placeholder is never registered as a real type
  parameter, proof witness or live-support fact.
- Source instantiation stages the pending projection before canonical support
  substitution would reject it. Source zonking solves the ordinary actual and
  expands support using authenticated registry templates, including nominal,
  aggregate and chained actuals. Shared `types.rs` substitution remains
  conservative by default; authenticated canonical consumers have the separate
  realization obligation below.
- Unsolved projections remain explicit private debts and deferred restrictions;
  they establish no successful compatibility or validity judgment. Recheck the
  final qualified metadata, full actual Names and ordinary constraints after
  expansion. Reject cycles, wrong kinds and unsupported evidence rather than
  converting them to empty support or apartness.
- Complete ordinary Type/row expansion before the final private-support
  normalization. Row solutions can introduce issued projections; the returned
  pending status must include those occurrences. This is one ordered pass, not
  permission to discard metadata or accept unresolved support.
- Successful module/body publication, evidence or summary retention, builder
  freeze, independent Core and image/native preparation require no residual
  placeholder or unresolved debt. Missing or leaked private IDs must reject
  explicitly. Opaque clients receive only ordinary canonical support metadata.
- Failed instantiation restores its private allocator/debt checkpoint; existing
  candidate rollback covers this state too. Charge lookup, traversal, staging,
  storage, recursive expansion and validation cumulatively before the work.
  Preserve ownership and iterative disposal on refusal, including deep actuals.
- Failed selection/publication preparation retains its selected occurrences
  and snapshots for retry; it publishes no partial catalogue. Normalize and
  stage owned metadata before commit, preserving the spent work prefix.
- Required controls include inferred scalar and still-generic actuals, raw
  supported-View/aggregate factories, live versus stale invocation, latent Names
  with empty support, mixed/repeated bounds, metadata-only cycles, forged IDs,
  collision refusal and exact/one-short/fresh failure-prefix accounting. Keep
  projected scalar/allocating callbacks separate from a correctly Source-owned
  refusal of projected qualification combined with legacy source handlers.

This realizes inference of existing support atoms. It adds no canonical type
atom, quantifier or Core expression form. The Lean model proves final actual
support substitution under its stated premises, not this elaborator's debt
solver, allocator, rollback or compiler correspondence.

The bounded Source authority judgment still requires determined metadata before
local function generalization. This slice retains that ordering with a
Source-owned contextual refusal. A standalone Plain-pattern function may
generalize in the unrestricted graph but require an expected type when an
import activates bounded qualified checking. Preserve both baselines and the
annotated positives. No general deferred-body or authority-inference queue is
selected here.

### Authenticated projection substitution in canonical consumers

Source-private discharge is not sufficient. Independent Core type application
reconstructs the instantiated function type, and method/evidence consumers
instantiate interface-head and method formals too. A projection whose actual is
a nominal View or aggregate needs the authenticated nominal support template;
the default shared substitution deliberately has no such authority and refuses.

Use the same ordinary substitution rule through a registry-aware hook at these
canonical consumers. It accepts fully formed actual types and derives their
support from authenticated registry facts and current real type binders.
Rigid Type actuals retain their symbolic projection; supported nominal and
aggregate actuals expand to their actual support. Inference, unresolved private
IDs, wrong kinds and unsupported evidence remain refusals. The default public
substitution API stays conservative when no authenticated hook is supplied.
Canonical checking authenticates binder identity and kind, not a Source numeric
range: genuine locally bound generated Core Type formals remain valid actuals.

Cover final Source instantiation, implementation/method-evidence substitution,
Core type application and method-scheme reconstruction, plus supported
transforms and images. Canonical consumers use no Source debt registry, do not
reopen provider bodies, and do not alter an actual's shape or add a fabricated
qualification to bypass substitution. Charge actual lookup/expansion and preserve
failure-safe work accounting. An independently supplied result type cannot
establish its own support contract.

The same substitution contract applies to newtype representations, constructor
payloads and instantiated interface-head/export mirrors. Representation-cycle
checking traverses a qualified type's underlying representation after kind
checking has authenticated its metadata. Qualifiers do not hide representation
cycles or remove child-work charges.

Source instantiation of a requirement's owner arguments uses the same private
projection-debt discipline as ordinary callable instantiation when its actuals
are still inferred. An ordinary candidate such as `Keep<Carrier<T>>` remains
distinct from a candidate head containing an explicit qualified callable.
The latter also crosses qualification matching and overlap rules; this bounded
slice retains that restriction with a Source-owned diagnostic. It does not
admit qualified candidate heads by bypassing their scope check or comparing
metadata before the required substitution.
Qualified candidate prerequisites retain their existing admission restriction
too, with a Source-owned diagnostic. Their qualification needs separate scope,
instantiation and goal-matching validation; the candidate-head overlap example
does not establish that prerequisites require the same coherence change.

Required connected controls instantiate a published raw factory with a live
View and aggregate, reject stale use and erased/full-Names metadata, and repeat
independent Core checking and transformation. A raw factory in the native
coroutine path must exercise actual opaque import, serialization and execution
after source/image removal. These are elaboration/validation realization
obligations for existing support substitution, not new canonical atoms or an
additional theorem about the Source inference algorithm.

### Completion of inferred callable metadata

An unconstrained expected callable is not a written empty-support contract.
The plain nested function `fn(left) { fn(right) { left } }` exposes a sequencing
gap: its completed inner type is `(B -> A) @ {support(A)}`, while eagerly
committing the expected inference root to bare `B -> A` leaves a stale bound.
Separate capture-contract inference from effect-row inference.

Select the following bounded Source realization:

- After ordinary zonking, only an authenticated, still-unsolved inference root
  of kind Type may take this path. Known function types, written
  qualifications and aliases already solved to those contracts stay in check
  mode.
- Function exposure allocates the same domain/codomain checking shape but
  carries the original root as a pending completion target. It does not commit
  that root to the provisional bare arrow. Keep existing ambient rows and
  effect inference unchanged.
- The pending target permits capture inference for the completed callable.
  For fixed-U, unscoped closures, an exact registered unsolved Type actual may
  use the existing private support debt. Missing selected-method facts,
  unsupported evidence and unresolved Scope authority remain refusals. A debt
  supplies no empty support, validity fact or new use permission.
- At completion, ordinary unification checks the pending root against the
  complete callable, including q/rho. Any intervening solution must agree;
  never overwrite an authenticated solution. Existing binding generalization
  then solves ordinary shape variables and zonking discharges actual support.
- Preserve final capture/Names/usage and no-private-publication checks. Charge
  staging, traversal and completion before work; restore root/type/row/private
  state on refusal while retaining the spent work prefix.

This adds no body-authority queue or canonical type form. It does not select a
kind-checking waiver. The measured Source candidate-kind barrier has the
separate bounded interpretation below. Required
controls retain the exact original nested-function inference, capture-free and
known-input baselines, genuine generic full carriers, projection-only and L/A
refusals, written-empty and solved-alias contracts, unchanged row behavior and
exact/short/fresh/same-candidate failure accounting. Independent Core remains
unable to consume Source-private debt.

#### Source-private support kinds and occurs dependencies

Delayed completion reaches a private support ID while authenticating the
candidate solution's kind. The ordinary visitor asks the genuine-formal
registry about every SupportParameter, but the Source marker is deliberately
absent there. Select a borrowed Source-only kind view containing the issued
debts, inference facts, ordinary solutions and authentication flags:

- Only an issued ID in a SupportParameter occurrence may use this view. Before
  consulting an existing temporary kind entry, reject private IDs in ordinary
  Type, Scope, row-tail and binder positions. A legal occurrence cannot license
  a later illegal use of the same ID.
- A charged exact debt lookup must yield `Type::Inference(i)`, registered with
  kind Type. If i has a solution, it must have the normal authenticated-solution
  provenance. Missing or rolled-back IDs, wrong kinds and unauthenticated
  solutions refuse. Compound debt actuals remain unsupported by this admission
  unless ordinary normalization has already eliminated their private marker.
- Insert the temporary kind classification only in this invocation's kind
  environment. Do not register a genuine formal, substitute the ordinary
  actual's shape, discharge support or grant validity/use permission. The kind
  view is not a certificate that a candidate contains no private metadata.
- Source occurs checking follows each admitted private support marker to its
  exact actual inference and ordinary solution graph. Use charged traversal
  and visited/cycle bookkeeping. A support-only edge must not hide a direct or
  transitive recursive solution such as a root occurring in its own retained
  support.
- Canonical/default kind checking receives no Source view. Before helper or
  canonical publication, normalize ordinary Type/row metadata and retain every
  existing no-private and final capture/Names/usage check. Genuine bound
  generated formals retain their normal canonical path.
- Completion stages its fallible Core production before the final ordinary
  root unification. On refusal, restore appended builder nodes/binders,
  pending closure records and private debt state; ordinary unification restores
  its failed type/row/inference mutations. Preserve the spent work prefix.

Required evidence includes the original nested-function inference, legal versus
illegal marker roles in one candidate, genuine generated binders, rolled-back
and forged markers, wrong-kind/unregistered actuals, unauthenticated solutions,
hidden direct/transitive occurs edges, final no-private publication and
exact/every-short/fresh and same-Elaborator reconstruction controls for the
completion state named above. This does not make an aborted public elaboration
resumable or establish rollback of earlier context/cleanup mutations. This extends Source
bookkeeping for existing type inference. It adds no canonical form or theorem
about the compiler to the bounded Lean result.

## Lessons from the frozen implementation

The paused delivery is retained at local commit
`38692c7b9fdf8d4c20ecdaa9810d42b047c804e5`. Its tests, failures and reviews
provide implementation evidence at their recorded pins, not current language
truth or proof of the revised design. The paths below refer to that frozen Git
tree. Retrieve its evidence catalogue without resuming the worktree:

```sh
git show 38692c7b9fdf8d4c20ecdaa9810d42b047c804e5:docs/tasks/evidence/effects-as-interfaces/rule-to-derivation-catalogue.md
```

- **Allocation crosses generated-call boundaries.** The tuple controls check
  selection before field evaluation, left-to-right fields and allocation after
  those fields using the saved view. Method wrappers and closures also need
  allocation. Ordinary continuation composition must account for their real
  construction effects and storage at the actual construction point. Dropping
  `Comp` removes a representation, not those operations. Frozen sources:
  `tests/effect_runtime.rs::tuple_selects_its_view_before_fields_and_allocates_after_them`
  and the catalogue's tuple, direct-region and constrained-application sections.
  The distinct native allocator-provider path remains unestablished there.
- **Service selection has several lifetimes.** The returned-callback and
  clause-context controls distinguish invocation-time service selection from
  installation-time clause context. Driver controls also distinguish a live
  installation from a stale activation, sibling or older same-effect handler.
  The revision must preserve the required distinctions through ordinary values
  and evidence for admitted programs. Frozen sources:
  `tests/effect_runtime.rs::returned_captured_callback_uses_each_invocation_handler`
  and `docs/tasks/evidence/effects-as-interfaces/clause-driver-focused-20261104.json`.
- **Resumption does not finish the clause.** The completion repair distinguishes
  consumption of the selected continuation from remaining clause execution.
  Requests can occur before or after resume, and tail and strict forms must
  preserve their order. Keep these control obligations when replacing the
  worker driver. Frozen source:
  `docs/tasks/evidence/effects-as-interfaces/clause-completion-focused-20261104.json`.
- **Method schemes belong to declarations.** The earlier observed-instance
  collector could not admit a second distinct instance of the same operation.
  Its replacement publishes the declaration's generic method and checks actual
  instantiations. Linked method evidence is checked against its defining
  publication, not authenticated merely by a matching signature or catalogue
  allocation. Preserve exact identities and evidence scope without retaining
  worker-specific Source/value parameter pairs. Frozen sources: the catalogue's
  declaration-owned interface section and
  `docs/tasks/evidence/effects-as-interfaces/effect-runtime-investigation-20261104.json`.
- **Imports and transforms cross auxiliary evidence too.** Review found missing
  local-producer checks in several relocation consumers. A later rejection path
  copied a deep type before validation and iterative cleanup could own it.
  Reuse the lessons about complete relocation, bounded rejection and small-stack
  behavior; reassess the inventories and metadata required by the simpler
  design. Frozen source: `docs/tasks/effects-as-interfaces-plan.md`, ordinary
  method-evidence repair history through `b49a9a4d`.
- **Recursive construction exposed a worker-specific mismatch.** The frozen
  investigation observes a computation-wrapped initializer where the ordinary
  recursive binder expects a function. That is evidence to remove the worker
  assumption, not evidence that ordinary recursion needs a new admission rule.
  Retain the real allocation, initialization-order and capture obligations.
  Frozen source:
  `docs/tasks/evidence/effects-as-interfaces/recursive-worker-investigation-20261105.json`.
- **A passing component need not reach the intended consumer.** The monomorphic
  evidence inventory was produced before Source checking later failed; its
  structural application was not a validated program or runtime result.
  Likewise, native controls blocked in Source did not establish allocator
  execution. Acceptance must name and reach the actual consumer. Frozen source:
  `docs/tasks/evidence/effects-as-interfaces/monomorphic-evidence-application-focused-20261105.json`
  and the recursive investigation above.

Use these seams to choose early connected checks, not additional layers to
reproduce. Reassess each reusable patch and test against the revised contracts.
Worker type pairing, computation wrappers and their special construction rules
do not transfer merely because the frozen implementation needed them.

The resource comparison must include a genuinely scoped backing value and
cleanup through admitted exits. DN-0063's returned-reader probe used a nominal
integer wrapper and existing binaries; it establishes neither scoped backing
validity nor the proposed capability annotations. See its
[evidence and limits](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md#observed-returned-callback-behavior).

## Foundation acceptance and wholesale-removal checkpoint

The 2026-11-13 instruction selects the next design/planning checkpoint: reconcile
the retained bounded foundation, specify the wholesale-removal delta and prepare
one connected implementation plan. It does not declare the broader foundation
implemented. The [task-owned plan](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans)
maps rules, published witnesses, consumers and evidence at `a25d8653`, and records
the remaining implementation and proof obligations. The specification remains
current authority; the removal contract below describes transition semantics.

On 2026-11-14 the user authorized deleting all retiring legacy machinery and
its dedicated tests. The migration preserved ordinary typing, managed
construction, native calls and compiler macros. The connected plan records the
deletion order and verification. The
[retained integration](../tasks/effects-resources-requirements-gap-audit.md#retained-integration-and-acceptance-2026-11-21)
records the implemented and independently reviewed result.

### Retained foundation and proof boundary

Retain the implemented fixed linear/affine/unrestricted permissions, actual
capture-derived callable qualifications, retained support, complete lexical
Names, fresh constructorless Scope, monotone authority transitions, held-value
framing and ordinary interface evidence. These rules apply to explicit values
and calls, including one-shot, discardable and repeated-entry protocols.
Permissions belong to the actual captured state: a linear capture cannot acquire
weakening or contraction by being called a continuation. An affine capture
permits omission but prevents repeated entry. Repetition requires reusable
captures; owned residual work instead travels through explicit linear successors
and a consuming settlement protocol. The retained cases are sequential and
normal-return; they do not promise implicit stack capture, cloning or rollback.

The full type, support and phase contract crosses an opaque interface. Importers
check that contract rather than inspect the provider's body. Independent Core
validation derives the same general usage, support and authority obligations
from the linked representation. It is not a second effect-specific policy.

This checkpoint distinguishes checked contracts from their realization. A
foreign-abstract authority prevents Ash construction and representation
elimination, but its signature does not prove native freshness, isolation or
release. Those are explicit primitive assumptions until verified native code
and a correspondence argument discharge them. The existing Lean results prove
their named finite models, including fixed-U support substitution; they are not
a soundness theorem for Ash inference, elaboration, the evaluator or native ABI.
Full substitution, preservation/progress and compiler/runtime correspondence
remain proof work. General permission/phase polymorphism and abnormal-outcome
cleanup remain language extensions, rather than prerequisites for deleting APIs
whose semantics are deliberately retired.

### Authorized managed-construction slice

The subsequent 2026-11-13 instruction to continue authorizes implementing this
ordinary construction contract under the
[connected plan](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans).
It includes removal of Source region/using and custom-provider selection in the
same slice. It does not authorize a parallel storage profile, replacement
resource builtin or silent extension of the remaining control rules. The rest
of the wholesale-removal contract below was subsequently authorized on
2026-11-14 and remains undelivered.

Use existing common Core construction and authenticated intrinsic families
where their independently checked contracts suffice. Source callable rows no
longer acquire an implicit allocation requirement; ordinary constructors,
closures, evidence/recursive wrappers and buffer/integer operations follow the
same contract in every admitted graph. Preserve exact explicit requirements,
open-row/lacks constraints, q/support/Names/chi and nominal/evidence identity.
Retire allocation-provider admission without removing the separate handler
`using store` association. Distinct retiring resource operations may retain
their own Core representation until their consumers are replaced, but cannot
intercept ordinary construction.

Storage reservation and checked initialization must precede publication.
This requires fallible preparation of the actual persistent backing, not a
temporary reservation followed by another unchecked persistent allocation.
Existing paid temporary integer arithmetic remains an implementation helper;
this slice does not promise recovery from every host-library or global-allocator
failure. Its result still needs actual prepared managed digit backing before
publication. The distinction preserves the existing arithmetic boundary rather
than introducing another integer type or arithmetic dependency.
Native flat pointer-pair replies require all fallible preparation before C and
infallible publication afterward; replace both the independent Core Host-backing
proof and runtime Host-owner dependency with this actual managed preparation.
Preserve exact binding/ABI/Scope checks. Transport authenticated quotation and
constructor provenance to the retained common nodes without weakening origin,
membership or work checks. Compiler-host dispatch and broader native/control
retirement remain for the following slice.

The first opaque Packet/factory example is a connected implementation checkpoint,
not completion. Acceptance covers tuples/nominals, callable environments,
evidence/recursion, String/Bytes, unbounded Int/intrinsics and native pair replies,
including imports, independent Core, transforms, images, actual native execution,
post-return observation ownership and precise removed-form refusals. Preserve
structured exhaustion, unchanged stack/work limits and fresh retry evidence.
The selected storage contract is:

Remove source-selected allocation and the default allocation service as an
Ash-visible requirement. Ordinary construction of tuples, nominals, closure and
evidence environments, buffers and unbounded integers uses implementation-managed
storage. It cannot call an Ash allocator, dispatch to a handler or expose a
release capability. This changes current allocation rows and interception
behavior; it is not a rename of the region provider API.

Preserve operand evaluation order, initialization before publication, ordinary
value semantics, recursive-construction checks and all dependencies of actual
fields and captures. Managed backing remains valid throughout evaluation and
while the supported evaluation/observation owner retains the result. Returning
from the evaluator is not permission to free backing still needed to observe
that result. This does not add an API for invoking an extracted Rust closure
value after evaluation, or choose tracing collection, reference counting or a
particular arena implementation.

Implicit managed backing introduces no source-selectable Scope. Explicit
Scope-indexed foreign values still retain their actual support and obey early
close, frame and lexical-exit checks. Construction cannot erase those facts.
An immediate integer and a backed integer retain the same mathematical meaning;
backend representation no longer makes an ordinary result depend on a removed
selected-region identity. Foreign address validity and an explicit user-owned
arena are separate contracts. No replacement resource builtin is introduced.

### Proposed control and requirement disposition

Retire source `effect`, `perform`, `handle`, `resume`, `discard`, `hook` and
`register`, and their implicit dynamic selection, delimited-frame ownership and
structural close semantics. Retire the resource/cell, region/using, cleanup,
retained Store and pinned-worker APIs listed in the
[removal catalogue](../design/effects-logic/legacy-resource-removal-catalogue.md).
Neither a compatibility interpreter nor automatic CPS conversion is required.
Later macro notation must expand to the accepted ordinary contracts; it cannot
restore a hidden capability or exempt a program from usage and lifetime checks.

Normal implicit-capture abandonment and its cleanup traversal are among the
retired semantics. Explicit abandonment remains permitted only when the actual
value admits omission, or an ordinary consuming operation settles the same
owned obligations. Consuming a linear wrapper alone does not prove invocation
of its saved action. There is no implicit finalizer or guarantee that arbitrary
exception, cancellation, engine failure or divergence completes a protocol.

Keep exact computation requirements, their identity/argument authentication,
substitution, equality, open tails and lacks rules for retained primitive
boundaries. Passive foreign symbols still introduce exact symbol requirements;
their optional ordinary callable retains the original binding, ordered Scope
actuals and phase contract. Native admission consumes only the corresponding
authenticated requirement. It must invoke the native boundary without capturing
an unpassed Ash remainder, and must preserve the existing ABI and work limits.
Source handlers can no longer override a foreign symbol. An unbound or residual
runtime requirement still rejects entry; this proposal adds no arbitrary row
union, requirement kind or permission polymorphism.

Compiler-only syntax host requirements also have a real consumer. Preserve
the existing expression/declaration macro functionality and its authenticated
expansion environment, provenance and budgets. The proposed boundary admits
these operations only under the compiler host, without a runtime service or
user-defined effect declaration. That phase separation is an implementation
obligation, not an existing guarantee of runtime linking. Before deleting shared
request/control machinery, give both the foreign and compiler-host consumers an
explicit typed invocation path. Choose its minimal Core representation under
AD-0007, without requiring a new source type form. Broader effects/resource
sugar and the two recorded macro interoperability limitations remain separate
work; preserving a currently supported macro host is part of this removal.

### Removal acceptance boundary

The implementation must remove producers and final consumers together across
Source, checked-module summaries, linked Core, supported transforms, private
images and execution. General operation rows, foreign invocation and compiler
work accounting survive because they have retained consumers. Dedicated owner,
Store, worker and implicit-continuation records do not survive under new names.
Old private images cannot authorize a deleted facility; update image identity
and retain bounded rejection against the new expected facts.

Tests for retained construction, usage, lifetime, evidence and completion
properties move to their ordinary production consumers with their distinguishing
oracles intact. Tests that establish only retired identity-specific behavior
leave with that behavior. Legacy scheduling/network libraries have no mandatory
compatibility API: retain only explicitly rewritten ordinary examples, and
preserve independent resource-free types and codecs. Update the specification
with each implemented semantic delta. The broader task stays open until the
connected retained and removed-feature paths, independent review and fresh
checkpoint gates cover the whole transition.

## Current behavior

The [specification](../../spec/README.md) remains normative. Current Ash has
ordinary functions, closures, nominal types, constrained schemes and interface
evidence. The [effect rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#effects) separately
define exact effect identities, runtime nearest matching handling, structural
one-shot/nonescaping resume capabilities and checked discard.

Current [generic cells](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#generic-cell-foundation),
[cleanup](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cleanup-actions) and
[Store](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-retained-control) retain dedicated
contracts and consumers. [Managed construction](../../spec/static-semantics.md#managed-construction-and-dependencies)
uses implementation storage without Source region/provider selection.
[Fixed usage permissions](../../spec/static-semantics.md#value-usage-permissions)
and [qualified values and lexical authority](../../spec/static-semantics.md#qualified-values-and-lexical-authority)
check actual capture, support, lexical formation and monotone authority
transitions. These bounded rules do not provide general permission or phase
polymorphism, arbitrary capability rows or abnormal-outcome completion.
`EffectRow` remains a computation requirement rather than an ordinary nominal
or interface argument; see the [kind rules](../../spec/static-semantics.md#kinds-monotypes-and-schemes).

## Proposed behavior

### Ordinary operation and callable contracts

An interface states operations and type relationships; an impl supplies
methods/evidence; actual handler values supply state. They are distinct roles.
For an operation with operand `P` and reply `Q`, the ordinary CPS shape is:

```text
op : (H, P, Q -> A ! E) -> A ! E
```

`H` is the actual service value, `A` is the selected answer contract, and `E`
accounts for continuation and implementation requirements. `Q`, a helper's
own result and `A` need not be equal. This is a contract skeleton, not a
complete lifetime, ownership or completion rule. The shared design must
state its missing general premises before claiming those guarantees.

The explicit program calls an interface method to request an operation and
calls its continuation to resume. Selecting a handler supplies a lexically
available service value and its evidence through ordinary bindings and calls.
It does not require a new installation, perform or resume special form.
The author states the continuation boundary; the implementation does not
capture an implicit stack or reopen an opaque caller to discover it.

Named generic helpers may quantify over ordinary answer types and rows.
Passed, returned and stored functions retain their actual ordinary contracts.
No monomorphic target gains hidden answer polymorphism. Signature and type
checking do not select another calling convention after a mismatch.

### Lexically scoped services and typed dependencies

Use the lexical binding of a service to determine what a computation can
explicitly use. A helper can abstract over a service argument supplied at
invocation, or a closure can deliberately capture a particular installed
service. Defining a function within a service scope does not itself force
retention. Two installations can share an implementation while having
different state, identities and lifetimes.

The general contracts must distinguish:

1. Operations or services required when a function is invoked.
2. Particular service installations retained by a value or continuation.
3. Backing-storage dependencies of the value's own representation and contents.

The same distinctions govern effects and resources. A reader can retain a
reference while taking its read service at invocation; another reader can
retain a particular service. Both still require valid reference backing.
An empty access annotation does not prove lifetime independence.

Specify the general introduction, scope, abstraction and composition rules
for these dependencies through closures, data, selected evidence, recursive
construction and opaque imports. Lexical bounds are the initial policy.
Neither an effect name nor equality of handler types identifies a particular
live installation. A resource-specific body analysis is not a substitute for
the missing general contract.

### Resources as ordinary service implementations

An arena, file or access endpoint is an ordinary value with ordinary typed
operations. Allocation, reads, writes, access restriction, acquisition and
release are Ash functions or interface operations, backed by general runtime
or FFI operations where necessary. No primitive resource category, kind or
universal compiler-recognized resource interface is selected.

One lexical arena supports many allocations. Access to an allocation is not
release ownership of its arena, and a mutable binding does not imply a separate
backing owner. The resource contract must relate actual storage, access and
release and establish which results can survive its scope.

Restriction or capability decomposition explicitly produces new values whose
types state their operations and shared referents. Existing names keep their
types. Under unrestricted usage, retaining the original access remains
possible; no consumption, revocation or exclusivity follows merely from a
split signature. DN-0063's value capability rows are a working candidate;
nominal types and interface relations remain a comparison. Their precise rules
are not accepted by this proposal's direction alone.

### Completion and usage

Ordinary continuation calls express resumption. Returning without invoking a
continuation can abandon subsequent computation, but does not itself perform
resource cleanup. An explicit completion function can implement a policy only
under a contract relating it to the same owned work and valid service context.

The joint design must account for normal return, resumption, admitted
abandonment, method work after resume, and unfinished cleanup. Starting a
completion is distinct from finishing it. State which control paths are
admitted and which general rules establish release ordering and preserve
required outside completion. A post-return callback alone is insufficient.

The implemented bounded usage rules do not provide general usage polymorphism.
Bare ordinary arrow types do not prove
one-shot invocation, nonescape, consuming splits or cleanup when dropped.
The foundation now designs one-shot, multi-shot and discardable control
together, including retained-template settlement. A narrower implementation
may be scheduled after its rules and exclusions are agreed. Backtracking and
rollback are not implied by multi-shot. Early close must consume actual owner
authority, invalidate dependent uses and preserve required outside completion.
The proposal cannot promise these properties solely from an ordinary arrow.

### General language support and context candidates

Select new general type rules only against concrete explicit effect/resource
programs. The rule record must identify its producer, published contract,
consumer and positive/negative evidence. A required but missing general
mechanism is a design gap, not permission to implement effect-specific magic.

#### Row parameters

The proposed nominal/interface `EffectRow` parameters, substitution and lacks
support remain candidates where actual ordinary contracts require them. The
same applies to function-effect compatibility and shared-row inference. State
their admitted argument kinds, variance, equality/inclusion evidence and
ambiguity behavior before relying on them. Independent abstract tails are
not silently equated or given an unrepresentable union.

#### Context views and composition

Explicit handler values may be sufficient for a bounded program. A general
`Context<R>` is a candidate for forwarding a collection of services through
open-row boundaries, not a mandatory compiler-owned foundation. If retained,
show its author-usable type and operations, including heterogeneous answer
contracts, exact instance identity, substitution/coalescing, shadowing and
opaque tails. Permitting a row parameter alone does not establish that
representation. A same-typed service from another installation is not
automatically interchangeable.

### Compatibility and transition boundaries

The base slice introduces no new effect or resource syntax and performs no
automatic CPS conversion. Existing surface forms and dedicated mechanisms
remain current until a retaining transition explicitly replaces their
consumers. A passing explicit library example does not retire them.

Existing resource, cleanup, Store, allocation and independent Core validation
obligations must have an explicit disposition. The old compiler-owned owner,
close and Store bridges are compatibility candidates, not mandatory new work.
Choose any bridge only for a named consumer after agreeing the shared
contracts and comparing its cost with direct replacement. The retained Store
implementation can remain outside a bounded first slice, but any crossed
boundary must preserve its actual admission and completion obligations.

## Semantic delta

The intended transition is a common typed foundation for explicit CPS effect
services and lexical resource services. Policies belong in Ash; any needed
language extensions establish general callable, evidence, scope, dependency
and completion relationships. The bounded slices above select implemented
extensions. The wholesale-removal checkpoint specifies the next proposed changed
programs and removed dedicated paths; implementation and verification remain.

Lexically selected explicit service values add no automatic ambient-handler
lookup. Mapping existing effect syntax and its nearest-handler behavior onto
this foundation, including the earlier installation-time clause-context
candidate, belongs to the separate syntax proposal. No such source semantic
change is accepted implicitly by this base design.

## Affected specification areas

- [Kinds, monotypes and schemes](../../spec/static-semantics.md#kinds-monotypes-and-schemes):
  any selected general parameters, dependency and callable contracts.
- [Interfaces](../../spec/static-semantics.md#interfaces-and-constrained-schemes)
  and [effect rows](../../spec/static-semantics.md#computation-types-and-effect-rows):
  ordinary evidence, row composition and compatibility where required.
- [Managed construction and dependencies](../../spec/static-semantics.md#managed-construction-and-dependencies),
  [cleanup](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cleanup-actions) and
  [retained control](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-retained-control):
  the explicit retained/replaced boundary, without silently removing guarantees.
- [Elaboration and typed Core](../../spec/elaboration.md): general contracts,
  publication, relocation, validation and execution consumers.

## Resulting specification truth

After a complete accepted transition is implemented and integrated, the
specification must state the chosen general typing and execution rules, the
explicit library contracts they support, retained operational boundaries and
known usage limits. This proposal is not yet that complete transition.
It does not make surface-sugar expansion or its DX part of the base result.

## Interactions

DN-0063's research comparisons guide both halves of the design. Their guarantees
do not transfer automatically to Ash. Lexically scoped capability dependencies,
many-object arena access and structured finalization are tests of the common
foundation, not reasons to add a parallel resource mechanism.

[CP-0031](CP-0031-remove-legacy-integer-cell.md) remains a separate proposed
migration, not a prerequisite or successor-API obligation for this wholesale
removal. The current generic cell is evidence, not the permanent per-variable
resource model. Current [expression syntax](../../spec/syntax-expansion.md)
expands into ordinary expressions; broader declaration/CPS macro support is
not a dependency of this base.

[TASK-0065](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md)
plans the common foundation. TASK-0063 stays frozen; TASK-0064's retirement
scope follows verified replacement slices. The new syntax/DX task has its own
later semantic authority and cannot delay base acceptance merely because
surface notation or source mapping remains unfinished.

## Non-goals

No new `effect`, `perform`, `handle`, `resume`, `discard` or `let mut` sugar,
automatic function conversion, or expansion-specific DX is implemented here.
Ordinary diagnostics and source provenance remain required.

The bounded slices select concrete usage and sequential repeated-entry rules;
they do not select complete permission/phase polymorphism. Backtracking, independent-process
lifetime relations, reclamation or revocation outside checked lexical owner
transitions, a complete filesystem/FFI API and an obligatory memory policy
remain outside its target.
It does not authorize implementation, integration or disposal/resumption of
the frozen worktree. Those exclusions do not waive crossed-boundary obligations.

## Required evidence

- Execute explicit interface/function programs without relying on effect or
  resource sugar. Distinguish operation reply, helper result and answer types,
  including a `Unit` reply/helper followed by an `Int` answer.
- Show passed, returned and stored callable contracts, generic instantiation
  and intended type, row and evidence rejections. Do not publish two forms of
  one function or reopen opaque bodies.
- Show lexically selected services, shared impls with different state, an
  invocation-supplied service and a deliberately retained service. Classify
  nested and heterogeneous boundaries from actual ordinary contracts.
- Use genuine scoped backing: one arena, at least two allocations, ordinary
  access, valid enclosing dependencies and rejected younger escape, including
  closures and evidence. A nominal integer wrapper is not this evidence.
- Check delayed read versus snapshot and access restriction/decomposition,
  preserving backing dependencies and explicitly recording unrestricted usage.
- Use a non-memory disposal example to test the same general completion
  contract. Cover normal completion, resume, admitted abandonment, post-resume
  method work, disposal order and unfinished completion.
- For every selected general extension or retained bridge, name the rule,
  producer, published facts, actual consumer, failure cases and known gap.
  Account for current cleanup and Store consumers without mandating an unused
  temporary bridge or claiming unique use/nonescape from ordinary arrows.
- Verify allocation/construction order, imports, linking, transforms,
  independent Core validation and native/private images through one production
  path. Classify reused frozen evidence within its recorded scope.
- Accept the exact semantic delta, general rules, boundary map and complete
  delivery plan before implementation. Syntax/DX evidence is a separate task.

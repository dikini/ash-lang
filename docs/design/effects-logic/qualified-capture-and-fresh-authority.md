# Qualified capture and fresh lexical authority

This extension of [DN-0063](../DN-0063-resources-through-typed-capabilities-and-handlers.md)
and the [common typing record](common-typing-judgments.md) answers the user's
2026-11-12 instruction to complete qualified capture and lexical support, then
connect early close and actual completion through an opaque interface.
[CP-0032](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-qualified-capture-and-fresh-authority-slice)
bounds the authorized product transition. This is a design and proof record,
not current language truth or a whole-language soundness claim.

## Why an ordinary address wrapper is insufficient

Suppose `Owner` is a linear nominal whose representation is unrestricted
`Foreign.Address`. Client use checking can forbid duplicating an Owner. Its
defining module can nevertheless unpack one Owner, copy the address and build
two Owners, each consumed once. It can implement `close` by discarding that
address without invoking native release. It can also issue a View referring
to unrelated storage. None of these violates structural use of the wrapper.
Opaque publication prevents clients from constructing these values; it does
not prove the defining implementation's representation invariant.

Linearity proves conservation of an admitted value's uses. It does not prove
that raw bits denote an allocation, that the allocation is live or unique,
that two views refer to it, or that a native operation actually releases it.
A linear qualification on raw Address cannot repair this: an unrelated raw
address can be qualified linearly too. Native ownership requires an admitted
producer and representation invariant, and every checked wrapper must preserve
that invariant by moving its actual authority fields.

The selected primitive boundary is a general **foreign-abstract nominal**.
It has no Ash constructor or representation elimination, including inside its
defining module. Authenticated metadata supplies its fixed permissions, scope
parameters, support and ABI erasure. This is not a privileged resource name.
Ordinary source wrappers over such a linear field cannot duplicate the field.
Native freshness, referent association, access, release and ABI realization
remain explicit foreign assumptions. The native example tests the connected
implementation of those assumptions; source typing does not prove C code.

## Three distinct contracts

Use `tau = Qualified(A,q,rho)`, where `A` is an ordinary type shape, `q` is
linear, affine or unrestricted, and `rho` is a finite lexical support bound.
Linear grants neither weakening nor contraction; affine grants weakening;
unrestricted grants both. Qualifying a value can remove permissions and widen
its support bound. It cannot invent permissions or erase dependencies.

`Names(tau)` contains every scope named in shapes, arguments, results,
requirements and authority transitions. Formation requires these names in
the lexical scope context `Theta`. Retained support `rho` bounds actual fields,
captured evidence and backing. Thus a closed reusable function taking
`Authority<S>` may have empty retained support while its type still names S.
Neither name formation nor live support grants access authority.

Kind queries also use the checked lexical binder environment. A method-local
Scope formal may have a generated identity without being a nominal or canonical
registry declaration. Its actual `Forall`/type-abstraction binder supplies the
Scope kind after ordinary binder, kind and lexical-scope validation. Formation
and native instantiation must consult the same environment. A missing fact is
not a Scope proof, and a canonical non-Scope kind cannot be overwritten by a
fallback. These facts grant kind membership only, not freshness, liveness or
native authority.

For polymorphic contracts, support expressions also contain projections
`support(A)` for ordinary type formals and `support(evidence_i)` for required
witnesses. An unrestricted type actual can still retain S: `Box<View<S>>`
must retain that support. A lexical impl may retain S even when its interface
head does not mention S. Substitution instantiates these projections from the
actual value/evidence contracts; head types alone are insufficient. Ordinary
nominal support transformers are checked from retained fields, with a bounded
monotone fixed point for recursive declarations. An implementation subset
lacking these projections must reject the corresponding supported actual or
unresolved evidence capture explicitly, rather than erase its support.

`Psi` records each scope's phase, Unissued, Live or Closed. It contains no
second copy of ownership or completion. Ownership lives in ordinary linear
values. Callable shapes include a checked transition `chi`, a finite map of
phase preconditions and postconditions plus finite scope-apartness obligations;
omitted entries are unchanged.
Empty requirements do not imply identity chi. Phase endpoints alone do not
certify intermediate operations: ordinary bodies are checked sequentially.

The canonical computation contract therefore retains result type, requirements
and chi. Ordinary identity-transition arrows remain compatible with their
existing representation. Stored callables, opaque interface results, schemes,
substitution, transforms and images retain all three contracts. A named-function
side table cannot describe the same contract on a returned closure.

Generated constructor callables obey the same supported-use rule. Their payload
support determines Live-to-Live premises for concrete or Scope-formal indices;
merely naming S in a payload type does not establish retained support. The
canonical constructor scheme, term lowering and independent expected-constructor
typing must preserve the same inferred contract through imports and substitution.
Closed constructor code remains reusable even when its payload is linear.
Type-parameter-only `support(A)` keeps the bounded generic input-validity
premise; this does not grant an unknown frame permission to change phases.
Nullary constructors and foreign-abstract types gain no authority issuance rule.

## Capture introduction and consuming invocation

Capture inference uses actual free retained bindings, including hidden
evidence, rather than the surrounding lexical environment. Tuple, dictionary
and nominal construction recursively preserve field permissions and support.
The function value's permissions are the intersection of its captured fields'
permissions; explicit qualification may restrict them further. Its domain's
permissions are checked separately on every invocation.

This rule constructs a closure by transferring each restricted captured
binding once. `Cap` contains actual captured values, `B` its storage support,
and `chi` is established by checking the latent body. Body demand is not eager
creation demand. The parameter and captured fields are checked independently.

```sequent
T-Qualified-Closure :=
  Cap split from the surrounding context without duplicating restricted authority
  body(parameter, Cap) checks under chi preconditions and establishes chi postconditions
  q subset_of intersection(permissions(v) for v in Cap)
  B union union(support(v) for v in Cap) subset_of rho
  rho subset_of live(Psi_now)
  Names(Function(domain,result,requirements,chi)) subset_of Theta
  ===>
  closure(parameter, body, Cap) : Qualified(Function(domain,result,requirements,chi),q,rho)
```

An unrestricted view capture can produce a reusable continuation. An affine
capture restricts it to affine; a linear capture restricts it to linear.
A linear argument type does not make closed function code linear. Transferring
a linear continuation accounts for one consuming use, not necessarily one
invocation. A consuming settlement method can discharge it without entering
the abandoned remainder, provided it accounts for every mandatory field.

The bounded implementation carries lexical Names through stored types. It
therefore requires free Names of actual captured values and latent code
metadata to remain represented in the full callable type. A dormant callable
may retain no support yet name S in its domain or transition; capturing it
cannot erase that name. Code may also mention S without capturing any value,
including in an erased type actual or an unused local annotation. A closure
whose stored type hides these dependencies is refused even if it would later
be discarded inside S. Accepting that local case while rejecting only escape
would require tracking code/environment Names beyond the stored type.

Free type or row parameters can also conceal Scope names after instantiation.
When their coverage cannot be established, the scoped checker must refuse the
unresolved footprint. Quantifiers and scopes introduced inside the code bind
their own indices; they do not become free dependencies of the containing
callable. This is a conservative implementation bound, not an enlargement of
retained support or a phase precondition derived merely from a name.

Source method occurrences can still contain registered placeholders before
selected evidence is materialized. In module checking, a contextual or written
callable contract can remain a candidate at that point: check known captures,
retain its full q/support/chi, and check the actual completed graph before
publishing any summary. Every global and implementation member participates,
including unused members. A missing ordinary binder or unannotated capture with
unresolved selected evidence remains unsupported; it cannot infer empty support.

Application evaluates the callee before its argument. The full callee support
is held live while the argument evaluates. Dispatch then opens the consumed
closure into code, transferred captured fields and active backing `B_active`.
Only the backing still needed by execution remains protected for the entire
call; transferred fields follow the body's ordinary context rules. Protecting
all original captures for the entire call would incorrectly forbid a closure
from consuming its captured owner to close the resource. Protecting nothing
would permit freeing the currently executing closure's storage.

The following opening rule states conservation of usable authority. It does
not require erasing every inaccessible physical copy of pointer bits.

```sequent
T-Open-Closure :=
  callee has a consuming use or unrestricted permission
  support(callee) subset_of live(Psi_at_dispatch)
  opening transfers usable captured authority without duplication
  code and transferred fields remain represented independently of retired storage
  B_active remains protected until return
  ===>
  open(callee) yields code, captured fields, B_active with the same callable contract
```

The local implementation checkpoint now derives actual free value/evidence
binders at Core admission and projects pure closures into a fresh Environment.
Three focused tests and independent review cover exact stored bindings, frozen
instantiation and cumulative work charging. Recursive reconstruction remains
outside that projection claim. Qualified capture inference and framed admission
still require their connected gates. Stored effectful callables are materialized
into a host Environment before invocation; their unique usable-authority and
backing claims also need checks and tests. Function domain/result types alone
do not establish either environment contract.

The bounded product admits only the authenticated default host/program
allocation route for managed Ash closures, tuples and dictionaries. Their
backing is independent of new foreign scopes, so `B_active` has no such scope.
Native signatures cannot accept or retain managed Ash values or callbacks,
or mutate their environments. Custom/nonentry managed providers and legacy
implicit capture remain rejected. General lifetime-indexed heap placement
still requires a nonempty backing-support model; it is not silently admitted.

## Live support and the outside frame

Qualified safe values require live support whenever read, moved, projected,
captured, passed, invoked or returned. A reusable stale source name can remain
inert after close; it has no use derivation. Raw Address remains unrestricted
inert bits outside this safe-value guarantee. A live view still cannot replace
the linear authority required by a read operation.

At a retirement transition, every active held operand and required outside
completion must remain valid. An unused weakenable value can be discarded
before the transition; a nonweakenable obligation cannot. This is a general
frame premise over the remaining typed context, not a resource-specific scan.

This rule composes an ordinary call. `F` includes active held operands and
mandatory outside work; it shares no nonduplicable authority with the callee
and argument. `apply(chi,Psi)` checks phase preconditions and updates only the
declared footprint.

```sequent
T-Qualified-Call :=
  callee and argument are evaluated left-to-right under the held-frame rules
  callee support survives argument evaluation
  opening yields captured fields and protected B_active
  argument matches the qualified domain without granting permissions
  apply(chi,Psi) = Psi_next
  F and B_active remain valid through the checked retirement footprint
  result support subset_of live(Psi_next)
  ===>
  call(callee,argument) returns the qualified result and establishes Psi_next
```

Body checking composes chi sequentially, checks alternative branches from the
same incoming state, and requires compatible outgoing phase assertions.
Unmentioned phases remain unchanged. Branches agree on each outgoing phase;
there is no implicit maybe-closed state. Retirement is derived from monotone
phase changes, not an independently trusted footprint annotation.
Opaque callers use the published contract. Source and independent Core check
the actual body against that contract. For example, evaluating an argument
that closes S while its already evaluated callee retains S rejects, even if
the callee is unrestricted. Closing S with an outside linear completion
retaining S also rejects.

Scope substitution need not be injective. Different formal names S and T
cannot establish disjoint activations. The body derives and publishes any
apartness it relies on; instantiation rechecks the substituted obligations.
Supported uses/captures contribute live preconditions, including Live-to-Live
contracts even when no phase changes. Those preconditions cannot disappear as
an empty row or identity-transition optimization.

Endpoint collision checks alone are insufficient. A generic body acquiring S
then T has two Unissued-to-Live endpoints; substituting the same scope for both
would make a naive deduplication admit acquisition twice. Its required S apart
from T obligation prevents that instantiation. Similarly, closing S and then
using a View of T requires proof that T survives, not just distinct spelling.
Canonical substitution reorders/deduplicates support and compatible endpoints,
rejects incompatible endpoints, and rejects every self-apartness obligation.
The bounded checker may infer conservative apartness; it must never assume it
from formal names or defer the check to an opaque implementation body.

The selected bounded **type formation** rule adds apartness between each
phase-changing key and every other scope named by the complete callable
contract, including outer Qualified support and transitive nominal/evidence
facts. This applies equally to annotations, interface methods, opaque schemes
and inferred closures, after their support is attached. It does not silently
strengthen an impl beyond its interface. Body checking verifies the formed
contract; constraints from locally fresh scopes can discharge at their exit.
The rule deliberately rejects some harmless aliasing. Changing callables
with unresolved framed type/evidence support projections reject until their
disjointness can be established. Pairwise Scope-atom constraints cannot prove
apartness from an unknown support projection.

Retained-support templates alone also cannot recover every transitive name. A
lexical `Hidden` whose representation is a closed callable naming S can have
empty retained support. A changing contract mentioning `Hidden` and retiring T
still needs T apart from S, even when `Hidden` stays inside its declaration and
can be discarded. Existing local-newtype nonescape does not establish that
formation premise. The bounded implementation must explicitly refuse such
hidden lexical Scope dependencies when actual parameters and authenticated
support do not expose them. Ordinary local newtypes without that dependency
remain admitted. A general solution needs authenticated nominal Names
transformers or finite representation expansion, distinct from retained-support
transformers. This is a demonstrated formation gap, not a demonstrated runtime
exploit.

## Lexical opening and fresh authority

Introduce general `Kind::Scope`; resource values remain ordinary types.
Formal Scope parameters use ordinary type-variable substitution. A
constructorless lexical nominal scope binder reuses `LocalNominalScope` as
its Core carrier with a new opening rule. An ordinary local newtype does not
gain that rule, issue authority or establish freshness.

Every execution opens a fresh semantic activation alpha outside the history
of both live and retired activations. Re-entering the same source site gives
a different activation even if native allocation reuses its address. Runtime
scope instantiations freeze the activation mapping at closure creation/call;
late lookup must not rebind a captured outer S to an inner execution's S.
The semantic activation may be erased only under the representation proof;
source-site nominal identity and pointer equality are not that proof.

This rule creates the Unissued phase, not an Owner or Seed value. A scope may
exit without acquisition or after closure. A Live acquired scope cannot exit.
Nonescape checks all names, not only retained support, including dormant
acquisition callable contracts, latent requirements, evidence and held roots.

```sequent
T-Fresh-Lexical-Scope :=
  alpha fresh outside issued-and-retired history
  check body with S mapped to alpha and Psi extended by alpha:Unissued
  outgoing phase of alpha is Unissued or Closed
  alpha absent from outgoing types, requirements, contracts, evidence and outside support
  local native requirements discharged by authenticated exact boundaries
  ===>
  scope<S> body returns its independent result and projects alpha from the actual outgoing Psi
```

Acquire consumes the ambient Unissued precondition and establishes Live;
release consumes ordinary linear authority and establishes Closed. A second
acquire while Live or Closed rejects. No nominal named Seed/Fresh/Owner or
interface named Resource receives special authority. Rank-two `withFresh`
would require higher-rank checking and the same freshness premise; it is not
the smaller first implementation.
The body may change an enclosing scope's phase under ordinary chi/frame rules;
exit preserves those actual changes rather than restoring the incoming state.
For example, closing an outer scope inside an unacquired inner scope is valid
when no required outside value depends on it.

## Foreign primitive and publication contracts

The selected fixture uses constructorless native Authority and View types.
Their ABI representation is a pointer; their permissions and support differ.
These are example library names, not compiler type families.

| Primitive | Ordinary type and checked transition |
| --- | --- |
| `acquire<S>` | `Unit -> (Authority<S>[L;{S}], View<S>[U;{S}])`, Unissued(S) to Live(S). |
| `allocate<S>` | `Authority<S>[L;{S}] -> (Authority<S>[L;{S}], View<S>[U;{S}])`, Live(S) to Live(S); a distinct payload/view under the same owner. |
| `read<S>` | `(Authority<S>[L;{S}], View<S>[U;{S}]) -> (Authority<S>[L;{S}], Address[U;empty])`, Live(S) to Live(S). |
| `release<S>` | `Authority<S>[L;{S}] -> Unit[U;empty]`, Live(S) to Closed(S). |

Read threads actual access authority. Its independently usable Address result
is a native-independent sentinel/snapshot, not an escaping resource pointer.
The C fixture acquires a handle and first mutable payload, then allocates a
second distinct mutable payload under the same authority. Copying the first
View does not establish a second allocation. Release frees both payloads and
the handle. The native assumptions include valid
non-null acquired authority, correct view association, isolation from other
live allocations, independent read results and actual release exactly once.
Acquisition and allocation are all-or-nothing on their normal-success contracts
and clean partial native allocation before failing. Native code must not
capture Ash control.

The ABI extension is a flat pair of pointers, not arbitrary C structs:
`struct { void *first; void *second; }` matched by generated Rust `repr(C)`.
Acquire, allocate and read return ordinary Ash tuples using this ABI. All managed result
storage/wrapping is preflighted before calls returning ownership, so result
allocation cannot strand a newly returned authority. Scope arguments erase
under authenticated erasure metadata; imported source cannot invent it.

Foreign libraries remain passive. An existing uppercase symbol declaration
may have Scope parameters, chi and an explicit lowercase `callable` member.
It publishes both its exact requirement identity and an ordinary closed
function ending in a native request. Exact protected `NativeInterpret`
boundaries are generated inside the fresh scope for locally instantiated
native requirements. They dispatch directly without capturing an Ash stack;
source handlers cannot override this route. Generic helpers retain their rows
until the local boundary discharges them. Root-only native/bridge discovery
must therefore extend to authenticated nested boundaries, preserving original
OperationId identities and frozen Scope instantiation. Merely collecting a
row label does not authorize a boundary or a host binding.

The general source notation selected for this slice is `linear (A -> B)` or
`affine (A -> B)`, optional `@ {S}` on a type, a callable suffix
`state {S: Live -> Closed}`, and `scope<S> { ... }`. Omitted q on ordinary arrow
annotations stays unrestricted; omitted chi is identity. A foreign-abstract
declaration states its ABI erasure without exposing construction. Macro DX
and alternate surface spellings remain secondary to these contracts.
The suffix is available in ordinary function types, interface methods and
opaque schemes. In `linear (A -> B) @ {S}` both annotations qualify the
callable; domain/result annotations require their own grouping. An annotation
is checked against actual capture/support/body facts, not a cast establishing
authority. Capture inference must solve delayed q/support constraints after
ordinary type substitution, then freeze canonical contracts before publication.
Source and Core feature admission includes qualified functions, support, chi
and Scope metadata even in programs declaring no restricted nominal.

A value restriction may still contain a checked Scope metavariable when an
argument is checked before the application's result equations. The restriction
can wait for those equations; it is not provisionally proved. Retain its actual
and expected types with charged, fallible storage, then zonk and replay the same
permission/support relation before publication or standalone completion. An
unresolved index or an invalid final restriction must reject. Ordinary unknown
support and resource exhaustion do not justify deferral. This does not solve a
metavariable by choosing a visible scope or change arrow/row compatibility.

## Actual completion through an opaque interface

An ordinary linear Ready wrapper owns Authority. An ordinary linear Pending
wrapper owns Authority and a real linear callable. The callable captures a
separately issued View with support S, takes and returns Authority, and has
Live-to-Live chi. It does not capture a second copy of Pending's authority.
`settle` unpacks Pending, invokes that callable, threads its successor and
constructs Ready. `close` consumes Ready and calls native release.

The action's support and authority domain make before-release ordering
observable to typing. Unpacking Pending, constructing Ready, closing it and
then invoking the saved action rejects. A phantom pending count or state label
would not prove invocation of that action. Linearity alone also cannot prove
ordering for an independent callback that needs neither S nor its authority.

The connected fixture uses `Complete<H>` with a method-local Scope parameter:
`complete<S: Scope> : H -> (Pending<S> -> Address ... state {S: Live -> Closed})`.
Its concrete `Complete<Host>` implementation returns code that captures neither
Host nor Pending; the client calls `complete(Host)(pending)`. The outer factory
has an identity transition. Only the returned arrow changes S, and its contract
contains no unknown H dependency. This respects ordinary interface occurrence
and implementation-key rules. A generic `impl<S: Scope> Complete<S>` instead
has a bare-variable selection key; adding H directly to that changing arrow
would also encounter the bounded unknown-support refusal. Neither rule needs
to change for this example. The connected admission gate remains required.

The client uses an imported opaque interface, two live views/payloads, a
reusable view-capturing callable invoked twice while threading authority, an
actual linear captured completion, settlement and **early** close. It uses
the independent snapshot afterward to produce 21. Additional concrete affine
capture/discard and linear capture/transfer cases distinguish all permissions.
Repeat and nested fresh opening tests distinguish lexical site from activation.
Source removal, supported transforms, image and native execution must consume
the same published contracts, without reopening opaque implementation bodies.

## Proof experiment and retention conditions

Add a new Lean file rather than changing the old explicit-token theorem
statements. Test whether the selected finite, sequential normal-return rules
derive capture permission bounds, single transfer at creation, support/name
substitution, fresh activation extension and frame-safe early close with an
actual scoped linear action. Include inhabited one-shot, affine discard and
repeated unrestricted entry, plus consuming replay with successor K_next.
Do not encode close safety as an unexplained global Boolean oracle.

Reuse the old demand algebra, ScopedTyping support pattern and fresh-opening
instantiation pattern at their stated boundaries. The old count-based
`Owner(s,0)` theorem does not transfer automatically to Ready/Pending wrappers;
the actual action and outside frame need a new invariant. The old protocol
allows inert stale View movement; this product's stronger safe-value policy
is not equivalent. Record theorem statements, native assumptions, Rust rule
correspondence and any missing bridges separately.

Retain the experiment if it exhibits these paths and derives the negative
cases from the rules. Revise the rules if it requires duplicated authority,
nominal-name privilege or a close-safety assumption hiding the property under
test. A standalone mechanization does not prove Rust extraction, every Core
traversal, source inference or runtime representation correspondence.

## Intentional boundary

This slice does not remove legacy builtins or implement the entire foundation.
The design accounts for one-shot, affine/discardable and reusable/multi-shot
ordinary continuations from the start. Sequential replay does not imply owning
stack cloning, rollback, concurrency or unrestricted duplication of a captured
owner. Mandatory linear fields still require consuming settlement on discard.

Type abstractions and recursive closures with unsupported restricted captures
or lexical support stay rejected until their introduction/opening and ownership
fixed-point rules are connected. Existing unrestricted recursion remains valid.
Bare generic Type parameters keep their existing unrestricted actual contract;
Scope-polymorphic closed reusable code and concrete restricted callbacks suffice
for this slice. Arbitrary heap placement and retained native callbacks remain
excluded. Later quota/native-error abort cleanup, cancellation, suspension and
exception/unwind completion are not proved by the normal-return resource case.
An all-outcomes claim needs those separate outcome and runtime guarantees.

Module global values retain the existing bounded restriction to closed reusable
values with empty retained support. Check that restriction after capture
inference and on imported facts; a function-shaped global does not exempt a
linear or affine callable. Closed reusable code may quantify over Scope and
name those formals in its domain/result without retaining an activation.
No new program-wide linear global-value ledger is selected.

## Mechanized results: qualified capture experiment

[QualifiedCapture.lean](QualifiedCapture.lean) and
[QualifiedCaptureExecution.lean](QualifiedCaptureExecution.lean) retain a finite,
sequential normal-return experiment. They import the existing demand algebra;
the earlier explicit-token statements are unchanged. The new model uses actual
authority fields and callable fields rather than the earlier pending-count
protocol.

| Result | Exact evidence and premises |
| --- | --- |
| Captures bound function-value permissions. | `capture_permissions`, `linear_capture_forces_linear` and `affine_capture_cannot_contract` derive the bound from actual flat captured fields and the declared permission check. `closed_code_with_linear_domain` separates a linear argument from retained captures. |
| Creation partitions bindings; latent demand is separate. | `CaptureSplit` requires a source partition and unique binding identities. `capture_selection_unique` and `capture_selection_conserves_owners` prove disjoint selection and owner conservation. `selected_linear_latent_once` uses the existing pathwise demand theorem for each binding. `creation_transfers_once` alone is only the one-transfer demand convention; it does not establish the partition. Distinct binding identities do not imply distinct authority. |
| Type names and retained support substitute separately. | `support_substitution`, `names_substitution` and `retained_support_is_named` cover concrete scope renaming. `dormant_contract_can_name_scope_without_retaining_it` and `empty_retained_support_does_not_allow_named_scope_escape` reject a dormant acquisition contract escaping on an empty-support argument. Symbolic type/evidence support projections are not inferred. |
| Fresh opening and retirement preserve activation identity. | `fresh_outside_history`, `extend_preserves_old`, `repeated_and_nested_opening_distinct` and `captured_scope_not_rebound` use a monotonically increasing activation history and a frozen substitution value. `unopened_scope_cannot_acquire`, `live_cannot_reacquire` and `closed_cannot_reactivate` establish the phase controls. `scope_exit_keeps_actual_outer_phase` and `inner_scope_does_not_reset_closed_outer` project the actual outgoing phase, without resetting outside phases. These are semantic opening/projection facts, not an Ash binder elaboration theorem. |
| Consuming opening conserves usable ownership and required backing. | `opening_conserves_usable_authority`, `opening_preserves_unique_authority` and `opening_preserves_backing` transfer actual fields. Source ownership uniqueness is a separate predecessor premise. `active_backing_cannot_close` protects resident backing. The host case requires native-independent storage; it does not prove Rust materialization implements that relation. `moved_capture_can_close_with_independent_active_backing` exhibits opening followed by release without protecting the moved owner's old capture support forever. |
| Ordinary support framing justifies early close. | Raw `Step.release` consumes an actual Authority and requires retirement-disjoint support of the retained frame. `release_preserves_supported_frame`, `step_preserves_valid` and `run_preserves_valid` derive live-support and unique-owner preservation from the predecessor and local rules, without an output-validity guard or a pending-count oracle. `step_authority_accounting` accounts for every rule; `run_authority_origin` traces an authority back to an acquire event or an initial authority. |
| Actual completion entry precedes retirement. | Pending is a pair containing Authority and a linear View-capturing read action. `settle_enters_actual_action` enters it and threads Authority. `retained_action_prevents_release` and `retirement_requires_actual_completion_entry` derive the scope-dependent ordering from actual retained actions. The event identifies the scope and the model's read code; it does not distinguish arbitrary callback identities or prove LIFO settlement. |
| All selected multiplicities have inhabited execution paths. | `one_shot_capture_moves_owner`, `affine_view_capture_can_discard`, `unrestricted_capture_replays_twice` and `consuming_receiver_returns_successor` cover consuming capture, affine discard, repeated unrestricted entry and an explicitly reconstructed K_next. `create_and_replay`, `create_completion_settle_close` and `connected_example_valid` connect acquisition, a second View occurrence, capture, repeated reads, completion creation, settlement and early close. |
| Aliasing is not ordinary freshness. | `aliasing_retire_and_keep_live_rejected`, `aliasing_equal_endpoint_acquires_still_rejected` and `scope_aliasing_can_destroy_owner_uniqueness` are concrete counterexamples. `coherent_substitution_of_injective` proves a sufficient injective-substitution case. It does not prove the selected, less restrictive source formation rule based on the callable's complete scope footprint and apartness obligations. `acquired_phase_rejects_second_issue` rejects actual sequential double issuance. |

The negative controls also reject latent linear copying despite a one-transfer
creation summary, stale safe-value use, a read action without actual Authority,
and retiring an already held reusable callee's support during argument
evaluation. `independent_linear_action_can_follow_close` is the contrary control:
an independent linear callback can run after close. Linearity alone cannot
establish a resource-dependent ordering.

The execution invariant covers **usable and held roots after weakening**.
Inert stale unrestricted names are outside that projection. Consequently the
experiment does not equate physical reachability with usable support or import
the earlier retained-reference theorem unchanged. Its two View occurrences
share one scope and authority; distinct native payloads, correct association,
independent snapshots and physical release remain native realization premises.
The model's fixed read code produces an independent scalar; it does not prove
the fixture's payload arithmetic or its output 21.

`eventPhaseChi` and `step_establishes_phase_chi` describe only primitive phase
endpoints and unchanged phases outside the footprint. They do not extract the
complete published callable contract: supported-use Live requirements,
apartness formation, sequential composition and alias-safe instantiation still
need the source/Core correspondence. `CallableContract` retains first-class
transition data, but the model does not establish opaque publication, interface
evidence construction or imported contract authenticity.

For ordinary constructors, `Step.pack`, `step_authority_accounting` and
`typed_step_supported_result` preserve actual fields, ownership and live support.
Together with `live_identity_contract`, these justify an unchanged Live-to-Live
premise for each retained concrete scope. `eventPhaseChi` gives structural
packing an empty phase footprint; it does not extract those use preconditions.
The product's constructor query therefore still needs correspondence for
authenticated nominal transformers, substitution and symbolic `support(A)`.
`closed_code_with_linear_domain` separates reusable code from its linear domain;
it is not a soundness theorem for Ash constructor lowering.

The ideal acquire/read/allocate/release constructors are the admitted native
contracts. The Lean value language is not an Ash construction API for native
authority. Flat capture selection, ordinary pairs and the finite read/close
code paths instantiate the selected rules; generic closure-body substitution,
symbolic support/evidence inference, all Core traversals, source inference,
foreign ABI realization, runtime activation erasure and native allocation laws
remain separate bridges. No abnormal outcome is included.

Both new files pass Lean 4.33.1 with `-DwarningAsError=true`. Their principal
`#print axioms` checks report only `propext`, `Classical.choice` and `Quot.sound`
where used; neither file declares a custom axiom or uses `sorry`. Reproduce with
the pinned toolchain, compiling dependencies before the new files:

```sh
mkdir -p /tmp/ash-qualified-capture-proof
export LEAN_PATH=/tmp/ash-qualified-capture-proof
ASH_LEAN=/home/dikini/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
$ASH_LEAN -DwarningAsError=true -R docs/design/effects-logic -o "$LEAN_PATH/ExplicitTokenProtocol.olean" docs/design/effects-logic/ExplicitTokenProtocol.lean
$ASH_LEAN -DwarningAsError=true -R docs/design/effects-logic -o "$LEAN_PATH/ExplicitTokenDemand.olean" docs/design/effects-logic/ExplicitTokenDemand.lean
$ASH_LEAN -DwarningAsError=true -R docs/design/effects-logic -o "$LEAN_PATH/QualifiedCapture.olean" docs/design/effects-logic/QualifiedCapture.lean
$ASH_LEAN -DwarningAsError=true -R docs/design/effects-logic -o "$LEAN_PATH/QualifiedCaptureExecution.olean" docs/design/effects-logic/QualifiedCaptureExecution.lean
```

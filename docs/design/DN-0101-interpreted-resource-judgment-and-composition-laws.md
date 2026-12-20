# DN-0101: Interpreted resource judgment and composition laws

- ID: `DN-0101`
- Status: exploring
- Related: [DN-0100][foundations], [DN-0032][composition],
  [DN-0055][regions], [DN-0034][verification], [DN-0090][borrowing]

## Question and result

Can the six semantic foundations identified by DN-0100 share a single
resource judgment with independently provable composition laws?

A candidate separates three related judgments. Formation identifies which
resource entries can be composed. Interpretation relates the entries to an
admissible execution and its backing state. A computation judgment relates
changes in interpreted resources to operations, observations and outcomes.
This division permits a structural proof of context associativity and exact
accounting, and a conditional proof of computation composition. It also makes
explicit which providers need stronger compatibility, interference, observation
and progress laws.

The candidate is sufficient to state the safety obligations of every domain
in DN-0100, including the obligations at their composition boundaries, when
supplied with the corresponding execution model and interpretation. The laws
alone cannot derive those models. The note gives a construction and local
proofs rather than a completeness theorem for arbitrary programs or all
possible provider theories. It is an informative extension of DN-0032 and
DN-0055. No source syntax or current language change is proposed.

## Current semantic boundary

The [qualified value rules][qual] already distinguish use permission,
retained support and lexical Scope names, and track monotone normal-path
Scope phases. The [effect row rules][rows] identify exact operations through
an unordered, idempotent collection of effects. The [logical fragment][laws]
and [callable contracts][contracts] admit bounded pure reasoning with
explicit assumption provenance. Effectful trace assertions and their
refinements are outside the current contracted-callable fragment. The
following judgment would extend the theoretical account of these existing
features. A compiler correspondence proof would still be needed to relate
the implemented judgments to it.

DN-0032 supplies `Comp(D0,D1; A; ε)`, ordered context concatenation, exact
operation dispatch and coherent frame liftings for its bounded kernel.
DN-0055 supplies the distinction between placement, ownership, access and
completion. In particular, the same storage can support several distinct
restricted access grants. The common judgment needs to distinguish grant
identities from backing identities and allow support dependencies across
context fragments. It must also permit genuinely distinct physical resources
to occupy independent frames.

## 1. Formation of authority contexts

Let `K` be a set of exact authority identities, admitting fresh allocation
up to renaming. A context `D` is a finite ordered sequence of entries
`(k, t)` with pairwise distinct `k ∈ K`. The descriptor `t` contains the
provider's authority kind and any static or dynamic protocol indices
required by the interpretation. Examples include an owning allocation,
settlement responsibility or an authority to accept a particular consensus
ballot. Multiple entries may refer to the same backing identity. An entry
can be held by a provider or pending computation, as well as a source value.

Reusable values and code bindings live in a separate context `Γ`. They may
retain dependencies on entries and backing state. Duplicability of such a
value is a usage property. Its permitted use remains subject to those
dependencies. Linear and affine value checking places additional constraints
on source bindings. The semantic ledger `D` tracks an authority or duty
through its whole existence, including transfers when a value is consumed,
and any destruction or abandonment operation that its interpretation permits.

Define `ids(D)` as the set of its authority identities, `I` as the empty
sequence, and the partial product `D ⊗ F` as concatenation when the identity
sets are disjoint. Substitution of names in dependent descriptors is
capture-avoiding. The product keeps existing names fixed and allocation must
choose fresh names relative to the complete configuration.

The formation rule is structural. All mentioned names must be well formed
under a common ambient name context. A descriptor can refer to an identity
in another fragment, subject to the later interpretation judgment.

```sequent
Context-Product :=
  D context ok
  F context ok
  ids(D) intersect ids(F) = empty
  ===>
  D tensor F context ok
```

This rule does not check physical compatibility or authorize exchange of
entries. Those conditions need more information than identity disjointness.

### Structural laws

The following equalities include definedness. If either side is defined,
the other is defined and the results have the same entries in the same order.

```text
(D ⊗ E) ⊗ F = D ⊗ (E ⊗ F)
I ⊗ D = D = D ⊗ I
(D ⊗ F = E ⊗ F) implies D = E
(D ⊗ D is defined) iff D = I
```

For associativity, either grouping is defined exactly when the three identity
sets are pairwise disjoint. Both concatenate the same sequences. Identity
follows from the empty sequence, cancellation from cancellation of an equal
sequence suffix, and the last law from the duplicate-identity restriction.
The last law concerns exact authority entries. Reusable facts can have
idempotent composition in their own evidence theory.

For any fixed predicate `p` on entries that does not change with their
position in the context, define `count_p(D)` as the sum of its indicator
function over the entries. More generally, fold an additive weight assigned
to each entry into any additive commutative monoid. The counting case gives

```text
count_p(I) = 0
count_p(D ⊗ F) = count_p(D) + count_p(F)
```

The proof is induction on sequence concatenation. For a ledger with several
holders, the count is summed over their disjoint contexts. Changing a holder
leaves this count unchanged when the descriptor remains the same. Issuing or
settling a matching entry changes it by one. A state change modifying a
counted descriptor needs its own accounting equation. The structural laws
cannot decide which entries a provider may create, change or remove.

The order of `D` preserves the order of the DN-0032 context product. The
laws do not imply exchange or commutativity of computations. A particular
interpretation can prove invariance under authorized reordering of resource
entries, with dependency and handler ordering preserved.

## 2. Interpreted validity

Choose a semantic model `M`. It contains states, events, admitted executions
and provider operation interpretations. These include the behavior of actors
outside the verified program when relevant. Let `w` be a world in `M`,
containing the backing state, the current observation point and the history
or evidence on which the interpretation depends. For a sequential memory
model, a store and live allocation table may suffice. A weak-memory model
can use an admissible event graph and a local observation point. A distributed
model can use durable states, network events and authenticated histories.

Let `L` be the complete exact authority ledger at this world, partitioned
among holders. The holders include executing and suspended computations,
provider states, in-flight transfers and recovery authorities. Each identity
has precisely one holder in the ledger. This is a property of the candidate
model of restricted authority. It does not stipulate that all real actors
honor it. An adversarial model must represent or account for deviations in
its interpretation of that ledger.

Write `L|a` for the entries held by actor or component `a`, retaining their
order. The model supplies `Valid_M(w,L)`, which relates the complete ledger to
actual resources, phases, provider invariants, and any admitted environmental
state. A local context `D` is a declared fragment of `L|a`. Fragments preserve
the ordered context structure, with explicitly justified projections if
needed. `Γ` is a well-formed environment of usable values and reusable
facts. `Usable_M(w,L,a,Γ)` checks retained support, evidence validity at this
observation point, and permission to use those values and facts. It may
consult identities held outside `D`.

The resource judgment is written `M; w,L; a | Γ ⊢ D ok`. Its introduction
rule states the required global validity, local ownership and supported use.

```sequent
Resource-Valid :=
  Valid_M(w,L)
  D fragment-of L|a
  Usable_M(w,L,a,GAMMA)
  D context ok
  ===>
  M; w,L; a | GAMMA |- D ok
```

The judgment establishes the listed authority and usable environment at this
point. It does not make every entry of the complete ledger accessible to
`a`. Conditions depending on private entries may be exposed as abstract
predicates proved by their provider, rather than disclosing their contents.

The corresponding local composition lemma holds in a *common* valid world
and ledger. If `D` and `F` are disjoint fragments and `D ⊗ F` is their admitted
ordered embedding in `L|a`, then their composition satisfies the same
judgment under the same usable `Γ`. The proof is one application of
`Resource-Valid` using the formation rule. Selecting fragments from
separately valid worlds cannot establish a common valid world without a
separate amalgamation proof.

### Why validity depends on the complete world

Suppose a shared grant has identity `g`, and its settlement obligation
requires backing allocation `b` to remain live. A fragment containing `g`
can be valid because another holder maintains `b`. Requiring each fragment
to be a self-contained valid state rejects this useful decomposition.
Conversely, contexts containing two distinct write grants to the same address
can be individually valid in different worlds and have a defined structural
product. Their union can fail the exclusivity invariant of every common
world. Even pairwise compatible fragments may collectively exceed an
aggregate permission bound, such as three half-permissions to one cell.

For these reasons the partial product checks exact identity disjointness,
while `Valid_M` establishes semantic compatibility for the entire ledger.
An individual provider may prove a stronger partial product closed under
its local invariants. The general calculus requires neither downward closure
of full validity nor a universal pairwise compatibility test.

Opaque evidence can similarly refer to the same object without owning it.
Historical certificate facts may remain valid after the represented authority
is retired. A cached claim about present authorization can become invalid.
The interpretation must decide which assertions persist and which require
revalidation. An assertion `P` can be reused across transitions in a class
`R` if `P(w,L)` implies `P(w',L')` for every admitted `R` transition. This
stability condition is separate from the ability to copy the value carrying
`P`.

## 3. Resource transitions and computations

A model transition relates a before and after world and ledger, and includes
an event identifying its actor and operation or environmental cause. For
memory with axiomatic execution semantics, use only compatible restrictions
of an admissible complete execution, with the current observation point
recorded. The history component can carry a witness to an admissible
extension when the prefix alone cannot determine validity. Extending an
event graph must retain the facts already asserted, subject to the stability
conditions of their assertion theory. No sequentially consistent global
observation order is assumed.

Each transition must satisfy the model's admitted step relation. At a local
operation boundary, its declared footprint of authority identifies which
entries it may consume, update, issue or move. A joint transition may transfer
entries between holders. Its conservation proof covers the ledger before and
after the complete transfer, rather than pretending that two local holders
can each change the same authority independently.

Write `J(D,P; c; Q,ε | R,G)` for the semantic judgment of a computation `c`.
All its free identities, the model and its executing component are understood
from the judgment's environment. `P` is a precondition on the full world and
ledger, potentially presented through abstract provider assertions. `Q` is
an outcome-indexed postcondition. `R` is the allowed environment transition
relation (rely), `G` the allowed computation transition relation (guarantee),
and `ε` the effect row bounding its externally requested effects. An operation
can cause further interpreted events through its provider. Those events obey
the provider's contract and residual effect requirements.

The judgment holds when, for all admitted executions of `c` from worlds
satisfying `P` and the resource judgment on `D`, with environment steps in
`R`, the following conditions hold:

- Every finite execution prefix preserves `Valid_M`. Any required usable
  support and authority is established at its actual use point.
- Every verified computation step belongs to `G`, with admissible authority
  changes and behavior of requested effects. Environment steps satisfy `R`
  and the model's conditions. An environment incapable of preserving the
  invariant requires a stronger invariant incorporating its possible changes,
  or a narrower relied-on environment justified by external evidence.
- At each terminal outcome `o`, `Q(o,w',L')` holds. It describes the output
  values and their usable authority, as well as any remaining duties, with
  all such entries represented at their actual holders. An abnormal outcome
  requires its own postcondition. Suspended and nonterminating prefixes still
  have a valid ledger, including pending responsibilities.

`Q` may be a family over normal results and exceptional or abortive outcomes.
Suspension can instead be an intermediate state with a continuation recorded
as a holder. The distinction depends on the computation interface. A normal
resource-indexed computation `Comp(D0,D1; A; ε)` is the special case with
normal result of type `A`, initial fragment `D0` and output fragment `D1`,
checked under the selected execution and outcome discipline. `D1` may depend
on the value returned. This semantic judgment does not assert termination.

An operation proof must establish an admissible concrete transition or a
refinement of an abstract one. A provider can implement a transition using
many steps while preserving the prefix invariant. Intermediate states must
account for pending responsibilities and partially completed effects.

## 4. Composition laws

### Identity and sequential composition

A computation that returns its input without additional effects preserves the
resource context. Its precondition must remain true under the permitted
environment interference up to return, or the return must be an admitted
atomic observation of that precondition. This is the unit for sequencing
at the level where `return` is modeled by an empty computation segment.

For sequential composition, write `Normal(x)` for the successful outcome of
`c`. Let `Q` be its postcondition, where the normal case supplies the
intermediate value, exact resource fragment `D1(x)` and assertion `U(x)`.
The continuation `f(x)` is proved under those premises. Exceptional outcomes
of `c` propagate unchanged in the ordinary bind interpretation. In the rule,
`V` collects the continuation's outcomes and the propagated failures of `c`.
`G union H` permits the steps of either segment, and `ε union δ` is the
well-formed combination of exact effect requirements. The output assertions
of the first segment must entail the entry premises of the second, including
stability under any interference at the sequencing boundary.

```sequent
Bind :=
  J(D0,P; c; Q,epsilon | R,G)
  Q(Normal(x)) entails D1(x) at the continuation entry with U(x)
  forall x. J(D1(x),U(x); f(x); V,delta | R,H)
  V covers propagation of nonnormal outcomes of c
  ===>
  J(D0,P; c >>= f; V,epsilon union delta | R,G union H)
```

The effect bound for a family of continuations must cover every admitted
member. For dependent output contexts the premises are instantiated with the
actual result and support, without duplicating intermediate authority. The
rule uses the same environment relation throughout. A change of rely at a
boundary requires its own justification.

The proof splits an execution at the normal return of `c`, if such a return
occurs. Prefixes before that cut satisfy the first premise. A normal return
establishes the second premise and hence the proof of the subsequent segment.
An abnormal return is covered by the propagation premise. If the first
computation never returns, its prefix proof continues to apply. Each step
belongs to one of the specified relations, and the combined effect bound
covers both segments.

Associativity of abstract bind follows from cutting the same ordered execution
into consecutive segments, feeding each normal result to the next segment
and propagating its first nonnormal outcome. Equivalently, compose normal
relations by relational composition, with abnormal results propagated and
infinite prefixes retained. Empty segments give the identity laws. The
proof requires the bind interpretation to preserve that execution and
observation structure. Observable evaluation or handler boundary changes can
break the identification. The free named-operation kernel of DN-0032 proves
the corresponding equations by induction on operation trees.

### Consequence and interference

Precondition strengthening and postcondition weakening preserve the judgment
when the implications hold on the same interpreted worlds and outcomes,
including exact authority and support premises. Similarly, if `R' ⊆ R` and
`G ⊆ G'`, a judgment proved under `R,G` holds under `R',G'`. Restricting the
allowed environment steps removes executions from the quantification and
widening the guarantee permits all previously proved steps. This relies on
the ambient execution model being fixed. Widening a relied-on environment
requires a new preservation argument.

When a reusable assertion `B` is valid initially and is stable under every
admitted transition in `R union G`, it remains true along every finite
execution prefix by induction on its length. It can therefore be used in a
normal outcome or an abnormal outcome at that point. This rule transports
knowledge through computation without giving up ownership or manufacturing
new authority. An observation fact requiring actual acquisition, or a fact
about a credential whose validity expires, must supply the corresponding
stability proof or be re-established at the next use.

### Framing

To frame a computation with extra authority `F`, the implementation must
admit the same computation with those entries present. The frame must be
unchanged by the computation, its retained support must stay valid and any
assertions carried with it must survive according to the relied-on
environment and the computation's effects. In particular, changes to shared
provider state can invalidate an assertion while leaving every authority
identity unchanged. Framing also requires that the exact dispatch of the
original operations, their contract and observations are preserved. Fresh
names are chosen apart from the complete frame.

Let `B_F` describe the required frame assertions. Say `Frame_M(c,F,B_F;R,G)`
holds if, uniformly for all eligible framed worlds, there is a sound lifting
of the evaluations of `c` with that frame. Each concrete lifted execution
must project to an admitted unframed evaluation or prefix with the same
relevant results and effects. The projection preserves the support and
contract needed by that proof. The lift preserves `F` across computation
steps, respects `R` across environment steps, and establishes the frame
assertions at all points required by the client. A compatibility lemma for
the interpretation must establish full-world validity from the preserved
projected validity, frame and shared invariant at each step. Projection of
a valid state alone cannot establish that the encompassing state is valid. A simple fixed frame rule
requires environment steps to preserve its entries as well. A frame subject
to independent evolution needs a family of frame assertions and a proof of
that evolution.

Under that premise, a right frame lifts the original judgment. In the
following rule `Q ⊗ F` means strengthening each outcome with the surviving
frame entries, in the same order after the output entries, and the required
frame assertions. `P ∧ B_F` is the strengthened precondition.

```sequent
Frame-Right :=
  J(D,P; c; Q,epsilon | R,G)
  Frame_M(c,F,B_F; R,G)
  D tensor F and all required output products are defined
  ===>
  J(D tensor F,P /\ B_F; lift_F(c); Q tensor F,epsilon | R,G)
```

Here the step relations apply to the framed world with their justified
extensions. Proof follows by projecting an arbitrary lifted execution, using
the proof of `c` on the projection, and using frame preservation and the
compatibility lemma on the full execution. There is an analogous left frame
that preserves the different context order. If liftings compose coherently and preserve bind and return,
DN-0032's fragment composition law follows. Coherence is an additional
semantic law of the liftings. For example, the frame of a frame must agree
observationally with lifting once by the combined frame.

There is no unrestricted frame theorem from context formation. Disjoint
entry identities can refer to the same memory footprint, and retirement of
shared backing can invalidate another holder's retained support. The lifting
premise must be proved using the actual interpretation. For pure local
operations over independent store components, it can follow from a locality
lemma on the operational rules. For shared invariants, it can require a
specific interference or synchronization proof.

For a concrete positive case, take two independent provider state spaces
`W1` and `W2`, disjoint sets of backing identities, and predicates `V1` and
`V2` on their respective worlds and exact authority contexts. Form a joint
world `(w1,w2)` with validity defined by `V1(w1,D) ∧ V2(w2,F)` and support
restricted to each provider's own identities. If a transition of provider 1
has form `(w1,D) -> (w1',D')` preserving `V1`, define its lifted transition
as `((w1,w2),D ⊗ F) -> ((w1',w2),D' ⊗ F)`. The frame `F` and its world are
unchanged, so `V2` still holds and the joint validity follows by conjunction.
Projection onto provider 1 recovers the original transition and its
observations. The analogous lift for provider 2 establishes the left-frame
case. Repeated such lifts agree by tuple and context reassociation. This
constructs coherent frame liftings for genuinely independent providers.
If support or observation can cross between the providers, the product
validity and transition premises need to be reconsidered.

### Parallel composition and joint transfer

For independently scheduled computations, define a projection of actual
joint executions onto each actor's observations and steps. For each child,
designate the other's steps as environment interference, including changes
in shared state. If their guarantees are admitted by each other's relies,
external interference is admitted by both, and initial predicates are jointly
valid, each projected execution satisfies its local proof. The combined
proof preserves the shared invariant at every joint prefix by induction on
admitted steps.

For disjoint actor entries, a sufficient comparison is `G1 ⊆ R2` and
`G2 ⊆ R1` on the common interpretation, together with stability of their
assertions under the corresponding environment relations. These inclusions
are comparisons of transitions in the shared model. A lifting or projection
lemma is needed when the local relations use different abstractions. Joint
steps, such as a channel transfer or atomic exchange, are checked against
both component contracts as one transition. Treating them as two independent
steps would leave a gap or duplicate authority. The proof of final combined
outputs also needs a common outcome and joining contract. Nested pending
actors and cancellation must be covered by the model.

This establishes a conditional parallel safety rule. It does not equate
parallel and sequential executions, impose a scheduling policy, or prove
termination or global atomicity. A weak-memory projection must preserve the
model's actual event constraints, including cross-thread relationships.

### Handler interpretation and refinement

A provider interpretation maps exact operation trees to executions or a
model of executions. If its clauses preserve the chosen operation equations,
then interpretation preserves their derivations by induction over congruence,
substitution and the equality rules. This is DN-0032's law-respecting provider
property. A provider can have private ledger entries and use another
provider's operations. Its contract must account for residual effects,
changes of outcome and ownership, and support retained in results or
continuations. Handler nesting supplies ordered composition of those
interpretations when their interfaces agree. Moving handlers across binds,
reordering them or changing their lifetime requires additional equations.

For two models, concrete `C` and abstract `M`, choose a relation `ρ` between
their worlds, ledgers and observations. A safety refinement proof must relate
initial states, account for every admitted concrete step or segment by
abstract behavior, preserve the observations used in the contract and map
outcomes and pending duties soundly. An abstract stuttering step is allowed
when the relevant observations and authority interpretation are preserved.
For whole-execution memory constraints, the correspondence must relate
admissible executions and not only pairs of store states. Frame and
interference conditions must transfer under `ρ` if clients use them.

A concrete provider then inherits an abstract judgment if each relevant
concrete execution has such a matching abstract execution and the
preconditions, guarantees and postconditions are transported by `ρ`.
The proof is application of the abstract judgment to the matching execution
and transport of its conclusions back to the concrete one. Compose two
compatible refinement relations by existentially quantifying the intermediate
world and execution witness. The same witness must preserve the observation
and ledger correspondence on both sides. This gives transitive safety
refinement, including the preservation of pending responsibilities.

Infinite concrete stuttering can satisfy a safety refinement while violating
abstract progress. Preservation of liveness needs a stronger correspondence,
such as a well-founded bound on internal steps or evidence that fair concrete
executions project to fair abstract executions.

## 5. Test against the six foundations

The test is whether the same judgment can state the assumptions, preservation
property and conclusion of each foundation with the same structural laws.
Each example below specifies the relevant constituents of `M`. The examples
are proof sketches over the models specified in the preceding notes. They
are not derived execution semantics for current Ash.

### 5.1 Resource identity, compatibility and support

Use the grant model of [DN-0090][borrowing] and let `w` record the backing
allocation, grant ancestry, effective access modes and sealed status of each
provision. Let `L` contain one entry per outstanding settlement obligation,
held by the appropriate borrower or provider. The invariant relates the
ledger identities exactly to outstanding grants. A grant's support depends
on its live backing and any ancestor grant imposing a lifetime bound. Grant
issuance checks compatibility of the interpreted footprints and parent modes.
Settlement checks that all required dependent uses and child duties have
ended. Recovery requires the provider to be sealed and all outstanding
obligations to have settled, with the original backing still valid.

Let `b` identify a provision, `N_b(L)` count its outstanding entries, and
`O_b(w)` be the actual set of outstanding grant identities in the grant model.
Take the invariant to include the bijection

```text
ids_of_obligations_for_b(L) = O_b(w)
N_b(L) = |O_b(w)|
```

The first equality establishes the second from exact identity disjointness.
Fresh issuance extends both sets by the same fresh identity. Settlement
removes that identity from both sets. Transfers preserve the two sets.
Sealing prevents further issuance. Induction therefore proves that recovery
when sealed and `N_b(L) = 0` has no outstanding grant in `O_b(w)`. The support
and settlement invariants supply the further conclusion that no usable
borrowed access survives. This works for arbitrary finite numbers of grants
and arbitrary numbers of transfers, including reborrowing when its ancestry
conditions hold. It avoids putting a counter or a universal grant graph
into the structural judgment.

If a provider creates a reusable alias whose validity outlives settlement,
exact accounting still gives zero. Safe reclamation fails. Thus conservation
alone is strictly weaker than the interpreted support invariant. The model
needs the meaning of native allocation, footprint overlap and usable access.

### 5.2 Execution, interference and completion

Use the distributed settlement construction of [DN-0091][synchronization].
Extend the world with actor state and control points. A suspended continuation
holds its captured entries through `L`. A sent message carrying authority
moves the associated entry to an in-flight holder until receipt assigns it
to the receiver. An abort or failure transition must account for each owed
settlement, for example by discharging it under its contract or transferring
it to a recovery holder. Reusable payloads may be copied under their own
support rules. Authority transfer has an exact identity correspondence.

An atomic seal changes whether issuance is admitted. Issue and recover
compete under the same invariant. The joint transition and interference rules
then prove preservation of the borrowing count for every admitted
interleaving. The result requires a proof of the provider's atomic operation
or suitable refinement. If issuance can race with seal, a schedule in which
both test the old state can violate the recovery premise despite each local
context being well formed.

The judgment also applies to an ordinary normal-path Scope computation. Its
world includes the phase context. Acquisition changes `Unissued` to `Live`
and release changes `Live` to `Closed`. A projection of the ledger into
lexical state can express this monotone phase contract, while `Usable_M`
checks retained support at actual use. Identifying that projection with all
real Ash checker judgments and interpreting creation and release effects is
an outstanding correspondence proof. Exceptional exits, cancellation and
continuation duplication would each require admitted transitions and their
proofs. The same judgment can express the obligations without prescribing
those control semantics.

### 5.3 Memory, synchronization and observation

Use the execution graph of [DN-0092][weak] and footprint interpretation
of [DN-0093][mutation]. Let the world contain an admissible memory execution
and the observations made by each actor at the corresponding event points.
Authority entries designate ordinary read or write access, or permitted
atomic operations, to interpreted allocation footprints. `Valid_M` relates
ordinary access phases to permissions and their boundaries. `Usable_M`
checks that a required visibility fact was justified for the actual accessing
actor and event. Its result need not be stable under arbitrary changes of
location state.

For an ordinary conflicting pair of accesses `e` and `f` to the same
allocation footprint, suppose each is covered by the appropriate grant.
Assume the compatibility invariant excludes simultaneous conflicting grants.
The provider's handoff proof orders conflicting access phases and supplies
happens-before edges from the relevant completion to the next admitted
access. Transitivity then gives `e hb f` or `f hb e` for the pair. All
conflicting non-atomic pairs satisfy this condition, so the execution is
race-free under the adopted memory model. Coherence and the values observed
by reads follow only from that model's additional read and write rules.

This proof fits `Valid_M` and transition preservation. The authority context
product never creates a happens-before edge. For example, two actors can
pass exactly one authority token using an atomic flag with relaxed ordering.
The ownership ledger can be conserved while ordinary accesses preceding and
following the transfer lack happens-before. Correct weak-memory visibility
requires the appropriate release/acquire relationship or another justified
synchronization mechanism. Similarly, independent coherent atomics can
admit a weak-memory store-buffering execution that lacks a global sequential
order. The common judgment needs observation facts over the relevant history,
while the memory model determines which of those histories can occur.

The same distinction applies to [multi-resource transactions][transactions].
Entries designate participant guards or version-update authority. An invariant
relates a transaction's reads, writes, validation and decision to the joint
resource state. Correct guard retention or an atomic root update can justify
one abstract decision and its visible result under an admitted reader
protocol. Frame preservation for that proof must include the other
participant invariants. Independent local atomic transitions alone allow a
reader to observe a mixed version. They cannot establish the transaction's
joint observation property.

### 5.4 Persistence, communication and failure

Use [DN-0095][distributed]. The world contains volatile participant states,
durable records, decision history and admitted network events. The ledger
locates preparation, decision and pending completion duties, including those
held by a durable recovery provider. An invariant relates outstanding
authority to its recovery record and requires every participant decision to
agree with the unique durable transaction decision. The authorization of
commit requires preparation evidence for all exact participant identities.

A crash step can discard volatile state, and its contract must preserve the
durable interpretation. Recovery is an admitted transition that restores
usable state from durable evidence and reconstructs the obligations at their
actual holders. A retry or duplicated message cannot supply a second exact
obligation or change an irrevocable decision. Induction over these steps
establishes agreement of participant decisions. It can leave some
participants pending indefinitely. Atomic commit termination and the external
observation discipline for isolation need additional proof premises.

An implementation that acknowledges commit while the only decision record is
volatile can have the same valid pre-crash ledger and transition sequence as
an implementation with durable publication. In a model with crashes, the
volatile implementation cannot meet the durable recovery premise. Adding a
linear token alone cannot change that result. The common judgment accommodates
crash and replay semantics through its model and outcome conditions.

### 5.5 Authentication, adversaries and temporal trust

Use the models of [DN-0096][consensus], [DN-0097][byzantine],
[DN-0098][reconfiguration] and [DN-0099][mobile]. An exact entry can designate
a correct replica's signing or voting authority for a particular protocol
instance and epoch, with a persistent lock or promise in its descriptor or
provider state. Certificates are reusable evidence whose interpretation
checks authenticated statements, distinct eligible signers and relevant
protocol and trust conditions. Adversarial state and actions are part of the
world and its admitted transitions. The invariant constrains correct replicas
and the consequences of the threat bound. A duplicated or copied key in an
enemy's possession must be accounted for by the adversarial model. It cannot
be excluded merely by the uniqueness of a legitimate authority entry.

For one fixed decision identity, let `Q` and `S` be sets of authenticated
signers of two purported conflicting decision certificates of size at least
`q` in a membership of size `n`. Let `B` be the set of effectively faulty
signers for the relevant history, with `|B| ≤ f`. Counting distinct identities
proves `|(Q ∩ S) ∖ B| ≥ 2q − n − f`. If `2q > n + f`, there is a correct
common signer. A proved voting and locking invariant must exclude that signer
from supporting the two conflicting decisions, including across rounds.
This yields agreement. For crash consensus the corresponding quorum and
ballot preservation conditions use durable promises and value selection.

In reconfiguration, the relevant invariant instead spans certified predecessor
and successor histories. Transition authorization needs justified cross-epoch
intersection or certified terminal handoff, installed state and exclusion of
further decisions from the retired authority. In a mobile adversary model,
the effective set `B` is interpreted over the entire applicable signing and
renewal window, including residual and retrospective exposure when relevant.
Recovery and secure renewal must establish the next window's assumptions
before activation. A certificate can then provide stable historical evidence
under that model's historical authentication assumptions.

With weak authentication, the same count can include forged signer identities.
With an instantaneous fault bound in place of a window bound, disjoint
successive corruptions can expose enough credentials in aggregate to forge a
quorum or remove the correct-intersection guarantee. These cases distinguish
pure counting from the security interpretation. The general resource judgment
can make their assumptions explicit and constrain correct program behavior.
It cannot establish the environmental compromise bound, credential security
or truth of authenticated assertions by itself.

### 5.6 Proof and refinement across interpretations

The common judgment relates abstract provider contracts to a model of
execution. The refinement law in Section 4 then gives a method for using a
verified provider as the premise of another proof, provided that transferred
authority, observations and interference conditions agree. This can be used
at several execution boundaries and requires evidence at each one.

For example, consider a transaction provider verified assuming an abstract
atomic publication operation. Its abstract proof uses one publication event,
validated authority and a model of client observation. A candidate concrete
provider may use weak-memory atomics over an immutable root. The refinement
must show that concrete reader and writer executions correspond to the
abstract publication events and observation contract, including reclamation
of the old root and retained reader support. The abstract transaction proof
can then transfer to the implementation. A further compiler and runtime
correspondence must relate the Ash operation to the actual memory operations
and assumptions. This is the kind of chain identified in DN-0034 and the
[Rattle comparison][rattle].

Verification of one pure function on an abstract history, for example a
proof of a quorum count or a log fold law, does not prove that the argument
history corresponds to a real execution. The candidate resource judgment
allows the bridge to be stated. A proof system must support these relational,
resource-dependent and temporal premises, along with proof provenance.
Current Ash laws and contracts support a bounded pure fragment. A new
verification theory would need sound proof rules for the interpreted judgment
and checked correspondence between its source and execution models.

## 6. Progress and sufficiency limits

The safety judgment ranges over finite prefixes and described terminal
outcomes. For liveness, add a separate judgment over complete executions.
Given a model `M`, precondition `P`, environmental rely `R`, fairness and
availability assumptions `A`, and a temporal property `T`, write
`Live_M(c,P,R,A,T)` if every admitted maximal execution satisfying the premises
satisfies `T`. An example of `T` is eventual settlement of a particular
issued obligation, expressed by its exact identity. Maximal executions include
infinite executions and finite deadlocks or failures where the model admits
them. Assumptions of eventual completion require independent evidence to
avoid circularly using the desired property as a premise.

Safety can hold if a continuation containing a linear responsibility is
suspended indefinitely, or if a transaction never receives a required vote.
Those examples violate the corresponding eventual settlement or decision
property. A liveness composition theorem needs compatible progress and
fairness conditions and potentially well-founded measures. Safety framing
can hold while extra independent work changes scheduling enough to defeat
liveness. Even parallel components that terminate in isolation can deadlock
when composed under mutually dependent waits. There is therefore no generic
termination or progress law attached to authority composition.

The use of an arbitrary model parameter is deliberately constrained by the
need for concrete evidence. Defining `Valid_M` to include the desired
property is useful only when one establishes initialization and preservation
for all the admitted steps, relates those steps to actual execution, and
checks that the assumptions admit the intended runs. In particular, declaring
an effect interpretation atomic, crash-safe or Byzantine-tolerant does not
constitute such a proof. A useful provider theory gives a compositional
invariant and a proof that its operations, environment steps and
representations realize it.

The following conclusions delimit sufficiency.

| Foundation | Common machinery | Independent semantic or proof obligation |
| --- | --- | --- |
| Resource identity, compatibility and support | Exact context formation, ledger partitions, world-relative validity and support judgment | Backing identity, aliasing, lifetime, grant compatibility and reclamation semantics |
| Execution, interference and completion | Outcome-indexed prefix preservation, sequential and conditional parallel composition | Control and scheduling semantics, transfer and recovery transitions, progress |
| Memory, synchronization and observation | World-relative observation predicates, stability and refinement | Event admissibility, ordering, visibility, coherence and target correspondence |
| Persistence, communication and failure | Exact pending duties, failure outcomes and environment steps | Durability, crash behavior, delivery, replay and recovery semantics |
| Authentication, adversaries and temporal trust | Identity-indexed evidence, interference, historical assertions and invariant preservation | Authentication, effective fault sets, protocols and trust renewal mechanisms |
| Proof and refinement | Conditional frame, sequencing, parallel preservation and transitive refinement | Sound judgment and assertion logic, proof evidence, adequacy of the actual execution model and compiler chain |

There is an expressiveness distinction within these results. The exact
ordered context product is sufficient for distinct authority bookkeeping and
additive measures. It is insufficient for world-relative resource validity
and safe concurrent or effectful interpretation. The interpreted resource
and computation judgments, with model-specific assertions and admitted
execution relations, are sufficient to formulate the six foundations and
explain the existing derivations. The liveness judgment and observation-preserving
refinement are additionally necessary to state the corresponding
end-to-end guarantees. None of these formulations establishes that current
Ash syntax or proof machinery can express all their premises, or that a
particular assertion logic suffices to prove every such contract.

## Evidence and open questions

The structural equations have direct proofs over finite ordered contexts.
The computation laws are conditional metatheoretic arguments using their
stated execution, frame, interference and refinement premises. The provider
instances give first proof sketches and concrete failure cases from the
preceding notes. In particular, duplicated backing despite distinct authority
identities, an alias outliving settlement, relaxed handoff, mixed transaction
visibility, volatile decisions and cumulative credential exposure distinguish
properties that the structural algebra alone cannot establish. No mechanized
judgment or new bounded model is claimed here. The underlying evidence and
retained executable models are indexed by [DN-0100][foundations].

Open design questions concern the minimum assertion and reduction rules
needed to mechanize these arguments, how much validity can be hidden behind
provider invariants while preserving local framing, and how the normal-path
qualified judgment of current Ash projects into the common judgment. A useful
next comparison for the theory would be a concrete allocation and borrowing
provider and a synchronized handoff provider, using the same definitions of
identity, support, transfer, frame and refinement. These models exercise the
first three foundations together without requiring a distributed protocol or
adversarial cryptographic implementation.

[foundations]: DN-0100-resource-and-effect-algebra-semantic-foundations.md
[composition]: DN-0032-algebra-of-scoped-resource-composition.md
[regions]: DN-0055-algebra-of-regions-lifetimes-and-ownership.md
[verification]: DN-0034-one-shot-kernel-soundness-and-practicality.md
[rattle]: DN-0089-rattle-resource-semantics-and-verification.md
[borrowing]: DN-0090-borrowing-through-resource-algebra.md
[synchronization]: DN-0091-concurrent-borrowing-and-synchronization.md
[weak]: DN-0092-weak-memory-and-resource-composition.md
[mutation]: DN-0093-concurrent-mutation-and-memory-coherence.md
[transactions]: DN-0094-multi-resource-transactions-under-weak-memory.md
[distributed]: DN-0095-distributed-transactions-under-partial-failure.md
[consensus]: DN-0096-consensus-and-replicated-state-machines.md
[byzantine]: DN-0097-byzantine-agreement-and-replication.md
[reconfiguration]: DN-0098-byzantine-reconfiguration-and-trust.md
[mobile]: DN-0099-mobile-adversaries-and-proactive-trust-renewal.md
[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[laws]: ../../spec/static-semantics.md#propositions-and-laws
[contracts]: ../../spec/static-semantics.md#callable-contracts

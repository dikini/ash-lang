# DN-0100: Resource and effect algebra as a foundation for verification

- ID: `DN-0100`
- Status: exploring
- Related: [DN-0032][composition], [DN-0034][verification],
  [DN-0035][memory], [DN-0055][regions], [DN-0089][rattle],
  [DN-0090][borrowing] through [DN-0099][mobile]

## Question and result

What can a single theory of resource and effect composition explain about
ownership, borrowing, concurrent mutation, transactions, distributed
agreement and trust renewal? Which additional semantic foundations does Ash
need to verify programs across these domains?

The preceding derivations support a common approach. Resource composition
accounts for authority and exact obligations. Effects identify operations and
their interpretations. Provider contracts describe transitions, observations
and the conditions under which they preserve invariants. Domain execution
models determine whether those transitions and observations are valid in the
machine, storage system or distributed environment.

The structural algebra supplies a substantial part of the reasoning:
composition, conservation, framing subject to its premises, and substitution.
The domains add specific compatibility relations, state transitions and
interpretations of evidence. Many such additions can plausibly be expressed
as provider theories over the same algebra. The derivations leave open the
need for dedicated source language constructs for any of the protocols.

A general theory must account for the relationship between authority and
physical resources, retained control and completion, concurrent execution and
visibility, persistent state and failure, and authenticated evidence and
changing trust. Verification must connect these interpretations to actual
execution. These are semantic requirements even when an application can use
a high-level interface that hides their implementation.

## Authority and current Ash

The series consists of informative design notes. Its derivations are
conditional arguments using proposed interpretations. The normative baseline
is the current specification.

- [Value usage permissions and lexical authority][qual] distinguish linear,
  affine and unrestricted use, track retained lexical support, and constrain
  normal-path acquisition, use, close and escape of local `Scope` authority.
  A fresh scope is introduced before acquisition. Admitted acquisition and
  close advance its state. Dependencies in an escaping result matter even
  when the resource is concealed inside a value or closure. These rules
  have a bounded checking domain, including normal-path control.
- [Computation types and effect rows][rows] identify effects by exact
  identities and arguments. Their compatible union is unordered and
  idempotent. Membership establishes neither execution multiplicity nor
  ordering, delivery or eventual completion.
- [Propositions and laws][laws] and [callable contracts][contracts] support
  checked relationships over admitted first-order logical values, with
  bounded proof checking and tracked assumptions. Callable contracts
  presently have empty effect rows and concern normal return. The
  [dynamic semantics][erasure] erases their proof material and propositions.

[DN-0032][composition] develops a candidate algebra of scoped computations
with resource contexts and exact dispatch. Its general resource-changing
computation judgment, semantic framing for installed providers, and retained
control extensions remain design work. The memory theory in [DN-0035][memory]
and [DN-0055][regions] is similarly developing. A linear value carrying a
native address alone supplies insufficient evidence of exclusive backing
storage or successful reclamation.

The Rattle comparison in [DN-0089][rattle] gives a useful independent point of
reference. Rattle's copy classification corresponds closely to unrestricted
use and its drop classification to affine use. The analogy concerns usage
permissions. Destruction and recovery have their own semantics. Rattle's
resource logic and proof-checking path down to modeled machine execution
illustrate the need to verify representation and compilation assumptions in
addition to source-level resource use. Ash can pursue that depth with a more
general resource and effect theory spanning memory and other resources.

## Common structural derivation

### Authority contexts and computation

Use the candidate metanotation from DN-0032, `Comp(D0,D1; A; ε)`, for a
computation with incoming and outgoing resource contexts, result `A` and
effect row `ε`. A context can contain authority to access resources and
responsibilities that must be discharged. The meaning of an entry depends on
its provider and its interpreted resource identity.

Write `D ⊗ E` for the capture-avoiding concatenation of compatible resource
contexts and `I` for the empty context. The candidate product is associative
and unital. It preserves order and distinct resource slots. Shared entries
must be threaded once through the computation. Under coherent frame liftings,
typed sequencing of open fragments inherits associativity and identity from
bind and return. A resource-changing fragment must compose its outgoing
context with the next fragment's incoming context, including dependencies on
intermediate results.

A frame lifting needs to preserve dispatch, result and unchanged framed
authority. DN-0032 derives this structurally for a free named-operation
kernel. An installed provider with physical aliasing, synchronization or
observable establishment and completion needs a semantic frame proof. A
context product describes combined requirements. Concurrency and commutation
require separate arguments about their interpretations.

Effect handling interprets exact operations and delimits their dispatch.
Handlers compose by ordered nesting. Derived equations of a declared effect
theory are preserved by any interpretation that respects its laws.
Distributivity over bind, interchange of handlers, and movement of scope
boundaries depend on additional properties of the interpretation.

### Exact obligations and reusable evidence

The same distinction between owning an obligation and knowing a fact occurs
throughout the derivations.

For a particular backing resource identity `b`, let `n_b(D)` count the
outstanding settlement obligations for `b` in context `D`. When contexts
compose with disjoint obligation identities,

```text
n_b(I) = 0
n_b(D ⊗ E) = n_b(D) + n_b(E)
```

This follows from the definition of the count over distinct context slots.
The same counting argument applies to obligations partitioned among actors,
providers, pending operations and recovery authorities. Issuance and
settlement change the measure by the amount specified by their transition.
The conservation result requires that every outstanding obligation be
represented exactly once, including those outside the caller's lexical
context. A copied handle or repeated message must create no additional
settlement authority by itself.

Facts about a previously completed operation can often be reused. For
example, an authenticated certificate may carry a set of distinct votes for
one exact statement. Union of compatible evidence preserves identity and
counts duplicate statements only once. The proof of a quorum uses distinct
eligible signers, while a signing authority may be constrained by the state
and history of its provider. Two representations of the same certificate
can coexist. The authority to issue it under a particular policy has its own
conditions.

The accounting algebra and the evidence algebra therefore have different
laws. In particular, arbitrary evidence union cannot establish consistency:
conflicting statements, incompatible histories or untrusted signers need an
interpretation that recognizes their conflicts and limits what they establish.

### Order and compatibility are domain-specific

Several examples use additional algebraic structure over interpreted values.
Each structure has a restricted carrier and compatibility conditions.

| Domain | Example of composition | Required interpretation |
| --- | --- | --- |
| Settlement | Addition of exact obligations | Fresh issuance, exclusive settlement and complete accounting |
| Memory visibility | Transitive closure of the union of ordering facts from a compatible execution | Valid event identities and ordering edges, actor-specific acquisition |
| Location observation | Maximum of compatible lower bounds on a modification history | One location, one actual modification history, justified observation at the relevant point |
| Replication | Longer of two comparable certified log prefixes | Agreement by slot, valid certification and execution of the same deterministic transition function |
| Quorum evidence | Union of statements indexed by signer and exact decision identity | Authentication, distinct membership, correct intersection and protocol rules |
| Exposure history | Union of compromised identities within the relevant trust window | Threat model, credential validity and residual exposure |

None of these operations needs to serve as the universal resource product.
They describe models of particular providers and the facts that clients can
use. For example, taking a maximum of observation bounds cannot make a
reader acquire a write, and a pair of certified logs requires an agreement
argument before it can be treated as prefix-compatible.

## Unified derivation pattern

The protocols can be studied using a common conditional proof structure.
The notation below describes a semantic proof obligation, with no proposed
source syntax.

An interpreted configuration includes the distributed authority context `D`,
provider state `s` and execution history `h`. A domain model determines
admissible histories and environmental steps. An invariant `Inv(D,s,h)`
relates the resource entries to their provider state, backing resources and
justified historical evidence.

For each abstract operation, the provider supplies its precondition,
transition, result and postcondition. It may also specify intermediate or
pending states and transfer of completion responsibility. A proof establishes
initial validity and preservation across every admitted transition, including
environmental interference. In particular, context composition must respect
compatibility and the operation must preserve its frame. Induction over
finite executions then establishes the invariant for all reachable abstract
configurations. Domain-specific consequences, such as the impossibility of
two conflicting decisions, follow from that invariant and any separately
proved algebraic lemmas.

A second proof establishes that concrete executions relate to the abstract
ones with matching observations. It accounts for interference, publication,
failures, replay and other behaviors admitted by the selected execution
model. There can be several concrete steps for one abstract transition.
Linearization, durable publication and certified handoff are examples of
how an interpretation can establish such correspondence. Abstract invariant
preservation alone supplies no such correspondence.

Progress requires its own argument over executions, possibly infinite ones,
under stated scheduling, availability, recovery and adversarial assumptions.
An outstanding linear obligation identifies who owes an action. Its presence
alone supplies no termination or fairness theorem.

This pattern permits reuse at two levels. A pure proof of exact accounting or
quorum intersection can be reused across implementations with the same model
of identities and composition. A verified provider can then establish the
semantic premises of a higher-level proof, including those of another
provider. Composition across that boundary requires that both providers
agree on the meaning of the resource, event or observation being passed.

## Application across the derivations

The table summarizes what is transferred from the structural algebra and what
must additionally be established for each result. The results are conditional
on the stated interpretation and the detailed premises in the linked notes.

| Derivation | Algebraic contribution | Additional semantic premises and result |
| --- | --- | --- |
| [Exclusive borrowing][borrowing] | Transfer a restricted entry into a delimited context and compose the returning computation | Backing identity, exclusivity, retained support, authorized restoration and absence of escaping access establish safe delegation and handback. |
| [Overlapping and dynamic borrowing][borrowing] | Factor exact and independently owned settlement obligations, count their composition | Fresh grant identities, grant ancestry, sealed issuance and settlement conditions establish restoration after the last live provision and all dependent access cease. |
| [Concurrent settlement][synchronization] | Partition the contexts among actors and retained provider obligations | Synchronized abstract issue, seal, settle and recover transitions preserve accounting. The implementation must provide atomicity and publish the effects of completed use. |
| [Weak memory][weak] | Compose justified event facts and propagate evidence through resource handoff | Sequenced-before, reads-from, synchronizes-with and admissible happens-before relationships justify actual visibility. Release and acquire must correspond to the particular publication. |
| [Concurrent mutation][mutation] | Compose compatible footprints and retain exclusive write authority | Every relevant memory access must be covered, conflicting ordinary access phases ordered and atomic accesses interpreted by the selected memory model. These conditions yield race freedom and the stated coherence properties. |
| [Multi-resource transactions][transactions] | Combine participant authority and settlement into a transaction context | Joint invariants, retained guards or coherent root-version validation, one decision and a visibility discipline establish conditional atomic observation and serializability. Opacity and strict serializability need additional observation and real-time conditions. |
| [Distributed transactions][distributed] | Compose exact preparation evidence, participant responsibilities and one decision authority | Durable preparation and decision, failure and replay semantics, recovery and fencing establish consistent decisions and completion obligations. Isolation and progress have separate premises. |
| [Consensus and replication][consensus] | Count intersecting sets of distinct voters, combine certified prefixes and deterministic state transitions | Persistent promises, ballot and value selection, valid certificates, ordered application and client deduplication establish agreement and replica consistency under the selected failure model. |
| [Byzantine replication][byzantine] | Strengthen intersection to contain a correct member and compose authenticated evidence | Fault bound, authentication, durable correct-replica voting and locking rules establish agreement despite Byzantine participants. The client must validate the appropriate result evidence. |
| [Byzantine reconfiguration][reconfiguration] | Compose authority by generation and link certified histories | Continuous correct intersection across configurations, or a certified terminal handoff with installed state, successor activation and retirement, preserves history across membership changes. Historical verification requires a trust basis. |
| [Mobile adversaries][mobile] | Compose certified windows and count effective exposure within each window | Temporal compromise bounds, recovery, secure credential renewal, historical authenticity and conditional activation establish agreement over successive trust windows. |

### Borrowing and accounting

The borrowing derivations give the clearest opportunity to simplify the
language design. A temporary exclusive delegation can be interpreted as
transferring access authority into a scope and specifying its return. Shared
access can be represented by separate access grants and exact settlement
obligations. Independent completion needs a fact connecting each obligation
to the access whose lifetime it governs. With an unbounded number of finite
issuances, conservation of the count follows from additive composition and
preservation at each transition, without a new counting primitive.

Consider a provider that prevents issuance after a seal. If its accounting is
complete, the state is sealed, and the outstanding count is zero, every issued
obligation has settled. Recovery also needs the invariant that settlement
leaves no usable dependent access. For reborrowing, ancestry and restoration
of a parent's permission must constrain when a parent's settlement is valid.
Mutable loans additionally need a relation between the model before delegation
and the final model returned at handback. A count alone cannot express these
relations. The provider may represent them explicitly or establish them
through the semantics of its scopes and grants. Fractional permissions are
one possible access model among the candidates in DN-0090.

This identifies the semantic content of a loan even if the implementation
uses ordinary scoped authority and effects. A distinct loan syntax or type
constructor has yet to be justified by an expressiveness or usability result.

### From local ownership to observable memory and transactions

Concurrency changes the interpretation of delegation. A uniquely owned
settlement obligation prevents two legitimate settlements of the same grant.
A separate provider operation must atomically arbitrate seal, issuance and
recovery. A load followed by a store is generally insufficient, even when
both accesses are atomic. Furthermore, acquiring authority must establish the
required visibility of the preceding owner's writes. A relaxed-memory
handoff can leave conflicting ordinary memory accesses unordered by
happens-before despite unique abstract ownership.

At each location, a proof of ordinary race freedom can use compatible access
phases and valid happens-before edges between conflicting phases. It needs a
memory model to connect this ordering to actual observations. Atomic accesses
require their own modification-order and reads-from constraints. Coherence at
individual locations permits executions with no common global sequential
order, including weak-memory store buffering.

A transaction over two locations needs an invariant on their joint state and
a contract controlling who can observe that state and when. Two independent
linearizable updates allow a reader between them to see only one update.
Retaining all participant guards until the decision, with correctly ordered
publication, or publishing one validated immutable root can implement joint
visibility for readers using the corresponding interpretation. Validating
only written locations permits write skew when decisions depend on other
reads. Speculative observations and irreversible effects require explicit
conditions on abort and retry. A scoped computation does not by itself undo
an executed external effect.

### From failure to changing trust

Distributed transactions separate the decision from participant completion.
A commit policy may require exact preparation evidence for every participant.
One durable irrevocable decision then governs all remaining responsibilities.
Crash recovery must reconstruct those responsibilities before processing new
work. A timeout supplies evidence of an observation of delay. It provides
insufficient evidence that an earlier decision was abort, and an unavailable
participant can leave a safe protocol blocked.

Consensus supplies a way to implement a replicated decision authority. For a
fixed membership of `n` identities and quorum size `q`, quorum composition
yields the bound

```text
|Q ∩ R| ≥ 2q − n
|Q ∩ R \ B| ≥ 2q − n − f     when |B| ≤ f
```

The second line counts the intersection outside a set `B` of at most `f`
Byzantine identities. If `2q > n + f`, two quorums must share a correct
member under the fixed-fault interpretation. Agreement additionally requires
that correct members obey compatible voting and locking rules across the
relevant rounds. In crash consensus, promises and ballot value selection play
the corresponding role. Merely storing one single-use voting authority per
round allows conflicting decisions across rounds. Authentication establishes
who signed a particular statement under a valid credential. Its truth
requires further justification.

For dynamic membership, intersection of identity sets alone is insufficient
when common members can be faulty over the transition. A direct overlap proof
requires a continuously correct intersection member with the relevant state.
The alternative certified handoff can accommodate disjoint memberships by
requiring the new authority to extend a certified terminal history and
excluding further decisions by the old authority. Transfer, durable
installation and retirement are semantic obligations of that handoff.

With mobile or adaptive compromise, the fault set for the intersection
argument must cover the effective identities exposed over the entire
relevant signing and renewal window. Residual corrupted state and copied
credentials can persist after the adversary leaves a machine. An historical
signing key compromised later can undermine the verification of an older
certificate unless historical validity is protected. Recovery must establish
correct state and actual renewal of trust. Key expiry, forward security and
freshness after compromise are distinct properties. In the threshold-share
example in DN-0099, the bound must also account for retained and newly exposed
shares during refresh. Resource accounting can represent these conditions.
The cryptographic and environmental model determines whether they hold.

## Additional semantic foundations

The missing foundations can be grouped by the premises they need to
establish. They need enough generality to serve the corresponding domains.
A pure program need only depend on the parts of the theory that apply to it.

### 1. Interpreted resource identity, compatibility and support

The structural context algebra needs a semantic resource judgment connecting
an entry to its actual resource and allowed operations. This judgment must
account for identity, provenance, authority extent, aliasing and compatibility,
as well as the conditions of issuance, transfer and settlement. It needs to
relate retained support to the validity of dependent access, including access
concealed inside provider representations and closures.

The general theory needs laws for composing these judgments with frames and
for transitioning between contexts while preserving complete accounting.
Footprint disjointness, shared reads, exclusive mutation, logical ownership
of native allocations and grant ancestry are examples of interpretations.
A proof of valid reclamation additionally needs the meaning of allocation,
access and destruction in the chosen memory model. This continues the
region and provider questions in [DN-0035][memory] and [DN-0055][regions].

### 2. Execution, interference and completion

A compositional operational semantics must define how authority and effects
move through control transitions. This includes retained continuations,
normal return, suspension, abandonment, cancellation and exceptional exit
where those behaviors are admitted. It must locate outstanding obligations
in running computations, suspended work, providers or other principals and
define what happens to them during each transition.

For concurrency, the model needs actions of independently scheduled actors,
admissible interference, interactions through shared state and communication,
and the means of establishing atomic abstract operations. This is necessary
to apply the resource algebra to actual overlapping executions. Scheduler
fairness, progress of synchronization algorithms and eventual completion
require explicit liveness hypotheses. The structural equations of sequential
bind and scope nesting are usable within that larger model subject to their
semantic premises.

### 3. Memory, synchronization and observation

An execution-level memory theory must define allocation lifetime, valid access,
ordinary and atomic operations, admissible event relationships and observable
values. It must establish when synchronization orders preceding and subsequent
accesses, and support proofs relating access authority to the data represented
by memory. Happens-before, coherence and atomic read-modify-write semantics
supply different aspects of this model.

Ash can describe memory ordering in an effect interface and carry justified
visibility facts in a resource model. Establishing those facts requires the
semantics of the actual operations, including the compiler and target memory
models and their correspondence. This provides a path from low-level memory
orders and direct manipulation of storage to verified high-level cells,
containers and transaction interfaces.

### 4. Persistence, communication and failure

When programs depend on execution surviving failures, the model must specify
which state survives, what a durable write means, when recovery starts and
how communication may be delayed, lost, duplicated or reordered. A persistent
responsibility must correspond to recoverable state, and an authority transfer
must address whether the earlier holder can still act. Recovery, fencing and
logical deduplication can then be specified and verified as provider behavior.

Volatile publication, persistent ordering and delivery to a remote actor are
three distinct events. Correct distributed protocols require evidence linking
them where appropriate. Logical execution of a transaction or command exactly
once can be a verified abstraction over repeated attempts. Exactly-once
external effects require an additional correspondence with the external system.

### 5. Authentication, adversaries and temporal trust

The security interpretation must define what authenticated evidence establishes,
which principals can deviate, when their credentials and state are exposed,
and the assumptions under which recovery restores correctness. It must extend
preservation reasoning to adversarial steps. Authority held by a verified
caller cannot establish that an independently compromised participant follows
its provider protocol.

Quorum arithmetic is a pure algebraic theorem. The validity of a certificate
also depends on authentic statements with the right decision identity,
correct members following the appropriate protocol and the fault bound over
the relevant period. A chain of certificates requires historically valid
verification and a trust anchor. Cryptographic operations, state transfer,
attestation and secure recovery need semantic contracts or explicit trusted
assumptions with their own implementation and environmental justifications.

### 6. Proof and refinement across interpretations

The normative proof fragment already provides a place for checking pure
relations, exact operations and laws within its admitted sorts and proof
profile. Extending the results to effectful execution needs a means of expressing
and establishing resource-indexed invariants, temporal and relational facts,
interference conditions, effectful preconditions and postconditions, and
observational refinement. Proofs must distinguish facts available after
normal return from duties and observations at intermediate, failing and
recovering states. A verified model of one provider must be usable as evidence
when another provider depends on it.

The required theory can be organized around a small common judgment for
composition and sound interpretation, together with the domain models that
supply its premises. This leaves the choice of proof representation open.
It also leaves open how much proof automation is appropriate for each domain.
[DN-0034][verification] provides the corresponding language correctness
question. A sound source-level proof must connect through Core, compilation,
runtime and foreign providers to the semantics of execution at its chosen
observation boundary. Explicit assumptions and trusted components need to
remain visible throughout the chain. Rattle's machine-level verification
provides a concrete comparison for that part of the design.

### Where the additional semantics belong

The first two foundations and the general verification judgment govern the
meaning and composition of resource-bearing computations. Memory, persistence
and adversarial execution supply distinct domain interpretations when their
observable behavior matters. Protocol-specific invariants and transition
rules, including grant graphs, locks, transaction decisions, quorum policies
and renewal windows, can be candidates for definable provider theories.

The distinction matters when evaluating a new language feature. If an existing
context and provider interface can express a protocol's ownership obligations,
identity and observable transitions, then proving that provider's laws can
supply the needed semantic content. If the language cannot represent or
preserve retained support, transfer responsibility across a control boundary,
or express a required judgment, the gap lies in the underlying language or
verification theory. A provider with an assumed contract does not demonstrate
that the current language can verify the contract. The series establishes no
necessity result for a universal primitive loan, mutex, transaction, quorum or
trust-window construct.

## Evidence and limits

The arguments in this note synthesize the earlier informative derivations and
their counterexamples. Each conditional proof depends on the state space,
transition relation and environment defined in its underlying construction.
The state spaces in those constructions originate in the protocol models and
their explicitly selected assumptions. They are additional semantic inputs
to the resource interpretation. They have not been generated from the current
Ash specification.

DN-0090 through DN-0095 describe bounded exploratory checks whose original
validation scripts were temporary. Their reported enumeration counts cannot
be reproduced from the notes alone. DN-0096 through DN-0099 retain the
corresponding executable bounded models:

- [Crash consensus and replication](consensus-experiment/model.py)
- [Byzantine agreement](consensus-experiment/byzantine_model.py)
- [Reconfiguration](consensus-experiment/reconfiguration_model.py)
- [Proactive renewal](consensus-experiment/proactive_model.py)

These models provide checks of their specified finite transitions and
counterexamples. They supply evidence about the constructions within their
bounds. General proofs of the invariants, soundness of the candidate resource
judgment, adequacy of the selected execution models and verified concrete
implementations remain separate obligations. In particular, this synthesis
introduces no new mechanized proof or normative change.

## Open questions

[DN-0101](DN-0101-interpreted-resource-judgment-and-composition-laws.md)
explores a formal resource judgment and composition laws addressing the
common judgment and proof questions below.

- Can one formulation of resource compatibility, support and exact completion
  prove both lexical scope soundness and the accounting invariant for dynamic
  authority, including authority held in suspended or foreign computations?
- What is the smallest general proof judgment that supports frame preservation,
  transfer of evidence and interference reasoning across provider boundaries?
- Which operational semantics and refinement evidence are needed to verify a
  concrete memory provider, including allocation and reclamation, from source
  through target execution?
- Can protocol-specific histories and temporal evidence be expressed in that
  proof theory while retaining useful bounded checking for ordinary programs?
- Which provider contracts genuinely require a change to the resource, effect
  or proof language once we attempt to verify them?

A successful development would preserve the algebraic arguments as they move
from pure models to verified providers and from providers to larger programs.
That would give Ash one compositional account of low-level control and
high-level guarantees, with the semantic assumptions of each interpretation
available for inspection.

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[laws]: ../../spec/static-semantics.md#propositions-and-laws
[contracts]: ../../spec/static-semantics.md#callable-contracts
[erasure]: ../../spec/dynamic-semantics.md#contract-erasure-and-observations
[composition]: DN-0032-algebra-of-scoped-resource-composition.md
[verification]: DN-0034-one-shot-kernel-soundness-and-practicality.md
[memory]: DN-0035-region-memory-management-and-verified-providers.md
[regions]: DN-0055-algebra-of-regions-lifetimes-and-ownership.md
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

# DN-0091: Concurrent borrowing and synchronization

- ID: `DN-0091`
- Status: exploring
- Related: [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0051](DN-0051-userspace-concurrency-and-scheduling.md),
  [DN-0089](DN-0089-rattle-resource-semantics-and-verification.md)

> This note derives a candidate concurrent extension of the shared-borrow
> accounting protocol. It defines no current Ash semantics, selects no
> concurrency or memory model, and authorizes no product implementation.

## Question

Can concurrent issue, access, settlement, sealing and authority recovery
preserve the resource-context accounting of DN-0090? Can synchronization
be expressed by resource composition and provider contracts, and what
additional semantics or proofs establish atomicity and memory visibility?

## Context and comparison boundary

[DN-0090](DN-0090-borrowing-through-resource-algebra.md#derive-dynamic-accounting-from-the-resource-context)
derives a count of unsettled obligations as an additive observation of a
complete resource context. Its sequential protocol withholds exclusive
permission while read provisions are outstanding and permits recovery only
when issuance is sealed and all obligations settled.

[DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md) distinguishes
compatible ownership contexts from connected process composition, and admits
protocol-specific access compatibility and visibility constraints.
[DN-0032](DN-0032-algebra-of-scoped-resource-composition.md) establishes
conditional context liftings and sequencing for the bounded sequential
fragment. Its context product is ordered and has no general parallel
execution or interchange law. [DN-0051](DN-0051-userspace-concurrency-and-scheduling.md)
explores task ownership, control and completion, including retention of
pending-operation support across cancellation and suspension.

The existing source [qualified-value and lexical-authority rules][authority]
check normal-path usage and validity. They do not establish concurrent
replay, general cancellation or concurrent memory safety. This comparison
starts with sequentially consistent abstract interleaving of provider
commits and independent actor-local operations. It permits logical concurrency
and cross-actor settlement, assumes an already initialized scalar with fixed
placement and shared read access, and excludes concurrent payload writes,
relocation, and arbitrary weak-memory executions. Weak-memory implementation
obligations are considered separately below.

## Distribute the resource context across actors

Let `D_a` denote the resource obligations held by actor `a`, `D_p` those
held by the provider, and `D_pending` those transferred into queues, pending
operations or suspended control. A candidate concurrent configuration stores
these contexts with their holder and provenance information. Compatible
ownership composition requires each obligation to have exactly one responsible
holder, including during transfer. An actor can have many reusable access
values referring to the same obligation.

For sharing-provider installation `b`, retain DN-0090's exact set `U_b` of
outstanding provision identities and its cardinality. The count of the complete
configuration is the sum of counts in its contexts:

```text
n_b = n_b(D_p) + n_b(D_pending) + sum(n_b(D_a) for actors a)
```

This follows from disjoint ownership and the additive measure of compatible
contexts. Contexts can be enumerated in any fixed identity order for this
observation; it changes no actual execution order or dependency relation.
Transferring an outstanding obligation to a different actor or a queue changes
the distribution of contributions, and preserves their sum. Actor termination
can remove its contribution only by a justified settlement or transfer.

One provider holds the original exclusive permission `P(x)` while sharing
is established. It also holds the authority to issue further provisions.
Clients may have reusable request handles associated with this provider;
requesting issuance does not duplicate its actual issue authority. Provision
creation competes with sealing through the provider's shared protocol state.
The provider performs the existing exact issue and settlement transitions
and identifies the actor or pending operation that owns each new obligation.

The global invariant includes the following clauses:

- The original permission is withheld or held by its authenticated recovering
  actor, with exactly one such owner.
- Every outstanding provision has one authentic settlement obligation in some
  responsible context. Every admitted access is covered by a live provision
  and backing protection.
- The provider's stored outstanding measure equals the exact count of the
  complete configuration. An unpublished reservation still counts if it
  can produce a view. Pending completion counts until its obligation settles.
- Recovery requires sealed issuance and an empty outstanding context. It
  consumes the withheld authority and prevents the same installation from
  admitting a second recovery or a fresh provision.

This is the sequential invariant distributed across concurrent contexts.
The missing step is to show that actual concurrent operations preserve it.

## Synchronization as a provider contract

### An abstract synchronized transition

A synchronization provider can own an invariant over private state and grant
an exclusive temporary right to transform that state. Consider a mutual
exclusion protocol with a free guard authority `K` and an outstanding guarded
state `Guard(a, K)` for actor `a`.

```text
acquire(a) : K -> Guard(a, K)
release(a) : Guard(a, K) -> K
```

An acquire is admitted only while the resource is free. Release consumes the
matching guard and returns exclusive availability. Waiting requesters retain
their separate completion obligations without obtaining guards. A guarded
operation may transform provider state and must restore its invariant before
returning the guard. Scope composition can express the guard's use and
protected completion, while authority conservation prohibits two simultaneous
owners of a unique guard.

The resource algebra describes the acquire/release protocol and how it
composes with other resources. Establishing exclusive guard issuance itself
requires a concrete transition semantics or implementation theorem. Merely
assigning a linear type to a token produced by multiple unsynchronized
callers cannot establish mutual exclusion.

An alternative synchronized provider owns the state in a sequential actor and
mediates requests through channels. The processing actor commits one request
at a time; channel handoffs must establish visibility, ownership transport,
exact request/result identities and required completion. This uses the same
resource obligations while selecting a different synchronization policy.

### Derive atomic abstract commits

Under either provider interpretation, assume each successful issue, settle,
seal and recover takes effect as one abstract commit in the shared object's
history. All premises and state changes of that transition are evaluated on
the same current state. Its commit is within that operation's execution
interval and precedes its reply, respecting the real-time order of completed
operations. This is the contract of a linearizable provider with the earlier
sequential protocol as its abstract object specification. See
[Herlihy and Wing, Linearizability][linearizability].

Denote the abstract provider state by `(gate, U, P_state)`, where `gate`
is open or sealed, `U` is the set of exact outstanding identities inherited
from DN-0090, and `P_state` records whether exclusive permission is withheld
or transferred. The original authority is inaccessible while `P_state` is
withheld except to the trusted provider interpretation. The abstract commits
are:

| Operation | Admission at commit | State change |
| --- | --- | --- |
| Issue | Open gate, fresh identity, permission withheld | Add one reservation to `U`; make the authorized provision available through its protected publication path |
| Publish reserved provision | Matching outstanding reservation, valid backing and initialized contents | Transfer the reservation into an accessible read provision; preserve `U` |
| Settle | Matching outstanding obligation, no further admitted use or pending operation requiring it | Remove exactly that identity from `U` |
| Seal | Authorized issuance control and open gate | Seal gate; leave `U` unchanged |
| Recover | Sealed gate, empty `U`, permission withheld, authorized recipient | Consume withheld authority and transfer `P(x)` exactly once |

A successful reserve entered before sealing can publish after sealing; its
right is already accounted for. A request still waiting to reserve is denied
if sealing wins. Cancellation of an unpublished reservation instead settles
that reservation. The provider may choose a stricter publication policy if it
settles cancelled reservations under an explicit contract. Publication never
precedes accounting for the new obligation.

For finite committed histories, the sequential preservation result now
applies by induction: each next commit sees the abstract state left by its
predecessor, and local ownership transfers preserve the complete-context
measure. A successful recovery must therefore follow settlement of every
outstanding reservation and provision. No duplicate recovery is possible
because its transition consumes the unique withheld authority. This is a
conditional concurrency safety derivation, with the synchronized commit
contract as the new premise.

There is no general consequence that two commits commute. Issue and seal
produce different permitted outcomes according to which commits first. Two
settlements of distinct tickets give the same authority state in either
order when both remain admissible, but their logs, returned values or wake-up
behavior may differ. The resource-context product does not entail operational
commutation or a transaction over arbitrary effectful bodies.

### Race counterexamples

The synchronized contract is necessary for the following schedules:

| Race | Incorrect unsynchronized history | Required provider behavior |
| --- | --- | --- |
| Issue versus seal/recover | Issuer observes open; sealer observes zero and recovers; issuer increments and publishes stale borrowed access | Gate check and reservation are one abstract commit; a prior reservation blocks recovery |
| Settle versus settle | Two actors read count two, both write count one, and their last obligations disappear | Each authorized settlement contributes exactly one decrement |
| Recover versus recover | Two requesters observe sealed zero and both return exclusive authority | Unique atomic ownership claim of the withheld permission |
| Read versus provision close | Reader observes live; closer observes no activity and settles; reader begins using backing | Gate read admission with its obligation creation; drain pending accesses before settlement |

Atomic increment alone cannot fix the first race, and a count comparison
alone cannot fix the third. The conservation law constrains joint changes to
authenticated authority and provider state across each successful commit.

## Independently synchronize each provision's settlement

Consider a shared view that can be used by more than one actor. The root
obligation protects its backing, but merely observing that its original
holder is finished does not establish that all other uses have ended.

One possible static discipline transfers the complete supported access and
settlement authority into structured computations and proves that all such
uses have joined before settlement. A dynamic alternative repeats DN-0090's
accounting within each individual provision. Give provision `i` a separate
activity gate and independently held execution obligations `A(i, j)` for its
admitted operations. The quantitative observation of this subordinate context
is `m_i`, the number of admitted operations not yet completed:

```text
m_i(D tensor E) = m_i(D) + m_i(E)
```

For this profile, `begin_read` admits a fresh subordinate obligation only while
the provision's activity gate is open. An actor may hold that obligation while
its read executes or is suspended. `end_read` consumes it after the actual
access and any dependent work finish. Closing the provision seals its activity
gate. It then waits for, or accepts evidence of, an empty subordinate context.
Only then may its single upstream obligation be settled. The `m_i` accounting
is scoped to the provision; each of its outstanding reads remains represented
by the original root-level ticket until that ticket settles.

This composes two instances of the same dynamic settlement protocol. No
additional borrow-specific mechanism is required by the abstract model. The
admission and drain transitions at each level must themselves satisfy their
synchronization contracts. Could the same discipline be statically realized
by structured joins and retained support, with no per-operation counter?
That is a separate comparison about how the proof premises are established.
The dynamic form permits copies of a public handle to remain present after
sealing, as long as the provider refuses further access through them.

For N levels of such dependency, a parent settles only after its child
obligations have settled and its own admission is sealed. The same induction
extends over a finite hierarchy of owned obligations; cyclic responsibility,
independently retained children whose support is not subordinated, and
nonterminating operations require their own contracts. Local closure of an
access gate does not imply immediate or eventual drainage.

## Atomicity and memory visibility are separate proof obligations

A mutex-based implementation can realize the synchronized metadata transitions
by holding a proven exclusive guard while it checks and updates the gate,
count and recovery state. The object can be published and used outside that
critical section where an outstanding ticket preserves its backing. An
asynchronous operation can retain that ticket without retaining the metadata
lock. Completion acquires the metadata guard only after the actual access
has ceased, so the state update does not prematurely release backing.

An alternative uses a compare-and-exchange state machine (for example over
an encoding of gate, count and recovery status), with ghost accounting for
exact tickets. Successful state changes would be candidates for abstract
linearization points; failed attempts would preserve authority and retry or
return a declared failure. An issue must account for its reservation at the
successful transition even before publishing a view. A settle must relinquish
its actual access before consuming its ticket at the successful decrement.
A recovery must claim the permission exactly once. A proof must relate those
concrete phases, including operations pending across interruption or retry, to
the abstract commits. Updating a numeric counter with atomic instructions
alone does not establish this relation. Representation bounds, metadata
lifetime, ABA and stale handles must be addressed by any concrete encoding.

Under weak memory, metadata atomicity and correct ticket counting are
insufficient to establish the initialized payload's visibility and the absence
of overlapping conflicting actual accesses. The synchronization contract also
needs to establish ordering of actual events. For the unmediated read-only
comparison, require the following abstract visibility relationships for each
successful provision `i` and admitted operation `j`:

```text
initialize(x) precedes publish(i) precedes access(i, j)
end_access(i, j) precedes settle(i) precedes recover(x)
recover(x) precedes resumed_exclusive_access(x)
```

Here `precedes` must be justified by the chosen memory semantics, including
actor-local order, synchronizing publication/claim, and appropriate completion
and recovery synchronization across actors. It is an order of events, not
containment between entire actor or Scope lifetimes. In the abstract
interleaving model these relationships are given by valid operation histories.
Under a weak-memory implementation they require an actual happens-before or
other appropriate visibility proof. In particular, a successful recovery must
receive the synchronization evidence that covers all completed accesses, not
just observe a counter with the expected numerical value.

A possible implementation uses a mutex for metadata and appropriate
synchronizing handoffs for publication and completion. A lock-free alternative
might aggregate synchronization using the chosen machine's atomic memory
ordering and a proved release/acquire protocol. This note selects no memory
ordering sequence. [RustBelt Meets Relaxed Memory][rustbelt-relaxed]
demonstrates the need for such separate reasoning even in verified ownership
libraries: its relaxed-memory development exposed a data race in an existing
Rust reference-counting library. Rattle's [related work][rattle] cites that
research and models its processor separately from its ownership logic.

This is the boundary between the resource algebra and synchronization
semantics. The algebra can classify the ordering and authority facts a
provider must establish, with exact resource identities and composable
obligations. It does not derive hardware-level atomicity or visibility from
those facts alone. A language or execution model must specify the relevant
atomic or communication transitions and prove provider correspondence.

[DN-0092](DN-0092-weak-memory-and-resource-composition.md) extends this
derivation with release/acquire event relations and a reference protocol
for synchronizing publication and complete settlement.

## Evidence and experiments

The proof target is preservation of the dynamic accounting and recovery
invariants over arbitrary finite histories of admitted synchronized commits,
with separate validity, ownership transfer and ordering premises.

A temporary bounded state-space check explored all reachable abstract states
with up to three provision identities and two independently admitted read
uses per provision. It included reservation, delayed publication,
cancellation before publication, read admission and completion, local
closure and settlement, global sealing and recovery. Across 2,226 reachable
states and 13,424 transitions, the stored count equalled the number of
unsettled identities, active reads retained a live or draining provision,
and recovery occurred only after sealing and complete drainage. Recovered
states admitted no further protocol transitions. The check also reached
publication after sealing, simultaneous reads during drainage, and recovery
after all three provisions settled.

The race counterexamples above explain why the same argument fails if the
checks and updates are split without interference protection. The bounded
check assumes atomic abstract commits and does not demonstrate a lock or
atomic machine implementation, source-level typing, or any progress property.
The state-space checker was temporary.

## Open questions

- Can actor-local resource contexts and a protected provider invariant be
  represented using the same ordinary typed service composition and captured
  completion values envisioned in DN-0032 and DN-0051?
- Which synchronization contracts should be available at the source boundary,
  and which become verified provider implementations over a more primitive
  execution model?
- Which lifetime and compatibility premises can be established by static task
  joins, and which require the dynamically accounting activity protocol?
- How are pending request ownership and metadata validity tracked across
  retry, asynchronous cancellation, or partial publication?
- What operational and memory model should justify the relevant ordering
  facts, and what correspondence theorem connects its atomic primitives to
  implementations of the shared-access protocol?

[authority]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[linearizability]: https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf
[rustbelt-relaxed]: https://plv.mpi-sws.org/rustbelt/rbrlx/
[rattle]: https://github.com/anthropics/rattle

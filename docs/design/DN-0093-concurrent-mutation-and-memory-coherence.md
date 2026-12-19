# DN-0093: Concurrent mutation and memory coherence

- ID: `DN-0093`
- Status: exploring
- Related: [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md),
  [DN-0092](DN-0092-weak-memory-and-resource-composition.md)

## Question and scope

Can compatible resource composition and the event-ordering interpretation
of DN-0092 establish data-race freedom and memory coherence when different
actors mutate memory concurrently? Which guarantees must be supplied by a
memory provider and its execution model?

This note explores a C++-style release/acquire comparison fragment with
initialized ordinary scalar locations, separately designated atomic
locations, and fixed allocation placement. It admits independently mutable
disjoint footprints, synchronized mutation of overlapping footprints and
shared atomic updates. It considers reclamation as a conflicting lifetime
operation, but does not model object reconstruction, mixed-width atomics,
unsafe pointer construction, compiler lowering, or a full machine memory
model. All derivations are conditional design results.

The current [qualified-value rules][qual] track permission and retained
lexical support. The current [effect-row rules][rows] track exact operation
requirements, without recording occurrence order or physical footprints.
Neither judgment yet establishes concurrent memory safety. DN-0055 separates
storage ownership, usable access and protocol admission, including compatible
disjoint writers and mediated shared mutation. DN-0090 derives exclusive
handback and shared drainage. DN-0091 derives conservation across synchronized
commits. DN-0092 adds authenticated happens-before facts across those commits.
The following construction retains those distinctions.

## Resource compatibility at the memory footprint

Let `F` be a set of actual memory locations of a live allocation, with its
identity and storage generation retained. `P(F)` denotes exclusive ordinary
access to that footprint. `Read(F, i)` is a read provision identified by `i`.
The owner can delegate either without transferring storage ownership.

For sound ordinary-memory compatibility, a provider must establish that:

- Every actual access is covered by the appropriate live permission, backing,
  initialization and representation obligations.
- Two distinct simultaneously usable permissions overlapping a location can
  only admit ordinary reads there. An exclusive permission may admit both
  reading and writing by its one authorized actor. Delegation suspends the
  lender's incompatible use until handback.
- An atomic location admits shared atomic operations under its atomic
  protocol. Ordinary accesses to that same location require a separate
  synchronized transition out of the atomic phase, including drainage of
  atomic operations. This comparison excludes such mixed-mode transitions.

The footprint comparison is about the accesses an operation actually makes.
Two field names are insufficient evidence of independence if their writes
use the same underlying memory location, if a representation operation
reads or modifies both, or if both refer to the same storage through aliases.
Allocation generation, layout, projection and foreign-operation contracts
must justify the interpretation. A source view with a smaller logical
footprint does not authorize an implementation to touch adjacent storage.

For proven disjoint footprints `F` and `G`, a candidate split and join are:

```text
split : P(F union G) -> P(F) tensor P(G)
join  : P(F) tensor P(G) -> P(F union G)
```

The provider establishes disjointness, coverage, conservation, and that the
split permissions are independently usable. Recombination also requires
completion and visibility from both holders when they are different actors.
The context product records their independent authority. It does not derive
the projection's physical disjointness. A split can invalidate whole-object
access until completion even while the original allocation owner remains
live. Shared representation invariants involving both footprints may need a
separate operation contract, even when each individual write is race-free.

## Derive race freedom from local compatibility and handoff

Define `conflict(e,f)` for accesses to overlapping memory
when at least one modifies memory or starts or ends the relevant storage
lifetime. In the comparison fragment, the race-freedom proof target for a
conflicting pair from different actors with at least one ordinary action is:

```text
hb(e,f) or hb(f,e)
```

This follows the comparison model's [race criterion][races]. Within an actor
this fragment assumes ordinary accesses are sequenced. Two accesses
can be unordered in happens-before and still coexist when both merely read,
when their actual footprints are disjoint, or when both are governed by a
valid atomic protocol. No wall-clock arrangement of conflicting ordinary
accesses supplies the required relation by itself.

### Ordered access phases for each location

Project the overlapping access protocol onto one ordinary memory location.
Use an inductive logical history of phases, established by the resource
transition and synchronization interpretation:

- An exclusive phase admits one actor's ordinary operations, including writes.
- A shared phase admits reads by multiple actors under individually settled
  provisions. The issuer may retain compatible read access. All admitted
  reads, including retained issuer reads, must cease or be ordered before
  the next exclusive phase.
- Each transition closes inappropriate earlier admission, drains actual and
  pending incompatible uses and transfers usable authority exactly once.
  A completion boundary happens after every relevant preceding access and
  happens before every admitted access of the next phase. Publication and
  settlement supply these paths as in DN-0092. A phase with no accesses
  still transports the required ordering through its boundaries.

These phases are a sufficient per-location proof organization for ordinary
access, not a global schedule for actors or a requirement to use locks.
They may come from structured joins, borrowing, exclusive handoff or a
mutex, and their determination must follow the actual provider execution.
In particular, read scopes can overlap and close independently. Transitions
in different locations need not correspond to one common phase or commit.
Projection of a split or join must preserve this local history.

For two conflicting events at the same ordinary location, there are two
cases. If both are in the same exclusive phase, the actor's local sequence
orders them. A shared phase cannot contain a mutation. If the events occur
in different phases, the boundary condition and transitivity order the
earlier access before the later one. This follows by induction on the
number of intervening phase transitions. Disjoint footprints introduce no
additional conflicting pairs. Initialization and reclamation can be treated
as initial and final exclusive lifetime actions, with every admission and
completion ordered as specified. This derives absence of ordinary data races
for arbitrary finite histories in this fragment.

The ordering condition is essential. For example, an actor can relinquish
its exclusive ticket and another acquire that unique ticket through a
relaxed atomic flag. The resource accounting can establish unique ownership
throughout. Without a release/acquire or other synchronizing path, an ordinary
write by the first owner and an ordinary read or write by the second can
still constitute a data race. A provider must prove both permission and
ordering preservation.

### Composing mutation through a mutex

DN-0091's guard can carry the usable ordinary permission for `F` together
with a payload invariant `I`. A successful acquisition obtains the exact
guard and permission with the invariant established. The body may modify
`F`, make calls with compatible resource requirements, and establish `I`
again before release. Release returns permission to the provider. A later
successful acquisition observes the preceding release through the mutex's
synchronization contract.

For two successive critical sections with accesses `e` and `f`:

```text
e --hb--> release --sw--> acquire --hb--> f
```

Additional intervening sections extend the path transitively. The argument
requires that accesses are actually covered by the guard, including any
operations that outlive a call. A reusable handle to the mutex is compatible
with many clients because it provides an operation under that protocol. It
supplies no unrestricted raw access to the payload.

In DN-0032's resource-indexed computation notation, the body's contract
might be `Comp(D with guard and I, D with guard and I; Result; E)`.
The enclosing provider acquires and releases the guarded state, preserving
its invariant and ordering. The effect row `E` identifies requirements but
cannot establish the invariant, the coverage of concrete memory operations,
or the synchronizing edges. Multiple mutex providers can be composed when
their protected footprints and invariants are compatible. Distinct locks
protecting the same location independently are insufficient unless their
protocol establishes common exclusion and synchronization.

The ordinary data-race result composes because each conflicting pair is
covered by one sound per-location proof. If separate providers share
backing, use overlapping footprints, or access each other's state, the
composition must establish those cross-provider obligations explicitly.

## Derive ordinary-memory coherence

Assume every access to a fixed ordinary scalar is admitted by the preceding
protocol and the selected memory model validates ordinary reads from the
latest happens-before write. For a finite execution, every two writes to
that location are ordered by happens-before. Every read is also ordered
with respect to every write by the same phase argument. Initialization
precedes the read. The set of writes preceding a read therefore has a
unique latest element.

Let `W(x)` be the writes to scalar `x`. The value observed at read `r` is:

```text
last(x, r) = max_hb { w in W(x) | hb(w, r) }
value(r) = value_written(last(x, r))
```

Existence and uniqueness of `last` follow from initialization, finiteness,
and the derived ordering. The second equation uses the memory model's
read-value rule. Together they establish the ordinary scalar's sequential
local history even though other locations and actors may execute concurrently.
If the next actor reads after a synchronized handoff, the last mutation in
the relinquishing phase is visible, unless another admitted write intervenes.

For a stronger abstract object invariant one can carry a logical value or
state alongside `P(F)` and update it under the exclusive permission. A
verified primitive relates that logical update to actual writes and reads.
A provider can then establish sequential state transitions over successive
exclusive phases. Multi-location observations or transactions still need an
appropriate contract covering their joint invariant and observations.

## Shared atomic mutation

A fixed atomic location has a different protocol. Its backing and lifetime
obligations still follow the preceding resource algebra. The provider may
issue reusable atomic-operation handles to several actors. Multiple atomic
writes to the same location are admitted even when unordered by happens-before.
The primitive memory model supplies indivisibility, a per-location modification
order `mo_x`, a reads-from relation `rf`, and the coherence constraints.

For an atomic read `r`, let `src(r)` be the write identified by `rf`. Use
`<=mo` for the reflexive order on writes. The four coherence constraints can
be expressed as provider obligations for one location:

| Pair ordered by `hb` | Required relation |
| --- | --- |
| Write `w1`, write `w2` | `w1 <mo w2` |
| Write `w`, read `r` | `w <=mo src(r)` |
| Read `r`, write `w` | `src(r) <mo w` |
| Read `r1`, read `r2` | `src(r1) <=mo src(r2)` |

These constraints come from the comparison memory model, including for
relaxed atomics. [C++ race and coherence rules][races] specify them. A further
atomic-read premise rules out sourcing a write that is happens-after the
read. For an atomic read-modify-write, the read observes the immediately
preceding modification, as specified by [atomic operation rules][atomics].
These facts constrain values even when there is no cross-actor release/acquire
edge. They are distinct from the authentication and transitive join of
happens-before evidence.

### An observation of modification history

For one admissible execution, regard each atomic write as having a position
in the linear modification history of its location. Positions are proof
indices, and need not be represented by runtime counters. Consider an
authenticated actor-local lower bound `v_a(x)` on the positions that a
subsequent read may observe. The coherence clauses imply:

- An observed write raises the actor's lower bound to at least that position
  for subsequent reads. A subsequent write must be later than that observation.
- An actor's own preceding write similarly raises the bound.
- Verified synchronization transports a bound from preceding observations or
  writes on the sender to subsequent accesses on the receiver, by transitivity
  of happens-before and the coherence clauses.

If two such bounds refer to the same history and are valid at the same actor
point, their conjunction is their maximum. For multiple atomic locations,
pointwise maximum over known bounds is associative, commutative and
idempotent. An unknown bound is the identity. Combining bounds for equal
locations requires consistent modification identities and histories. This is
an algebraic observation of coherence, analogous to DN-0092's join of event
orderings and DN-0090's additive settlement measure.

It provides a way to represent and compose established coherence evidence
without changing the unordered effect-row interpretation. It cannot itself
choose a globally valid `mo` or `rf`, infer an inter-actor acquisition from
a copied bound, or ensure that every execution admitted by a provider
satisfies coherence. Those are primitive memory-model and correspondence
obligations. Lower bounds also omit information needed for full execution
admissibility, including other constraints on causality or reads-from.

### Atomic update versus read followed by write

Consider two actors incrementing one atomic scalar, initially zero, with
no overflow and no competing resets. If the provider implements each
increment as one atomic read-modify-write, then its immediately preceding
modification determines the increment's input. Induction over `mo`
establishes that after `n` such modifications the final modification stores
`n`. A read known to follow all increments in happens-before must observe
that value under the coherence clauses. Relaxed RMWs suffice for the
arithmetic argument, with appropriate separate synchronization for the
observer and for any non-atomic payload effects.

If each increment instead performs an atomic load followed by a separate
atomic store, both actors can load zero and store one. Such a history can
be race-free and coherent. It violates the increment service's abstract
transition contract. Row identity, authority to invoke an update and atomic
access to each individual operation are insufficient to establish the atomicity
of the composite update. Linearizability or a suitable alternative contract
must relate the implementation to the service's advertised behavior.

## Coherence and global consistency are different properties

Even a verified provider for each individual atomic location supplies only
the guarantees of its advertised protocol. Consider two initialized atomic
locations and relaxed operations:

```text
initially x = 0, y = 0

actor A: store(x, 1); rA = load(y)
actor B: store(y, 1); rB = load(x)
```

Both loads may observe zero in the comparison fragment. Each location's
modification order contains its initialization followed by its one store.
The two reads can source their respective initializations without violating
the four coherence constraints or introducing a data race. The combined
outcome would require a cycle in a sequentially consistent order, so no
such global order realizes it. This is the store-buffering example. The
algebra of coherent atomic locations therefore cannot entail sequential
consistency of their composition.

The same distinction applies to a provider exposing a compound invariant,
for example `x + y = k`. Per-location permissions and coherence do not ensure
cross-location atomic observation of that invariant. The provider could
establish a stronger operation contract through guard acquisition, an
atomically published immutable snapshot, or another verified protocol.
Reordering apparently independent source effects also requires a semantic
proof that the relevant observable behavior, event relations and provider
contracts are preserved.

[DN-0094](DN-0094-multi-resource-transactions-under-weak-memory.md) extends
this derivation to joint invariants and serializable multi-resource
transactions using a shared decision boundary.

## Verification boundary

| Claim | Resource and effect interpretation | Additional premise |
| --- | --- | --- |
| Disjoint mutation | Compose exclusive footprint permissions | Sound layout, provenance and access coverage |
| Ordinary race freedom | Compatible grants and ordered handoff | Sound synchronization and race criterion |
| Ordinary scalar coherence | Unique latest write from ordered phases | Memory model's ordinary read-value rule |
| Atomic race freedom | Shared atomic access protocol | Actual atomic operations and live backing |
| Atomic coherence | Compose modification-history evidence and bounds | Primitive coherence rules and authenticated `mo`/`rf` |
| Abstract update correctness | Resource-indexed operation and invariant | Atomicity or other correspondence proof for the operation |
| Cross-location consistency | Joint provider contract | Appropriate synchronization and memory-model theorem |

The main result is a conditional race-freedom theorem derived for ordinary
mutation from resource compatibility and happens-before-preserving transfers.
The ordinary latest-write result follows with the memory model's scalar read
rule. Atomic coherence is a semantic property to be represented and composed
by the algebra, with its validity supplied by the primitive memory model.

The [Relaxed Separation Logic][rsl] account of ownership transfer under
release/acquire provides precedent for the first part of the construction.
The [RustBelt relaxed-memory work][rustbelt] reinforces the importance of
proving concrete resource reclamation and synchronization together. These
results do not prove the corresponding Ash judgments. The current Ash
checker and provider laws do not discharge the concurrent memory premises.

## Evidence and open questions

A temporary bounded graph experiment enumerated 340 ordinary-access graphs
with an initializing write, one to four independently completing readers,
and a resumed write. Publication and completion edges were independently
present or absent for each reader. The four fully connected cases were
race-free and each read had the initializing write as its unique preceding
write. Every other case had at least one unordered conflicting pair.

For one atomic location, the experiment enumerated all 219 partial orders on
two writes and two reads, with initialization preceding them. Both write
orders and every assignment of reads-from identities yielded 3,942 graphs.
Of these, 810 satisfied the four coherence constraints. Every accepted graph
satisfied the derived lower-bound conditions and the pointwise maximum join
laws on its known bounds. The check also enumerated sequentially consistent
interleavings of the store-buffering and separate load/store increment
examples, confirming that the two-zero store-buffering result has no such
interleaving and that the increment can lose an update even there.

The temporary checker tested graph consequences of declared premises. It
neither validates arbitrary memory-model executions nor constitutes a
source-level or machine-level proof.

- Can footprint decomposition and preservation be represented using Ash's
  existing indexed resource contracts, including partial initialization and
  representation changes?
- Can the ordinary access-phase invariant be established for arbitrary
  control, cancellation and dynamically changing aliases?
- Which atomic primitives and read-value axioms form the sound base for
  verified providers, and how do target memory models refine them?
- Can authenticated modification-history bounds and event assertions remain
  within provider proof interpretations rather than require new source
  effect-row machinery?
- What observational equivalence justifies composition and transformation of
  independently verified mutation providers with shared backing or invariants?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[races]: https://eel.is/c++draft/intro.races
[atomics]: https://eel.is/c++draft/atomics.order
[rsl]: https://people.mpi-sws.org/~viktor/rsl/
[rustbelt]: https://plv.mpi-sws.org/rustbelt/rbrlx/

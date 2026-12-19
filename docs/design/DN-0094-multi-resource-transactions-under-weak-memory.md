# DN-0094: Multi-resource transactions under weak memory

- ID: `DN-0094`
- Status: exploring
- Related: [DN-0013](DN-0013-session-and-resource-protocol-stress-tests.md),
  [DN-0009](DN-0009-effects-handlers-and-continuations.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md),
  [DN-0092](DN-0092-weak-memory-and-resource-composition.md),
  [DN-0093](DN-0093-concurrent-mutation-and-memory-coherence.md)

## Question and scope

Can existing resource and effect composition express one transaction over
several resources, and establish transactional atomicity and cross-location
consistency under weak memory? This note examines a sufficient pessimistic
protocol and an optimistic immutable-snapshot alternative. Transactions
operate on initialized in-memory state, with fixed participant identities,
ordinary payload accesses governed by providers, and release/acquire
synchronization. Participants can be acquired dynamically within that domain.
Durability, distributed failure, arbitrary external effects and a full
concurrent memory model fall outside this derivation.

The current [qualified-value rules][qual] track permission and retained
support, and explicitly limit their guarantees to normal-path behavior.
The current [effect-row rules][rows] record unordered exact operation
requirements. DN-0013 already explores a transaction state machine as an
ordinary resource protocol. DN-0009 identifies continuation use and the
reversal of effects as separate questions. DN-0032 derives composition by
resource-context extension and sequential bind, with conditional provider
lifting. DN-0091 through DN-0093 add synchronized handoff, event ordering,
footprint compatibility and local coherence under a comparison memory model.
The following construction uses these ingredients as conditional design
results. It introduces no current Ash transaction semantics.

## A transaction as an authority-bearing scope

Let `t` identify one transaction activation. Its scope owns a unique open
transaction authority, its staged changes and any outstanding work. For a
finite acquired set `S` of participant identities, the state contains one
exact guard `G_i` for each `i` in `S`:

```text
Tx(t, S) = Open(t) tensor Staged(t) tensor (G_i for i in S)
```

This notation uses an ordered context for the resource product and a set
for the acquired identity observation. Relational or existential state can
represent a dynamically grown context. The same guard cannot be inserted
twice. Reacquiring an already held participant reuses its valid access
through the transaction. Aliased participant handles must resolve to the
same authority or be proved compatible as in DN-0093.

The abstract protocol is:

| Operation | Resource and state effect |
| --- | --- |
| Begin | Issue the unique open authority and private staging state |
| Enlist | Acquire a participant guard and retain it in the transaction context |
| Read | Observe the protected state or the transaction's own staged changes |
| Write | Modify private staging state under the appropriate acquired authority |
| Decide commit | Validate affected invariants and consume the open decision right, committing the combined change while retaining all guards |
| Decide abort | Discard private changes and consume the same decision right |
| Complete | Drain pending work, settle all guards and private obligations, return the recorded outcome |

An implementation may drain pending work before its terminal decision or
retain only work that cannot affect the decision or access shared state
inappropriately. The profile below completes all transaction accesses before
decision and retains support until their settlement. The decision right is
unique, so abort and commit cannot both win. There are distinct committed and
aborted completion states, since release and result delivery can occur after
the decision. Failure to perform required completion is not authority to
report a successful rollback or recover backing.

Scope composition explains how participants can be accumulated and kept live
through one decision. With DN-0032's resource-indexed computation notation,
a private transaction body can transform `Tx(t, S)` to `Tx(t, S')` while
returning a tentative result, and the finalizer consumes it together with
its resulting guards. The transaction's scope and its result contract must
prevent a tentative access value or private staged reference from escaping
before commitment. Independent owned results can be delivered after the
required decision and completion. Effect rows identify operations admitted
by an interface. The protocol and its provider interpretation justify their
order, authority transfer and visibility.

## The joint state invariant

Consider two accounts with protected states `a` and `b` and invariant
`a + b = k`. A transfer of `d` is an abstract transition:

```text
(a, b) -> (a - d, b + d)
```

This transition preserves the sum, assuming the arithmetic and account
preconditions. Conservation of the individual account authorities cannot
alone establish the value invariant. The transaction contract must name
or otherwise establish all the state on which its reads, decisions and
invariants depend. For example, an update of only `a` which relies on the
value of `b` must include `b` in its protected read set. Predicate queries
would also require protection against changes to the predicate's domain.
The simple fixed-participant comparison has no such dynamic membership.

While private staging is being computed, intermediate states need not satisfy
the public invariant. Every commit must establish it in the combined state
before making that state available. The frame property requires that the
remaining protected state is preserved and any joint invariant's other
premises are accounted for. Transactions on disjoint participants can run
concurrently if their effects and invariant dependencies are compatible.
Disjoint written cells alone do not prove this independence.

## Derive atomic visibility from retained guards

Use one sound exclusive guard per participant, for both reads and writes.
This deliberately simple protocol is a conservative variant of rigorous
two-phase locking. Each transaction acquires guards before access and retains
every acquired guard until its terminal decision and installation of all
committed writes. It acquires no guard after decision. Aborting transactions
leave the original payload unchanged by discarding their staging state.
All access to the participant payload follows this protocol, including
observation by a read-only transaction. See [two-phase locking and
serializability][locking] for the comparison.

Physical writes can occur sequentially inside a successful finalization.
Once the provider makes commit irrevocable, it must complete the entire
installation before releasing any guard. It may release guards independently
after installation. During installation no competing transaction can observe
any of the affected changed locations. This establishes observational
atomicity for admitted transactions without requiring a multi-location
hardware instruction. A failed operation after the irrevocable decision
must complete or report an outcome that reflects this commitment under its
own failure model. The reference profile assumes failure-free installation
of already validated ordinary writes and settlement of the guards.

An observer performing two separate one-location transactions can read one
value before a transfer and the other afterward. A consistent multi-location
observation requires one combined transaction holding the relevant guards.
The consistency guarantee is over the declared observation boundary.

### Derive serializability from the order of decisions

For each participant `i`, the guard provider supplies an exclusive acquisition
history. If transactions `T` and `U` use overlapping conflicting state and
`T`'s guard interval precedes `U`'s on that participant, then:

```text
decide(T) --hb--> release(T, i) --sw--> acquire(U, i)
          --hb--> decide(U)
```

The displayed path assumes completed transactions and includes transitive
connections through intervening guards when necessary. Decision precedes
release and acquisition precedes the later transaction's decision. The
mutex synchronization contract establishes the middle edge. Consequently,
every conflicting dependency between completed transactions follows their
happens-before decision relation. A transaction cycle would imply a cycle
in happens-before, which the comparison memory interpretation excludes.

Therefore a topological order of decisions extends every conflict order.
Since reads are protected until decision, no conflicting writer can change
a previously read value before that decision. Each transaction reads the
most recent applicable committed state, using DN-0093's ordinary-memory
coherence result, and its own staged changes. Aborted transactions expose
no staged writes. Independent operations can be exchanged in this abstract
state argument because the declared footprints cover all shared read/write
and invariant dependencies. Their source effects need not otherwise commute.
Induction in the topological order establishes equivalence to a serial
history of the committed transactions on the protected state. If each
abstract transition preserves the joint invariant, the committed history
preserves it as well.

The proof uses the order of guard and decision events. These need not form
one global physical execution order. Local coherence and synchronization
suffice to establish the required conflict dependencies. Strict serializability
additionally respects the real-time order of non-overlapping transaction
invocations and responses. A linearizable guard interpretation that respects
that real-time order, successful finalization before response and a compatible
ordering of non-conflicting decisions suffice for this reference profile.
The graph argument based on happens-before alone does not establish that
extra real-time premise for arbitrary weak-memory providers.

### Speculation and aborted observations

Committed serializability alone would allow an aborted transaction to have
read an inconsistent combination of values before aborting. That may be
unsafe when a speculative read determines an address or representation use.
[Opacity][opacity] strengthens the transaction correctness target by
constraining observations of aborted and incomplete transactions as well.

In the reference guard profile, consider any admitted finite prefix. An
undecided transaction holds all participants it has accessed, performs no
public writes, and excludes another undecided transaction from concurrently
holding any of those guards. Any completed transaction conflicting with
those accesses acquired its conflicting guards before the undecided one.
Thus the undecided transactions' already returned reads and staged updates
can be placed after their completed conflicting predecessors. Pending
transactions which have decided but not released every guard expose only
their completed installation when those guards are eventually released.
At a prefix containing a partial irrevocable installation no competing
transaction can read that partial state. The abstract completion can account
for the recorded successful decision. This gives the same consistent-read
argument for incomplete and aborting transactions in this restricted
fully mediated profile. A full opacity theorem would formalize these
prefix completions and real-time ordering along with the provider's memory
and failure semantics.

## Weak-memory obligations of the guard interpretation

For each ordinary write `w(T,i)` and subsequent conflicting access `r(U,i)`
ordered through the ownership protocol, the provider must establish:

```text
w(T,i) --hb--> release(T,i) --sw--> acquire(U,i) --hb--> r(U,i)
```

This is the DN-0093 phase argument applied to each participant. All installed
writes also precede each release by the transaction's local sequence, or
by a verified completion barrier if installation happens across actors.
The observer's later operations can use the acquired visibility through
local sequencing. The acquire/release evidence must cover the actual guard
handoffs. Relaxed atomic manipulation of guard metadata alone is insufficient.

Per-location modification order of atomic guard fields does not provide a
single global snapshot. It supplies authentic local order only within the
specified synchronization rules. The retained-guard protocol derives a joint
serialization graph from those local orders and the shared decision boundary.
If different participants use incompatible protocols, or an access bypasses
a guard, the proof loses the required dependency or exclusion premise.

Acquiring guards in inconsistent orders can deadlock. A shared acquisition
order, or a separately proved deadlock detection and abort protocol, can
address progress. The safety result conditions on admitted histories and
does not establish termination, fairness or freedom from starvation.

## Optimistic alternative through a published resource version

Suppose a provider owns a set of logical participants represented by one
immutable aggregate version and an atomic root identifying the current
version. Each transaction acquires a protected root version and stages
updates in private storage. A read-only transaction observes its one
immutable version and its result can be linearized at a verified root
observation. A mutating transaction performs a conditional publication of
a new version based on its exact observed root identity:

```text
begin    -> acquire snapshot version v
prepare  -> construct candidate version v' preserving invariant I
commit   -> compare_and_exchange(root, v, v')
```

The root provider must implement indivisible validation and publication of
the complete candidate. The check covers all read and written participants
because all of them belong to that one version. A failed comparison leaves
shared state unchanged and requires settlement of the failed attempt's
private work. If the operation retries, each attempt has a fresh decision
right and acquires its new snapshot before exposing reads or constructing
another candidate. Exact non-reused identities, or an equivalent ABA proof,
are required. The conditional publication must be linearizable for the
claimed real-time contract, and the root observation must have the needed
read linearization and acquire semantics. The successful publication releases
initialization of the entire immutable version to readers who acquire it.
A provider can use acquire-release success and an appropriate load or failure
ordering, with the exact implementation proved against the selected model.

Successful changes form one version history. The conditional update's
validation guarantees that its predecessor is the same version on which
all its reads and staged changes were based. Induction over the root history
therefore establishes a serial order and preservation of `I`. Intermediate
private changes are inaccessible to other transactions. Acquiring one
immutable snapshot establishes consistent observations even when an attempt
later aborts. This differs from independently loading versions of multiple
roots, which requires an additional consistent-snapshot proof.

The earlier dynamic borrowing derivations address retained backing. A
snapshot must be acquired together with live-use protection verified against
concurrent retirement. Loading a root address and only then incrementing a
reference count can race with reclamation. A provider can establish safe
acquisition with a guarded root or another proved protection protocol. All
transitively reachable backing used by the snapshot is protected. Retirement
seals new claims, waits for existing obligations and derives happens-before
from their completion to reclamation as in DN-0090 through DN-0092. A new
version can share immutable backing with earlier versions, subject to the
same ownership and protection obligations.

### Why validating only written resources is insufficient

Even if each transaction observes a consistent initial snapshot, different
transactions may read overlapping data and update different participants.
For example, let `x = y = 1`, with invariant `x + y >= 1`. Transaction A
reads `y = 1` and stages `x = 0`. Transaction B reads `x = 1` and stages
`y = 0`. If conflict validation checks only the written fields, both can
commit and violate the invariant. This is write skew under snapshot isolation,
described in [A Critique of ANSI SQL Isolation Levels][si].

The single-root protocol rejects one concurrent publication because both
expect the same predecessor identity. A more granular optimistic protocol
must validate all relevant dependencies, including read/write interactions,
and make validation and installation atomic with respect to competing
commits. A sequence of independent validations followed by publication
leaves a race in which the validated state can change. If it performs
speculative physical reads, it must also establish race freedom and valid
observations throughout the attempt, even before a commit validation can
reject it. A final version check cannot retroactively make an unsafe
ordinary memory access valid.

## Composition of transaction providers and effects

An ordinary composition of independently atomic operations on resources A
and B has two independent decision points. Their combined effect row can
be identical to that of a joint transaction. A context product can hold both
resources, and bind can sequence their operations, but neither identifies
those decision points as one. A joint interpretation needs a shared decision
protocol, compatible participation and controlled observation until that
decision has been installed. If either provider irrevocably commits while
the other can still abort, the combined operation lacks all-or-none behavior.

One possible interpretation lets inner transaction scopes accumulate private
work and hand it back to the parent rather than publish independently. This
is analogous to delegation and settlement, with completion of the outer
scope retaining the actual decision obligation. Any rollback of the inner
scope discards only its admitted private changes and settles its resources.
Independent nested providers that commit immediately have different
semantics and cannot acquire outer rollback merely by handler nesting.

Transaction-private operations and pure computations can be staged or
abandoned under a suitable contract. Acquisition and release of temporary
resources still require actual settlement. A foreign call, emitted message,
external write, or arbitrary continuation replay may have visible effects
that cannot be reversed. DN-0009 and DN-0051 already identify this boundary.
A provider may admit transactional participants, defer a message until a
successful decision, or expose an explicit compensation protocol. Deferred
emission can still fail after memory commit, and compensation has its own
visible behavior. Neither follows from row membership or general handling.
Automatic optimistic retry requires a proved replay contract for the body,
including its captured authority and effect interpretations. A fresh attempt
cannot duplicate the first attempt's restricted resources or externally
repeat an effect by default.

Transitioning a participant into unmediated ordinary access is also a joint
protocol obligation. Seal and settle transactional uses of its backing,
acquire the required completion visibility, then transfer ordinary authority.
Live transactions whose observations depend on that participant must be
covered by this transition. This extends DN-0092's recovery argument and
relates to [privatization-safe transactional memory][privatization]. It avoids
assuming that transactions automatically isolate arbitrary foreign or raw
memory accesses.

[DN-0095](DN-0095-distributed-transactions-under-partial-failure.md) extends
this construction across independent process failures and distributed commit,
including durable responsibility and recovery.

## Verification boundary

| Property | Basis of the conditional derivation | Further obligation |
| --- | --- | --- |
| Single commit or abort | Unique scoped decision authority | Synchronized terminal transition |
| All-or-none state visibility | Retained guard context or private aggregate version | Protected complete installation or atomic publication |
| Ordinary data-race freedom | Compatible footprints and handoff | Sound synchronization and access coverage |
| Joint invariant preservation | Resource-indexed transition and serial order | All relevant invariant dependencies and valid read observations |
| Serializability | Acyclic conflict order or validated root history | Correct guard or root implementation |
| Consistent failed attempts | Guarded or immutable snapshot observations | Prefix validity and complete opacity theorem for wider profiles |
| Strict serializability | Serial explanation of observations | Real-time ordering correspondence |
| Abort, cancellation, retry | Scoped obligations and private-state disposal | Effect-specific settlement and replay contracts |

The resource algebra can therefore describe and compose transactions as
scoped authority protocols. It provides the structural basis of a sufficient
serialization derivation when the provider's synchronization and isolation
premises hold. The effect algebra can name transactional operations and
interpret them through handlers. Arbitrary composition of effectful
computations does not establish joint isolation. Atomicity, synchronization,
visibility and correctness of a provider's conflict or validation mechanism
must be supplied by the execution semantics and correspondence proofs.

## Evidence and open questions

A temporary bounded state-space experiment explored two transfers and one
joint observer, starting with accounts `(5, 5)`. Each acquired and read two
participants, decided, installed each field separately, and released each
guard separately. Across 32 combinations of abort choices and acquisition
orders, it explored 5,120 reachable states and 5,856 transitions. All 192
completed states had the serial explanation given by their decision order
and preserved the sum of ten. Returned reads of undecided transactions
agreed with the current committed abstract state on the participants already
held. The experiment also reached 96 deadlock states under conflicting
acquisition orders, illustrating the separate progress obligation.

Six interleavings of two optimistic attempts with snapshot acquisition and
conditional root publication were checked for the write-skew example. Four
conditional publications failed due to a changed root, and no schedule
committed both conflicting updates. Independent write-only validation
admits the two-zero outcome, and independently releasing the first account
of a partially installed transfer exposes a state whose sum differs from
ten.

The temporary experiments check consequences of the abstract protocol given
synchronized guard and root operations. They neither enumerate concrete
weak-memory executions nor establish a source-level or machine-level theorem.

- Can existing Scope-indexed authority and retained-support machinery express
  dynamically acquired participant contexts and safe transaction results?
- What assertion model can relate shared invariants to all their participant
  dependencies and establish valid framing?
- How can a provider declare its participation, isolation and replay contracts
  in ordinary Ash interfaces and evidence, including dependencies on handlers?
- Which operational semantics and verification framework establish the
  required opacity, real-time ordering and memory-model correspondence for
  concurrent provider implementations?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[locking]: https://dsg.csail.mit.edu/6.5830/2022/lectures/lec12-notes.pdf
[opacity]: https://kapalka.eu/files/opacity-ppopp08.pdf
[si]: https://arxiv.org/abs/cs/0701157
[privatization]: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.DISC.2019.24

# DN-0096: Consensus and replicated state machines

- ID: `DN-0096`
- Status: exploring
- Related: [DN-0095](DN-0095-distributed-transactions-under-partial-failure.md),
  [DN-0094](DN-0094-multi-resource-transactions-under-weak-memory.md),
  [DN-0092](DN-0092-weak-memory-and-resource-composition.md),
  [DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0013](DN-0013-session-and-resource-protocol-stress-tests.md)

## Question and scope

Can the resource and effect algebra used for distributed transaction commit
in DN-0095 express quorum-based consensus and fault-tolerant replication?
Which agreement and replication properties follow from compatible resource
composition and which require new semantic premises?

This note uses single-decree Paxos over a fixed set of non-Byzantine
acceptors, crash/recovery with abstract stable storage and asynchronous
communication. It then composes independent consensus instances into an
ordered command log and deterministic replicated state machine. Dynamic
membership, Byzantine faults, actual disk and network implementations, and
consensus termination under arbitrary scheduling are outside the derivation.

The current [qualified-value rules][qual] track permission and retained
support on normal paths. The current [effect-row rules][rows] track exact
operation requirements, without establishing ordering, remote authority or
crash recovery. DN-0055 distinguishes resource composition from communication
between processes. DN-0092 composes established event relationships.
DN-0095 identifies stable responsibility, idempotent evidence and unique
terminal decisions as semantic obligations of distributed providers. The
following is an informative conditional interpretation of those structures.

## Quorum evidence from resource composition

Let `M` be a fixed set of `n` distinct acceptor identities. Each acceptor has
its own authenticated authority to make protocol transitions and its durable
record. These authorities belong to separate process or recovery contexts.
Their ownership composition is disjoint. A replica's record refers to one
logical consensus instance, without authorizing the replica to decide it
independently.

For instance `s`, ballot `b`, proposal value `v`, let
`Accepted(i,s,b,v)` be evidence of an actual durable acceptance by `i`. The
provider can transmit this historical evidence repeatedly. Authenticity
means that each record has a transition origin and exact instance, ballot,
value and acceptor identity. A receipt can be duplicated as evidence of the
same acceptance, while the responsibility for the acceptor record remains
unique. Subsequent ballots may update the current record without falsifying
its earlier acceptance history.

For evidence of the same instance, ballot and value, define the certified
acceptor set `E(s,b,v)` and its measure `|E(s,b,v)|`. Distinct owners can
contribute additively under compatible resource composition. Any received
evidence merges by idempotent set union, so a replay cannot inflate this
measure. Evidence belonging to different ballots or values cannot be added
as votes for one proposal. A valid decision certificate contains a quorum
of distinct authenticated receipts for the same proposal.

For quorums `Q,R` inside `M`, finite set cardinalities give:

```text
|Q intersect R| = |Q| + |R| - |Q union R|
                >= |Q| + |R| - n
```

Thus any two majorities intersect. For `n = 2f + 1`, a majority has at least
`f + 1` members, and after losing at most `f` acceptors a majority still
exists among the remaining identities. This derives the quorum geometry
from exact identity and compatible set accounting. It establishes neither
the validity of their responses nor that a quorum will answer.

More generally, Paxos needs an appropriate intersection between the
preparation quorums of a later ballot and the acceptance quorums of earlier
ballots. It need not use the same size or intersect all quorums within each
phase when other protocol premises hold. See [Flexible Paxos][flexible].
This observation is important for Ash because the quorum family can be a
provider-specific policy with a proved intersection law, rather than a
privileged majority primitive.

## Preserve a decision through ballot changes

A majority certificate in one ballot is insufficient if an overlapping
acceptor can subsequently authorize another value freely. For example,
`{A,B}` can accept `x` and `{B,C}` can later accept `y`. The intersection
contains `B` but its two different actions are both locally well-formed
unless the protocol constrains the later proposal.

Use the following Paxos interpretation, following [Paxos Made Simple][paxos].
For each instance `s`, acceptor `i` durably records its highest promise and
its last accepted ballot and value, if any. Ballots are globally ordered and
uniquely allocated to proposers, with one immutable proposed value per
ballot. These are identity and transition obligations of the proposer and
acceptor providers, including across restart. A phase-one response is
an authenticated snapshot of the acceptor's acceptance record when its
promise was established. It is not a request to read its current record at
some later time.

| Operation | Admitted transition |
| --- | --- |
| Prepare at `b` | Persist a promise refusing future acceptance below `b`, then report the highest previously accepted proposal, if any |
| Issue proposal at `b` | Gather a preparation quorum for `b`. Adopt the value of the highest accepted ballot reported, or choose an admissible input if every report is empty |
| Accept `(b,v)` | Check the proposal is valid and `b` is at least the local promise. Persist acceptance and advance the promise before acknowledging |
| Learn `(b,v)` | Obtain evidence of an acceptance quorum for the same proposal and derive that `v` was chosen for this instance |
| Recover | Reconstruct durable promises, ballot allocation and accepted state or reacquire responsibility under an equivalent fencing discipline |

A promise constrains future local transitions and only becomes effective
when its durable update succeeds. Issuing a later ballot does not globally
invalidate every earlier proposer. Earlier requests can still arrive at
acceptors which have not promised a higher ballot. Safety follows from the
quorum and promise discipline rather than from assuming a unique live leader.
A proposer that stops after preparation does not consume all acceptor
responsibilities. A new ballot can obtain further promises and recover the
necessary value under the same protocol.

### Agreement proof

Suppose a value `v` is chosen at ballot `b` by acceptance quorum `Q`.
Assume for contradiction that there is a least later ballot `c` whose
issued proposal has a different value. Let `R` be its preparation quorum.
By the cross-phase intersection condition, there is some `i` in `Q intersect R`.

Since `i` promised ballot `c`, it cannot accept an earlier ballot after
that promise. Its acceptance at `b` must therefore have preceded its
promise for `c`. Its phase-one response for `c` records acceptance at `b`
or some intermediate ballot `d` satisfying `b <= d < c`. All issued
proposals in this interval carry `v` by minimality of `c`. At least one
response therefore reports such an acceptance. The highest accepted ballot
reported by the whole quorum is at least `b` and below `c`, so it carries
`v` too. The proposal issuance rule requires `c` to adopt `v`, a
contradiction.

Two proposals within a single ballot cannot disagree because the ballot
issue authority has one immutable value. Thus every chosen value for the
instance is equal, even if its certificate is learned at different times
or after a process recovers. The proof is over finite histories, or each
finite prefix of a longer execution. Validity additionally requires that a
fresh proposed value originates from an admitted input. Stable storage and
exclusive recovery of acceptor transition authority preserve the premises
across crashes. They do not follow from the set law itself.

This is the conditional agreement derivation. The resource algebra supplies
exact acceptor identities, conservation of transition authority, compatible
proof aggregation and a monotone interpretation of promises. The specific
promise, acceptance and value-selection rules are essential new protocol
contracts. Giving a function a linear result called `Decision` would not
establish these rules or guarantee that separately operating providers
produce compatible decisions.

### Decision authority and failover

DN-0095's single durable decision authority can now be interpreted as a
logical write-once decision for `s`, backed by acceptance evidence. The
empty decision can become a chosen value. A later certificate can establish
the same value without performing a second logical decision transition.
This supports a monotone evidence interpretation of the decision, rather
than an exclusive move of its certificate between learners. The providers
still retain distinct local durable state and recovery duties. Neither
learning nor copying a certificate transfers a resource whose disposition
is governed by that decision. An application of the decision consumes or
settles its own unique obligation.

A ballot acts as an ordering or fencing index inside those acceptors that
enforce its promise rules. If a separate resource service admits operations
from leaders, that service must also enforce a suitable fencing or
coordination contract. Winning a quorum does not retroactively revoke a
stale leader's ordinary memory or external I/O authorities. A failure-safe
leader transfer must cover those participants explicitly.

## Compose consensus instances into one command history

For a fixed replicated service, allocate a distinct consensus instance for
each log index. For positions `1` through `k` with chosen values, define the
chosen contiguous prefix:

```text
L_k = [cmd_1, cmd_2, ..., cmd_k]
```

Agreement per instance supplies a unique value at each chosen index. A
learner may discover commands out of order or be missing an earlier slot.
It can apply only the contiguous justified prefix in order. A value chosen
at position `k+1` is evidence for that position and gives no authorization
to skip `k`. Any two justified contiguous prefixes of the same log therefore
agree on their common indices. They are ordered by prefix inclusion.
Valid prefix evidence has a join given by the longer prefix, with the empty
prefix as identity. This is associative, commutative and idempotent for
compatible histories. Sparse slot evidence can instead merge by exact slot
identity, rejecting disagreement, and derive its current contiguous prefix.
Neither observation establishes which commands must be chosen or when choices
will occur.

The ordered list of commands is a sequential composition of logical state
transitions, as in DN-0032. The composition of physical replica contexts
remains a product of distinct owners; it is not concatenation of the
replica logs and implies no ordering between their local apply events.

## Derive replica consistency

Let `S_0` be one agreed initial logical state and `step` the same deterministic
total transition on admitted state/command pairs at every replica, including
the command's logical result. Choose the state projection of `step` in:

```text
S_(k+1) = step(S_k, cmd_(k+1)).state
```

Replica `i` maintains an applied index `a_i` and its own durable local
materialization of state, with invariant:

```text
state_i = fold(step.state, S_0, L_(a_i))
```

The replica must establish each application through a local authority-bearing
transition that consumes the next unapplied command obligation and advances
its applied index. It records the new state and index consistently with
failure recovery, either through atomic durable application or an equivalent
write-ahead replay proof. Restoring a checkpoint requires an authenticated
prefix identity, state corresponding to that prefix, and continuation of
application at the next index. It cannot discard obligations at later
positions or make a different value chosen at an earlier slot.

The invariant holds initially and is preserved by each next-slot application
by the transition equation. Crashes preserve it under the durable-state
premise. Consequently, any two replicas at the same applied index have equal
logical state and results, even though their local schedules differ. For
replicas at different indices, the later state extends the earlier one by
the same ordered transition sequence. If `step` preserves a logical
invariant `I` for every admitted command, induction gives preservation of
`I` at every replica prefix. This is the deterministic state-machine
replication result, as in [Schneider's state machine approach][smr].

The physical resources backing each replica remain independent. They
represent copies of the logical state rather than movable aliases of the
original resource. A logical balance, capability or grant can exist once
in the replicated service's state while replicated records represent it
many times. Its consumption is one chosen command and transition of the
logical state. The replica-local apply obligations are distinct, and can
be settled at different times without multiplying the logical balance or
capacity. A command that triggers an external observable action needs an
additional coordination or idempotency contract, as discussed below.

For a command with chosen index `k`, one can derive an outstanding replica
application measure from the exact set with authenticated application through
`k`. It is additive over distinct replica identities. A service may acknowledge
chosen commands before every replica catches up if its public contract
and result construction justify that decision. Three notions are distinct:

- Receipt by a replica does not imply quorum choice.
- Quorum choice does not imply every replica has applied the command.
- An applied local prefix does not on its own establish a fresh client read.

## Effect interpretation and replicated results

A service operation can submit commands, obtain chosen evidence, apply an
ordered prefix, or query a result. Its effect interpretation may use storage,
transport, timeouts and consensus services. The row lists requirements. The
provider contract must ensure that these operations refer to the correct
instance, log position, prefix and client intent. Handler nesting or
sequencing alone does not coordinate replicas.

Deterministic `step` can be a pure state transformation with resource-indexed
pre/postconditions on its logical state. It may also produce declarations
of intended external operations within a verified pure interpretation.
Nondeterministic inputs such as a timestamp or a generated identifier must
be part of the agreed command or otherwise agreed evidence before they affect
logical state. Calling independently interpreted clocks or external services
at each replica can make equal command prefixes produce different results.
Capturing a process-local address, handle or linear continuation in a command
also does not transport its authority to other replicas. A command should
carry data or explicit transferable service references with recovery contracts.

Retries of a client intent need an exact client/request identity, distinct
from consensus ballot and log position. A client can resubmit the same
request and cause it to be chosen in multiple slots. The deterministic
transition must record the first logical result and make later occurrences
return that result without repeating its state change. This record and its
result retention or safe forgetting protocol must survive recovery. Binding
the record to the full request or rejecting conflicting reuse prevents the
same identity from authorizing different actions. Applying a particular log
slot exactly once therefore does not alone give request-level at-most-once
behavior.

Repeated local execution of pure logical state changes does not authorize
independent execution of a physical external effect at every replica. A
replicated durable intent, designated executor, fencing and a receiver's
idempotency or transactional participation can establish a stronger external
contract. If a sender crashes between performing an irreversible operation
and recording its completion, replay can otherwise repeat it. DN-0095's
persistent settlement and ambiguous-outcome reasoning applies directly.
Exactly-once logical state transition should not be equated with exactly-once
arbitrary communication or external I/O.

## Client consistency and fault tolerance

The agreed prefix and deterministic application establish replica agreement
at equal indices. They also establish a serial logical state history.
Linearizability additionally requires a correspondence between that history
and the invocation and response intervals of client operations, in particular
that a read after a completed write observes its effect or a later state.
A disconnected replica can hold a valid earlier prefix and still return a
stale value.

One sufficient reference discipline submits every read and write as a command
through a verified log service which places operations at appropriate fresh
positions, respects completed-before-invoked real-time order, and returns a
result only after the operation is chosen and applied at its serving replica.
The per-slot consensus proof alone does not establish this log discipline.
Optimizations for reads, such as a confirmed leader ordering barrier, need
additional freshness and applied-prefix contracts. A certificate that a value
was chosen in an old ballot does not establish present leadership or that
there are no later commands. [Raft][raft] discusses these client and read
requirements for another consensus implementation.

With `2f + 1` acceptors and durable majority quorums, at most `f` failed
acceptors leave enough identities for an intersecting quorum. The agreement
proof applies to any admitted finite history even when no quorum is
available. Progress requires a sufficient communicating group, access to
its durable records, and a proposer that can finish its round without
unbounded preemption. Under the assumed storage model, completed choices
can be recovered using later preparation quorums. Reconstruction of all
replica state also requires retained chosen commands or a verified checkpoint
and suffix. A permanently disconnected minority cannot independently decide
a conflicting value. Neither fault tolerance nor availability follows from
replica count alone. As in DN-0095, [FLP][flp] limits deterministic termination
in an asynchronous crash-failure model. This derivation makes no unconditional
liveness or availability claim.

## Composition with distributed transactions

Paxos can implement DN-0095's logical durable decision record, with its
allowed proposed values constrained by the exact transaction preparation
proof. Agreement on an arbitrary value does not establish validity of a
transaction commit. A higher ballot must preserve any previously chosen
decision and the provider must retain enough evidence for the preparation
conditions and participant recovery. In [Paxos Commit][commit], agreement
instances resolve individual participants' preparation outcomes, whose
conjunction determines commit. This adds a distinct logical composition of
consensus results over the sealed participant set. It still requires local
application and isolation as derived in DN-0095.

A replicated state machine can execute a transaction over its own logical
state as a single agreed command. Its invariant proof then reduces to the
command transition. A transaction across independent replicated services
still needs a coordinated atomic commit and isolation contract. The logs'
individual agreement proofs cannot establish a shared decision or global
transaction order on their own.

[DN-0097](DN-0097-byzantine-agreement-and-replication.md) extends the
agreement and replication derivations to Byzantine faults, with stronger
quorum intersection and trust-aware evidence contracts.

## Verification boundary

| Property | Algebraic basis | Semantic premise |
| --- | --- | --- |
| Quorum intersection | Exact membership and set cardinality | Authenticated identities and valid quorum policy |
| Quorum certificates | Additive distinct contributions, idempotent receipt union | Durable acceptance and sound evidence introduction |
| Ballot agreement | Monotone promises and preservation proof using intersection | Unique ballot values, correct proposal selection and crash-safe records |
| Chosen log consistency | Per-index decisions and compatible prefix composition | Stable instance identities and agreed slot values |
| Replica state equality | Ordered deterministic transition fold | Same initial state and recovery-safe ordered application |
| At-most-once logical intent | Exact request identity and recorded result | Deduplication and durable retention protocol |
| Linearizable service | Serial logical command history | Real-time ordering, freshness and response correspondence |
| Fault-tolerant progress | Available intersecting quorum under fault bound | Communication, proposer progress and recoverable storage assumptions |

The existing resource and effect algebra gives structural support for
expressing quorum evidence, consensus transitions and the composition of
replicated state. Agreement is a conditional protocol theorem derived from
quorum intersection and durable promise/acceptance interpretation. Deterministic
replication then gives a state agreement theorem by composition. The current
Ash judgments do not establish the durable transition, agreement algorithm,
network, or real-time execution premises of these theorems.

## Reproducible bounded evidence

The bounded experiment for this note is retained in
[consensus-experiment/model.py](consensus-experiment/model.py). It models
three acceptors, two ballots and two candidate values. The state-space
exploration tests the conditional agreement derivation against an unsafe
proposal rule, with abstract durable transitions, arbitrary interleaving and
unavailable/recovering acceptors. It also explores deterministic prefix
application and request deduplication at three replicas. The comparison
criteria are absence of conflicting chosen values in the reference protocol,
a reachable split in the weakened protocol, and replica state agreement at
equal indices with no repeated state change for one request identity.

Run from the repository root with:

```text
python3 docs/design/consensus-experiment/model.py
```

The recorded experiment checked majority intersection and quorum existence
under configurations with one, three and five acceptors (with the corresponding
zero, one and two failure bounds). The agreement model explored 30,208
reachable states and 134,304 labeled transitions. Every state satisfied
agreement, including 18,944 states with a chosen value and 15,104 states
without an online majority. Transition counts include distinct actions
leading to the same successor. Retaining historical acceptance masks makes
it possible to check decisions that were chosen before acceptor records
advanced. Availability changes retain abstract durable state. The model
schedules protocol steps directly and retains prior responses, rather than
modeling an explicit message queue, proposer crashes, or stable-storage
implementation steps.

The negative control permits a later proposer to ignore its highest accepted
response, with quorum sizes and local promises unchanged. The search found
a split after ballot one chose value one on acceptors one and two, and
ballot two chose value two on acceptors zero and one. The second ballot's
preparation quorum contained evidence of the first ballot's acceptance.
This isolates the necessity of the value-selection rule even though the
quorums intersect and the acceptor promise guards remain enforced.

The separate replication model explored 1,000 states and 4,232 transitions
for three replicas and up to two already-agreed log slots. It reached 32
states in which all replicas applied both commands and 304 states where
at least one replica applied a repeated request. Each replica's state and
cached results matched an independent reference based on unique request
identities. Replicas at equal indices always agreed. Removing deduplication
would apply the command sequence `[1, 1]` as two increments instead of one.
This model assumes prefix choice rather than modeling multi-instance
consensus, and uses atomic durable application of state, result and index.

The model is retained as a design artifact so its measured results and
assumptions can be reproduced and challenged. It is independent of the Ash
compiler, deliberately bounded, and intended to remain non-product evidence.
The model does not simulate actual transport or storage code, prove general
Paxos, check linearizability of a complete log service, or establish Ash
language soundness.

## Open questions

- Can actor-local durable authority and authentically reusable historical
  evidence be expressed with ordinary scope-indexed resource contracts?
- What assertion model can express promises and monotone evidence while
  preserving exact identity across process recovery?
- Can a consensus interface expose logical decision authority independently
  of its quorum, storage and transport implementations, with a precise
  fault and progress contract?
- What proof system connects a deterministic command transition and its
  external effect interpretation to the replicated service's advertised
  consistency properties?
- How would changes in membership, checkpoint deletion and stale evidence
  alter the authority and intersection premises of the derivation?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[paxos]: https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15712-s12/www/papers/lamport01.pdf
[flexible]: https://arxiv.org/abs/1608.06696
[smr]: https://www.cs.cornell.edu/fbs/publications/ibmFault.sm.pdf
[raft]: https://raft.github.io/raft.pdf
[flp]: https://www.cs.princeton.edu/courses/archive/spr22/cos418/papers/flp.pdf
[commit]: https://arxiv.org/abs/cs/0408036

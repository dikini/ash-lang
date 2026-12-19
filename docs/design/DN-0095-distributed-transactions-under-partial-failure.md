# DN-0095: Distributed transactions under partial failure

- ID: `DN-0095`
- Status: exploring
- Related: [DN-0094](DN-0094-multi-resource-transactions-under-weak-memory.md),
  [DN-0092](DN-0092-weak-memory-and-resource-composition.md),
  [DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md),
  [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0051](DN-0051-userspace-concurrency-and-scheduling.md),
  [DN-0013](DN-0013-session-and-resource-protocol-stress-tests.md)

## Question and scope

Can the transaction protocol of DN-0094 extend across independently failing
processes? Can exact resource accounting and effect composition derive atomic
commit and distributed consistency, and which failure semantics and provider
contracts remain necessary?

This note considers a fixed or durably sealed finite participant set, reliable
stable storage as an abstract primitive, non-Byzantine crash/recovery,
partitions and asynchronous communication with possible duplication,
reordering and loss. A recovered process can reconstruct its durable state
and resume an obligation. Permanent loss of the assumed stable storage,
malicious participants, membership reconfiguration during commit and
arbitrary external side effects require other models. No concrete storage,
transport or consensus implementation is selected.

The current [qualified-value rules][qual] establish normal-path use and
validity. Scope exit requires local authority disposition, but the rules
provide neither process-crash recovery nor rollback. The current [effect-row
rules][rows] use unordered exact operation requirements. DN-0055 distinguishes
network connections from ordered resource contexts and distinguishes data
copying from resource transfer. DN-0051 retains pending-operation obligations
across cancellation. DN-0090 and DN-0091 derive the additive count and sealed
emptiness conditions for settlement. DN-0092 derives event ordering through
synchronized handoffs. DN-0094 establishes conditional multi-resource
serializability and assumes failure-free installation of validated state.
The following construction removes that final assumption by adding durable
responsibility, while retaining the other proofs where their premises hold.

## Durable responsibility and communication

Let `t` name a transaction, `M_t` its exact participant set, and `D_t` its
logical decision authority. Participant `i` retains its local protected state
and a unique obligation `P(t,i)` to finalize its part of the transaction.
The transaction's context can be viewed as the coordinator context composed
with the participant, recovery and pending-operation contexts. A wire message
can carry an exact name and a proof or request for a transition. It can be
retransmitted without duplication of the underlying authority.

A process-local `linear` value cannot survive destruction of the entire
runtime state by itself. A durable obligation must have a recoverable
interpretation independent of that activation. For this comparison, require
the providers to establish:

- A durable record identifies the transaction, participant, protocol phase,
  prepared work, and responsible recovery service. Publication of a durable
  transition is justified by the storage model, including its crash ordering.
- At most one effective transition authority can act for a given record.
  Recovery reconstructs or reacquires that authority under exclusive service
  ownership or fencing. A replacement coordinator cannot issue a competing
  decision using an old record or epoch.
- Each acknowledged transition records its outcome durably or has an
  equivalent recovery proof. Replaying a request with the same exact
  transaction and operation identities returns or re-establishes the same
  outcome without repeating its logical state change.
- Prepared storage and protection obligations survive the disappearance of
  their creating process. Recovery restores protections before exposing
  affected resources to new operations.

Consequently a crash leaves persistent responsibility in a recovery domain.
An in-memory guard, continuation or queued message may disappear, while the
same logical obligation remains unsettled. A normal scope may hand off the
obligation explicitly to a longer-lived recovery provider, returning a
transaction-status receipt. The receipt may be reusable for querying a
result. It cannot itself issue a second decision or duplicate a participant's
prepared work. A crash inside the scope uses the durable recovery protocol
instead of relying on source-level exit code.

These are candidate provider semantics. They extend the earlier conservation
interpretation across an execution failure boundary. A state label, an
serialized linear handle, or a call to a persistence effect alone cannot
establish crash-safe authority. The implementation and storage contract must
justify the durable record and its recovery transition.

## Derive atomic commit from exact preparation and one decision

For a durably sealed participant set `M_t`, use each durable participant's
stable vote `v_i` with possible values `Pending`, `Yes`, and `No`. `Yes`
records a promise that the participant can commit when instructed and will
retain the necessary prepared state and protection until a valid decision.
`No` prevents subsequent preparation for this transaction. Votes are terminal
once issued. A participant which has not voted yes can reject and abort its
local work, subject to recording the no-vote or receiving an authoritative
abort. A yes-voter cannot abandon the promise on its own.

The comparison protocol has one durable decision record:

```text
d(t) in {Undecided, Commit, Abort}

commit(t) requires d(t) = Undecided
               and sealed(M_t)
               and for every i in M_t, v_i = Yes

abort(t) requires d(t) = Undecided
              and a permitted abort reason
```

A decision consumes the unique undecided authority. The terminal record is
immutable and can be queried or published as often as needed. For liveness
in a healthy run, the selected vote/decision policy chooses commit when all
participants prepare and no permitted abort reason occurs. An abort reason
can include a negative vote, cancellation chosen before decision, or a
coordinator timeout while no commit has been made, under the declared policy.
A timeout is evidence of missing communication, never evidence of another
process's durable outcome.

The following interpretation is a form of [two-phase commit][commit].

| Transition | Persistent authority or evidence |
| --- | --- |
| Enlist and seal | Record exact participant identities and close enlistment |
| Prepare | Validate/stage local work, persist enough state and reservation to finish either outcome, then issue the yes-vote |
| Reject | Persist no-vote and settle unprepared local work, preventing later yes-vote |
| Decide commit | Atomically record commit only with a complete authenticated yes-vote set |
| Decide abort | Atomically record abort under the policy while undecided |
| Apply | A participant obtains the same authoritative terminal decision, durably installs or discards its local work exactly once logically, records outcome and settles its guard |
| Acknowledge | Transmit evidence that local application and required settlement are durable |
| Retire | Release coordination obligations only when all required settlement is evidenced and replay/outcome retention obligations are covered |

A yes-voting participant holds its promise until authorized local application.
The coordinator may receive votes after deciding abort, but it cannot change
that decision. A prepare arriving late after a participant has learned abort
is rejected. If a participant has not learned abort yet, it may prepare and
then apply abort upon receipt of the recorded decision. No race between
these operations can create a yes-vote for an already locally terminal no or
aborted state. Stable state transitions and identity checks must be atomic
under the storage-and-recovery interpretation.

### Safety invariant

For each finite prefix of admitted transitions:

- The decision is unique and never changes after terminal publication.
- A commit decision entails a sealed exact membership and durable yes-votes
  from all participants. A yes-vote entails either retained prepared work or
  a compatible terminal application.
- A participant's terminal committed outcome implies `d(t) = Commit`.
  A local negative vote may entail local abort before the coordinator record
  exists, and then `d(t) = Commit` is impossible. All other terminal aborts
  require `d(t) = Abort`.
- A promised participant retains enough backing and responsibility for
  every required local operation until durable settlement.

Initial state satisfies these clauses. Preparation creates the promise
before publishing its vote. Decision transitions preserve uniqueness and
commit validity by their guards. Application follows a durable terminal
record and consumes the corresponding obligation once. Crash/recovery,
repeated messages and rediscovery preserve these facts by the provider
premises. Therefore induction over a finite admitted history establishes
agreement of terminal outcomes and commit validity. A committed transaction
cannot later abort and an abort cannot later acquire a complete commit proof.
This is the atomic-commit safety derivation, conditional on the durable
transition semantics. It permits participants to remain undecided or
unapplied. It does not claim simultaneous physical installation.

## Two separate exact accounting measures

The issue, seal and settlement ideas of DN-0090 extend here in two forms.
Let `Y_t` be the set of authenticated durable yes-vote identities collected
for the sealed membership, and `A_t` the set with authenticated durable local
application and settlement acknowledgements for the recorded decision.

```text
missing_prepare(t) = |M_t \ Y_t|
missing_apply(t)   = |M_t \ A_t|
```

The first can reach zero only when every required promise is known. A commit
needs that zero and an undecided authority. An abort does not need every yes.
The second accounts for the completion of every participant, including
no-voters or participants which must record an abort despite never preparing.
The comparison requires their durable settlement acknowledgement once the
global decision exists. Both measures can be distributed additively over
compatible disjoint ownership contexts. At the coordinator, duplicate
receipts merge by set union and preserve cardinality. A repeated yes-vote
or acknowledgement cannot count as a second participant. An absent receipt
may correspond to lost communication rather than missing actual work, so
these are measures of certified knowledge, not omniscient remote state.

Decision and completion are distinct. A decided transaction can be committed
while `missing_apply > 0`. Its recorded decision already determines every
participant's obligation. A caller may receive a durable decision receipt
or wait for full completion according to the provider contract. A caller
which loses contact before learning the outcome receives an unknown or
pending status and retains an appropriate recovery/query responsibility. It
cannot conclude abort merely because a response was lost.

When `missing_apply = 0`, the active settlement obligations can be
recovered or retired as specified. Retaining enough terminal information or
proving a safe forgetting condition remains necessary for delayed duplicates,
queries and retries. The algebra of outstanding work alone supplies no
bound on the arrival of stale messages. Unique identities, explicit retention
or a proved safe forgetting protocol must provide that condition.

## Causality, weak memory and durability

DN-0092's event observation extends to a distributed causal relation made
from process-local sequencing and matched message send/receive events, with
transitive closure. Local concurrent processing must still satisfy its
memory-ordering contracts. Durable transition order is another requirement,
constrained by the chosen storage semantics. Consider the required chain
for successful preparation and application:

```text
persist(prepared_i) -> send(yes_i) -> receive(yes_i)
  -> persist(global_commit) -> send(commit_i) -> receive(commit_i)
  -> durable_apply_i -> send(ack_i) -> receive(ack_i)
```

The local transitions include correct synchronization, stable storage and
application ordering. The transport establishes the relevant send/receive
connections for the actual messages. The decision record precedes publication
of commit, and local application and settlement precede acknowledgement.
If the coordinator learns a vote before the participant makes its promise
stable, a crash can erase work after commit was authorized. If an outcome
is published before its decision survives a crash, recovery can choose a
contradictory result. If application is acknowledged without a durable
completion proof, subsequent reclamation can erase unfinished work.

Transitive composition of authenticated causal facts is useful here, but a
message edge is not a hardware memory fence or a persistence barrier.
A memory acquire can expose preceding writes in volatile memory without
establishing survival of a power loss. Conversely a durable log record does
not itself synchronize arbitrary concurrent accesses to a local buffer.
The relevant provider contracts must justify all three relationships:
local visibility, durable order and remote observation. No global memory
modification order across independent hosts follows from these relations.

## Distributed isolation and consistency

Atomic commit establishes agreement about whether participants must install
their changes. It does not by itself serialize transactions or guarantee
consistent multi-participant reads. Extend DN-0094's sufficient isolation
protocol as follows:

- Each transaction, including a combined read, obtains and retains all
  relevant read and write protections until its unique durable decision.
  Use exclusive guards for all accesses in the reference profile.
- Preparation validates its local part of the transition. The transaction
  as a whole establishes every joint invariant from the protected reads
  and staged changes before authorizing commit. Write-only validation
  remains insufficient for invariants with other dependencies.
- Each participant releases its protection only after learning the global
  decision and durably installing the corresponding local outcome. On crash,
  prepared reservations continue to exclude conflicting transactions until
  recovered and applied. Any bypass access through another service must
  share this protection or establish an equivalent isolation protocol.

This differs from DN-0094's one-process implementation, which installs all
writes before releasing any guard. Here individual participants may install
and release at different times after the same durable decision. Other
participants still protecting unapplied work block conflicting accesses.
An observation made through one transaction across all affected participants
must either wait for those handoffs or follow an equivalent verified version
or read protocol. Independently issued requests to unrelated local views can
otherwise report a partially applied physical state.

For conflicting transactions `T` and `U`, the following ordering holds when
`T`'s guard interval precedes `U`'s on participant `i`:

```text
decide(T) -> receive_decision(T,i) -> apply(T,i) -> release(T,i)
          -> acquire(U,i) -> prepare(U,i) -> decide(U)
```

The last step includes transport and durable vote reception. Local guard
and memory semantics establish the intervening handoff. Aborting transactions
follow the corresponding abort path. These chains are causal or abstract
provider ordering, including physical local visibility where needed. Thus
every conflict edge between terminal transactions follows the durable
decision relation. A cycle of conflicting transactions would imply a causal
cycle. A topological order supplies the same protected-state serialization
argument as DN-0094. Aborted staged writes are discarded. Complete joint
invariants are preserved by induction over the committed serial history.
The proof assumes authentic acyclic cross-recovery ordering and covers
all accesses relevant to the advertised isolation contract.

For example, transfer `d` from account A on one node to account B on another.
After commit, A may already have applied `-d` while B is down and still holds
its prepared `+d`. The sum over physically installed values can temporarily
be too low. The abstract committed state includes both updates, while any
transaction reading both must acquire compatible protections and wait for B's
installation if necessary. This establishes consistent transactional
observation, under the stated protocol, without requiring simultaneous writes
or a globally synchronized clock. Independent local reads, stale replicas
or administrative inspection of raw state need their own declared contracts.
Strict serializability additionally requires a proof of real-time ordering
of non-overlapping client transactions and the relevant service observations.

## Partial failure and the limit of progress

A participant that voted yes and has no terminal decision faces two
indistinguishable executions during disconnection:

- The coordinator recorded commit, but the decision message was lost.
- Another participant rejected, the coordinator recorded abort, or the
  coordinator failed before making a decision.

From the waiting participant's local state, both executions can have the
same durable promise and timeout. Unilateral abort would violate the first
execution. Unilateral commit would violate the second if another participant
has rejected or abort has been selected. The safe retained-promise protocol
therefore waits or resolves the authoritative decision through recovery. Its
responsibility cannot be erased by cancellation, timeout, scope exit or a
local change of mind. This is the blocking behavior of classic two-phase
commit after a participant has prepared and lost access to the decision.

A coordinator can have an abort policy before making any commit decision,
provided its exclusive decision transition is recoverably authoritative.
That policy is not available to a prepared participant in isolation. For a
client, retrying an ambiguous request needs a stable attempt identity and a
query/deduplication contract. A new transaction identity represents a new
operation unless the application links it to the original intent through
another durable idempotency contract.

### Replicate the decision authority

The single durable decision record can be implemented by a replicated
agreement service. Conceptually, the resource algebra models one logical
authority and its terminal evidence, while replicas hold protocol-specific
voting, acceptance and recovery obligations. Replica copies do not constitute
independent decision authorities. With majority quorums among `2f + 1`
replicas, any two quorums intersect. This set law helps explain how a decision
can survive loss of some replicas, but intersection alone does not prevent
an acceptor from supporting contradictory decisions in different terms.
The agreement protocol must establish that voting and leader replacement
preserve the chosen value, together with the required durability and fencing.

[Gray and Lamport's Paxos Commit][commit] provides a stronger comparison.
It reaches a consensus outcome for each participant's preparation rather
than simply running one consensus instance on the final coordinator decision.
When any participant's preparation is resolved as abort, the transaction
aborts. When every one is resolved as prepared, it commits. The outcomes
compose by conjunction of prepared decisions over the exact participant
set. Under its fault and progress assumptions, a working majority of
coordinators can continue resolving outcomes despite some coordinator
failures. A generic replicated final-decision log can recover an existing
unique decision, but it cannot invent a missing participant promise or
alone guarantee successful application by an unavailable participant.

The resource interpretation can encode decision evidence and the exact
commit predicate. It cannot establish an agreement algorithm's liveness
by type or effect composition. [FLP][flp] shows that a deterministic
consensus protocol in its asynchronous crash-failure model has executions
where termination is not guaranteed. A progress theorem needs explicit
assumptions such as eventual communication and an adequate surviving quorum,
and may depend on further timing or leader-selection assumptions. Even
when the commit decision is available, all participant completions still
require their own recovery assumptions. Classic two-phase commit can remain
blocked if the sole decision authority is unavailable. These safety and
progress contracts are different provider properties.

[DN-0096](DN-0096-consensus-and-replicated-state-machines.md) develops this
replicated decision authority through quorum evidence and durable ballot
promises, then derives a deterministic replicated-state interpretation.

## Composition of distributed effects

An effect interface can expose operations such as `prepare`, `decide`,
`apply`, `query` and `settle`, with exact transaction and participant
identities and resource-indexed pre/postconditions. A handler can translate
these to transport, storage and coordination effects. The interpretation
must preserve the durable transition and failure contracts. Handling a lost
RPC as an ordinary retry is sound only when the corresponding operation has
an exact replay contract and survives process restart. A local effect row
cannot expose whether the remote outcome was recorded before the reply was
lost, nor whether a competing authority has been fenced.

Independent distributed services can compose under a joint atomic commit
contract if they can durably prepare, preserve the promise and accept the
same decision. Services supporting only irrevocable independent requests may
instead admit a separate compensation or deferred-emission workflow. A
compensating action has its own effects and failure cases, and can leave an
observable intermediate state. The earlier settlement algebra still applies
to the responsibilities of such workflows, while their consistency contracts
are different from atomic commit.

## Verification boundary

| Property | Algebraic derivation | Further semantic premise |
| --- | --- | --- |
| Exact participation and completion | Compatible ownership, sealed membership, idempotent evidence and additive measures | Durable identities and authenticated receipt transitions |
| Unique terminal decision | One logical authority and monotone terminal state | Crash-safe atomic record or verified replicated agreement |
| Atomic commit safety | Conjunction of all prepared evidence and one decision | Stable participant promises and correct recoverable application |
| Recovery across crash | Preserve unresolved obligation in recovery context | Stable storage, reconstruction, ownership and fencing |
| Distributed isolation | Retained protections and acyclic conflict order | Durable exclusion, local coherence, valid global decision and mediated observation |
| Joint invariant preservation | Serial composition of valid transitions | Complete dependencies and correct participant effects |
| Strict serializability | Serialized protected-state history | Real-time observation and response contract |
| Progress and availability | Track unresolved obligations | Explicit fault, recovery, communication and agreement progress assumptions |

Atomic commit can be expressed as a composed resource protocol, and its
safety follows from the invariant over admitted persistent transitions.
The distributed consistency derivation reuses the synchronized handoff and
serializability argument once the protections survive failures. The new
semantic dimension is durable logical responsibility and distributed
agreement. Ash's current resource/effect judgments do not provide their
concrete interpretations or proofs.

## Evidence and open questions

A temporary bounded state-space experiment modeled two participants and one
coordinator, with fixed membership, durable votes, decisions, applied
outcomes and received vote/acknowledgement sets. Nodes could crash or recover,
and pending messages could be lost, redelivered or retransmitted. It treated
persistent operations as atomic, let the coordinator select abort while
undecided, and modeled application and required settlement as one durable
transition. It did not enumerate internal storage or application steps.

Across 57,640 reachable states and 522,236 state-changing transitions, every
commit had both durable yes-votes and both exact received vote identities,
all terminal participant outcomes agreed with the durable decision, and all
received application acknowledgements identified correctly settled participants.
There were 8,704 fully acknowledged states and 48,288 decided states with
outstanding acknowledgement obligations. The exploration reached 1,580
states with an online prepared participant lacking its decision message while
the coordinator was down. These are blocked observations of a prefix, which
may resolve on recovery.

Admitting an unsafe timeout transition allowed a prepared participant to
abort locally after sending its yes-vote. The checker reached a split outcome:
its delayed yes-vote was collected, the other participant prepared, the
coordinator decided commit, and the other participant installed commit.
This violates atomic commit even though each participant's local action
could be recorded only once.

The temporary experiments check consequences of abstract stable storage and
serialized protocol transitions. They do not model replicated consensus,
prove concrete recovery or transport correctness, or establish a language
soundness theorem.

- Can durable responsibility and recovery be expressed with ordinary
  Scope-indexed resource contracts while preserving the distinction between
  process-local support and external service ownership?
- What operation contracts establish replay-safe progress and outcome
  discovery across ambiguous failures, and how can continuation and
  cancellation semantics retain those responsibilities?
- What persistent execution model justifies durability, recovery, fencing
  and authenticated communication? How does it compose with a local weak
  memory model?
- Can independently verified isolation and decision providers compose with
  an explicit participant contract, including all read observations?
- Which fault and progress assumptions should providers expose and how can
  Ash check that they remain valid under composition?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[commit]: https://arxiv.org/abs/cs/0408036
[flp]: https://www.cs.princeton.edu/courses/archive/spr22/cos418/papers/flp.pdf

# DN-0097: Byzantine agreement and replication

- ID: `DN-0097`
- Status: exploring
- Related: [DN-0096](DN-0096-consensus-and-replicated-state-machines.md),
  [DN-0095](DN-0095-distributed-transactions-under-partial-failure.md),
  [DN-0094](DN-0094-multi-resource-transactions-under-weak-memory.md),
  [DN-0092](DN-0092-weak-memory-and-resource-composition.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md)

## Question and scope

Can the agreement and replicated-state interpretation of DN-0096 tolerate
participants that deliberately violate their resource or effect protocols?
Which Byzantine agreement and replication properties follow from quorum
composition, and which depend on authentication, trust and adversarial
execution semantics?

This note considers a fixed, authenticated set `M` of `n` equally weighted
replica identities. At most `f` identities are Byzantine for the whole
execution under consideration. Faulty participants may equivocate, withhold
messages, fabricate claims, change local state or coordinate their actions.
They cannot authenticate messages in the name of a correct replica under
the comparison's cryptographic or authenticated-channel assumption. The
adversary controls delivery and scheduling subject to the explicitly stated
progress assumptions, if any. Correct replicas preserve protocol state and
signing obligations across recovery. The safety derivation allows arbitrary
delay and does not select a pacemaker, leader-election policy, cryptographic
implementation, reconfiguration or adaptive key-compromise model.

The current [qualified-value rules][qual] establish normal-path use and
retained support, while [effect rows][rows] name unordered exact operation
requirements. Those properties apply to admitted Ash computations. They
do not constrain arbitrary remote programs. DN-0055 distinguishes resource
contexts from the network and transport of authority. DN-0095 adds durable
responsibility, DN-0096 exact acceptance evidence and ordered replicated
state. The following construction separates correct participants' resource
transitions from statements supplied by untrusted participants. It is an
informative conditional interpretation.

## Authenticate evidence before interpreting authority

DN-0096 treated an authenticated acceptance receipt from a non-Byzantine
acceptor as evidence of its actual durable transition. Under Byzantine
faults, authenticity has a weaker consequence. A cryptographic signature
(or suitable transferable authentication mechanism) certifies an identity's
endorsement of the exact signed contents, subject to the authentication
model. It does not by itself establish the truth of the endorsed claim,
the signer's durability or conformance to the protocol.

For this candidate, distinguish an untrusted received message, an authenticated
endorsement and an established protocol assertion. A verifying provider
must check membership, authentication, canonical message binding, protocol
instance, configuration, log position, round, phase and value identity.
The semantic value of the endorsement depends on the proof rule that uses
it. A correct replica's vote additionally has the prescribed transition
origin, because correctness assumes its verified local protocol. A Byzantine
replica's vote may have no such origin beyond its control of that identity.
Cryptographic assumptions and the fixed fault bound make the distinction
sound. The verifier need not know which replicas are faulty.

Signatures for different phases or instances cannot be combined as one
certificate. Replays of the same endorsement contribute at most one identity.
A Byzantine signer can produce conflicting authentic endorsements for the
same phase and round. The evidence representation must retain both claims
for verification and possible accountability, rather than make their union
silently erase a conflict or represent two distinct voters. A certificate
counts that signer only once for its specified value. Correct signers must
maintain their local once-per-phase authority across crash and restart;
rolling back that record can constitute equivocation.

This changes the authority boundary of the earlier derivation. Compatible
resource contexts account for the local transition authorities of correct
participants. Messages can carry identity-bound assertions, but no general
resource conservation theorem covers the internal states of Byzantine
participants. A sound cross-provider interpretation must admit their
arbitrary authenticated behavior explicitly. It can still derive a global
logical decision from certificates because enough identities in the
certificate obey the protocol. Authentication, fault containment, trusted
membership and the correct-process interpretation are semantic premises,
not consequences of a linear message or a typed effect signature.

## Derive Byzantine quorum geometry

For two quorums `Q` and `R` of size at least `q` drawn from `M`, and a set `B`
of faulty identities with `|B| <= f`, the earlier cardinality observation
extends to the number of correct identities in the intersection:

```text
|Q intersect R| >= 2q - n
|(Q intersect R) minus B| >= 2q - n - f
```

A positive correct intersection requires `2q > n + f`. To be able to form
a quorum without any help from faulty participants requires `q <= n - f`.
Combining these inequalities gives `n > 3f`. At the minimum integer size
`n = 3f + 1`, choose `q = 2f + 1`.

Then every quorum contains at least `f + 1` correct identities, and every two
quorums intersect in at least `f + 1` identities, at least one of whom is
correct. These results follow from exact identity and set composition with
an explicit bound on compromised membership. For unequal quorum sizes the
corresponding cross-quorum condition is `q1 + q2 > n + f`.

This is quorum geometry, rather than a universal resilience lower bound for
all forms of Byzantine agreement. Different synchrony and authentication
models have different achievable thresholds, as the signed and unsigned
settings of [The Byzantine Generals Problem][generals] illustrate. The
threshold above is the sufficient intersection condition of the selected
quorum-certificate approach with progress possible without faulty votes.
Protocols such as [PBFT][pbft] and [HotStuff][hotstuff] use Byzantine quorums
in their agreement constructions.

Consider three replicas A, B and C with one faulty replica B. Two ordinary
majorities `{A,B}` and `{B,C}` can endorse different values, and the sole
intersection can equivocate. With four replicas and one fault, quorums of
three overlap in at least two identities. At least one correct participant
must then endorse both conflicting certificates if both exist in the same
phase and round. Its verified once-per-phase signing rule excludes that.

The compositional evidence observation remains an idempotent union of
endorsements indexed by exact statement. Its cardinality is additive over
distinct signer identities for that statement. Membership and uniqueness
prevent an adversary from contributing additional votes merely by sending
more messages or inventing new logical signer names.

## Derive agreement across rounds

Within a single round, the correct intersection theorem and correct voters'
once-per-phase rule exclude conflicting quorum certificates of the same
phase. Across rounds, a correct participant is ordinarily allowed to vote
again. The protocol must ensure that these votes cannot invalidate a prior
decision. A unique round number or a quorum of latest promises alone cannot
establish this under Byzantine behavior, because a faulty replica may lie
about its previous acceptance, and a faulty leader may conceal a certificate
or propose conflicting values to different peers.

### A sufficient locking protocol

Consider a two-phase voting and locking safety fragment inspired by
[Tendermint's consensus rules][tendermint]. This is a deliberately bounded
abstraction of the safety mechanism, with no proposal selection or progress
algorithm. Each consensus position is an instance. A correct replica's
local state includes its highest entered round, its committed voting records
and its current lock `(lockRound, lockValue)`, initially absent. It also
tracks verified certificates it has learned.

A `PrevoteQC(r,v)` comprises a quorum of authentic prevotes for `v` at round
`r`. A `CommitQC(r,v)` comprises a quorum of authentic precommits for `v` at
that round. All votes and certificates bind the instance and membership.
A correct replica must obey:

- Rounds only increase and old-round votes are never emitted after entry
  into a higher round. The one-vote limit per phase and round and the lock
  survive recovery.
- To prevote a nonempty value `v`, verify its external validity predicate.
  The replica may vote if unlocked or already locked on `v`. If locked on
  another value at round `l`, it requires a verified `PrevoteQC(r',v)` with
  `l < r' < r`, where `r` is its current round.
- To precommit nonempty `v` at `r`, verify a `PrevoteQC(r,v)` and follow the
  same lock-admissibility rule for changing a conflicting earlier lock.
  It then durably records `(r,v)` as its lock and its precommit before
  emitting the authenticated message. This reference fragment also requires
  that it previously prevoted `v` in that round. Abstention, timeouts and
  advancement without a certificate leave the lock intact.
- A correct learner accepts a decision only from a verified commit
  certificate for an externally valid value. It preserves any learned
  decision and remains subject to the same signing obligations if active.

Invalid or conflicting proposals may be refused. A correct replica cannot
trust a leader's claimed earlier round or claimed lock proof without the
actual verified certificate. A Byzantine replica can emit any prevote or
precommit under its own identity without acquiring a lock. A commit
certificate nonetheless contains at least `f + 1` correct signers who did
satisfy the locking condition.

This uses the resource algebra to express local state-indexed signing rights,
monotone lock state, durable support, and idempotent evidence of a certificate.
It does not require the remote network to obey those local rights. Correctness
requires verifying the implementation of the protocol at each correct signer,
and assuming the bound on signers outside that interpretation.

### Agreement proof

Suppose a commit certificate for `v` at round `r` exists. At least `f + 1`
correct precommit signers durably locked `v` at `r`. Same-round quorum
intersection excludes a conflicting prevote or commit certificate at `r`.

Assume for contradiction that there is a least later round `r2 > r` with a
prevote certificate for a different value `w`. Its quorum intersects the
commit quorum in at least one correct replica `i`. For `i` to prevote `w`
at `r2`, it must first have precommitted `v` at `r` and hence established the
lock. It could not precommit its earlier-round vote after entering `r2`.
If its lock subsequently changes to a different value before `r2`, the
precommit rule requires a conflicting prevote certificate strictly between
`r` and `r2` (or at the intermediate round itself), contrary to minimality.
A renewed lock on `v` only raises the unlocking threshold. Thus its vote
for `w` at `r2` would require an earlier conflicting prevote certificate
between its lock round and `r2`. No such certificate exists. This is a
contradiction.

Every commit certificate contains a correct signer who precommitted only
after verifying a matching prevote certificate. Therefore no later commit
certificate for a different value exists. Any two purported conflicting
commit certificates can be ordered by round, or compared within the same
round. The argument establishes agreement for the stated protocol under
the fixed fault model, regardless of equivocation, delays or message loss.
The proof assumes actual durability and authentication of each correct vote
and lock, including the absence of rollback of correct signing state.

### Validity and progress

The quorum proof establishes agreement. External validity follows additionally
from correct prevoters checking a shared deterministic predicate and a
commit certificate containing correct signers. A signature on a malformed
or unauthorized command from a Byzantine client is insufficient for
admission. Classic Byzantine agreement variants impose validity conditions
on the set of correct parties' initial proposals, for example unanimity of
correct inputs. Such a condition needs an appropriate proposal and voting
contract. The generic external validity predicate alone does not establish
that stronger property.

The locking fragment may block. Progress requires a justified rule for
selecting and transporting proposals and earlier certificates, coordinated
round advancement and sufficient communication among correct voters. A
faulty leader can withhold certificates or propose inconsistent messages.
A correct leader and eventual timely communication are useful assumptions
under a protocol that actually ensures a round can complete; they are not
a progress proof of this fragment. Protocols such as HotStuff provide
particular safety and liveness constructions under explicit partial-synchrony
assumptions. As in DN-0096, [FLP][flp] already rules out unconditional
termination of deterministic consensus in its asynchronous crash-failure
model. The Byzantine adversary includes that failure behavior.

## Compose Byzantine decisions into replicated state

For each log position, a valid commit certificate supplies the unique logical
value under the preceding agreement theorem. Certified log fragments can
merge by exact position. A correct replica applies only the justified
contiguous prefix, never skipping an unknown position. Consequently any two
correct replicas' committed prefixes agree on common positions. A certificate
can be obtained from untrusted transport or a Byzantine replica, provided
its individual endorsements and the full binding are independently verified.
A Byzantine replica's unsigned or individually signed claim of a prefix
cannot replace that proof.

With the same deterministic verified command transition `step`, the invariant
of DN-0096 now quantifies only over correct replicas:

```text
state_i = fold(step.state, S_0, L_(applied_i))   for correct replica i
```

Agreement on the log and equal initial state establish equal logical state
at equal applied positions by induction. Each correct replica must perform
its local transition under valid durable application and request-deduplication
contracts. A Byzantine replica may report any state or apply the command
incorrectly, and the invariant makes no claim about it. The logical service
invariants hold for correct replicated state when the transition preserves
them for every admissible command. A quorum of authentic votes on a command
binds the logical decision. It does not prove that every signer executed
that command.

Application-level validity may depend on the complete prior chosen state,
for example authorized balance use, an application's resource ownership
rules, protected transaction preparation, or a request's identity and
arguments. To use a state-dependent precondition at consensus admission,
correct replicas must verify it against the agreed predecessor state or
other appropriate authenticated evidence. Alternatively, the deterministic
state machine may interpret a chosen request by rejecting it with a logical
error. Replication cannot make an invalid state transition valid simply by
replicating it. Requests must bind their complete arguments; a certificate
on a value identifier assumes the identifier uniquely binds the value under
the selected authentication and collision-resistance model. Delivery and
retention of the command contents require a separate availability contract.

Checkpoint and state transfer across untrusted peers require verification
of the claimed state and its committed prefix relationship, for example by
replaying a verified log or validating a state digest attested at the
appropriate application boundary by a sufficient quorum of correct-protocol
replicas. A certificate for the log alone does not authenticate an arbitrary
snapshot. Retiring prior data needs an availability and recovery argument
ensuring correct replicas can still reconstruct the certified state.

### Client observations and external operations

A client cannot rely on a response from one untrusted replica. In a PBFT-like
service, `f + 1` distinct authenticated matching replies bound to the exact
client request suffice to establish that at least one correct replica gave
that reply, provided the correct replica's reply contract requires finalized
ordered application and the appropriate consistency guarantee. See
[PBFT][pbft]. This reply threshold proves existence of a correct endorsement.
It differs from the `2f + 1` threshold used to establish decisions. An old
valid commit proof or reply to a different request supplies no freshness
of a new read. Linearizability still requires a log and response protocol
that respects real-time request order, as in DN-0096.

The replicated logical resource authority can be used once through an
admitted chosen command with deterministic request deduplication. External
physical resources require additional enforcement. A Byzantine replica can
issue a foreign service call regardless of its alleged local Ash resource
state. If one replica holds an external credential that independently
allows a transfer, restricting its normal code cannot stop a compromised
replica from making that transfer. To extend the service guarantee to that
external effect, the external provider must itself enforce a certificate,
threshold authorization, an authenticated idempotency contract, or another
adequate trusted boundary. This contains the same distinction between
logical state and physical authority as DN-0096, now under adversarial
behavior. A replicated intent alone does not enforce correct use of an
external credential or availability of an executor.

## Compose trust and adversarial effect providers

The earlier resource/effect abstraction can be used to represent a verifier
with explicit inputs and postconditions. For example, a provider can turn
untrusted bytes into authenticated statements, aggregate exact statements
into quorum certificates, and interpret the certificate through a proved
agreement rule. The validation must fail closed for wrong identities,
configuration, round, phase or value. A successfully checked certificate
carries only the predicate justified by its interpretation. A dynamic
resource identity or trusted evidence cannot be introduced from an arbitrary
remote claim merely because that claim has the expected source type.

Correct signer code uses resource/effect contracts to constrain signing,
state updates, storage and transport. Alternative providers for authentication,
signature aggregation, networking and persistence are admissible when they
preserve those contracts. A Byzantine signature may be authentic and
contradictory; an effect handler cannot translate such a signature into
unconditional evidence of honest behavior. The verification chain is the
exact membership and fault model, message authentication, correct-process
protocol correspondence, certificate safety theorem, and the deterministic
state-transition and client-response interpretations.

The fixed membership, fault bound and authentication scheme are part of the
trust assumptions. A common vulnerable dependency may compromise many
identities, invalidating a nominal fault bound. If a key or replica is
compromised over time, recovering current state does not erase the attacker's
ability to produce earlier signed messages. Mobile/adaptive faults, key
revocation and membership changes need explicit historical trust and
transition rules; the fixed-set proof cannot simply be reused across them.

[DN-0098](DN-0098-byzantine-reconfiguration-and-trust.md) extends this
fixed-configuration derivation to certified membership handoff and historical
trust dependencies.

## Verification boundary

| Property | Algebraic basis | Additional premise |
| --- | --- | --- |
| Correct quorum intersection | Exact membership and cardinality minus fault bound | Fixed authenticated membership and actual fault bound |
| Certificate composition | Idempotent union of identity-bound endorsements | Sound authentication and statement binding |
| Same-round uniqueness | Correct intersection and one signing transition | Correct signers enforce durable once-per-phase rights |
| Cross-round agreement | Monotone locks and justified certificate transitions | Correct-process protocol and recovery correspondence |
| Command validity | Predicate checked by correct voters or deterministic state machine | Sound application authorization and state-dependent checks |
| Replica consistency | Agreed prefix and sequential deterministic fold | Correct replicas verify, recover and apply justified state |
| Client result | Exact authenticated matching responses | Correct reply and freshness contract |
| External resource effects | Certified logical authority and request identity | External authorization and settlement enforcement |
| Progress and availability | Enough correct identities for quorum | Protocol-specific synchrony, communication and leader progress |

The conditional Byzantine agreement theorem uses the same exact resource
and evidence composition as DN-0096, with a strengthened interpretation of
quorum intersection and cross-round locking. Byzantine replication follows
for correct replicas from the resulting certified common prefix. The new
semantic dimension is a trust-aware interpretation of resource and effect
claims. The correctness theorem quantifies over an explicitly constrained
adversarial environment, rather than treating every remote process as a
well-typed Ash computation. Authentication and the failure assumptions must
be justified separately from structural resource laws.

## Reproducible bounded evidence

The bounded experiment is retained in
[consensus-experiment/byzantine_model.py](consensus-experiment/byzantine_model.py).
It checks finite quorum configurations, explores a reference locking model
with three correct signers and one equivocating Byzantine signer, and includes
negative controls that weaken the quorum threshold or remove durable lock
constraints. It also checks matching reply evidence and deterministic
application of certified commands in an abstract client/replica comparison.
The criteria are no split commit under the stated assumptions, a reachable
split under each weakened safety premise, and correct replica/client state
agreement under the assumed certificate and reply contracts.

Run from the repository root:

```text
python3 docs/design/consensus-experiment/byzantine_model.py
```

The quorum checker evaluated 9,326 pairs of quorums and fault-set
configurations for `f = 0, 1, 2` at `n = 3f + 1`. All had a correct
intersection and an available quorum among the non-faulty identities.
The round model explored three rounds over two admissible values. There
were 888 reachable round-boundary states (counted separately per round)
and 88,912 labeled transitions, including transitions which reached the
same successor by different vote deliveries. All 330 decided states had
only one committed value. The exploration included 8,304 transitions with
a legal vote change from an existing lock justified by a higher certificate.

Both negative controls found a split. With quorum size two, two different
values achieved commit certificates in the same round through the same
faulty signer and different correct signers. With quorum size three and
unconditional abandonment of earlier locks, consecutive rounds committed
different values despite correct quorum intersection. The counterexample
traces are printed by the retained script.

The replica/client comparison checked 108 correct-replica configurations
with up to two applied positions in two chosen slots, including repeated
request identities. It enumerated 8,192 reply patterns, allowing each
correct replica to withhold its finalized result and the Byzantine signer
to endorse any subset of the five modeled response values. Every one of
3,008 accepted matching result certificates corresponded to the correct
logical result. These are counts of abstract patterns, not network traces.

This retained experimental artifact supports reproduction and independent
challenge of the reported finite results. It abstracts authentication, stable
storage, correct-process execution and explicit message queues. It is not a
production implementation, a general protocol verifier or an Ash language
theorem. The derivation is a safety fragment and the model does not check
leader liveness or arbitrary asynchronous round schedules.

## Open questions

- Can Ash's existing exact evidence and provider contracts express the
  distinction between authenticated endorsement and justified protocol truth
  without extending ordinary resource or row machinery?
- What assertion model should support correct-process and adversarial
  transition judgments, durable signing obligations and fault-bound premises?
- How can a verified provider state its authentication and dependency trust
  assumptions so composition cannot silently enlarge its fault model?
- Can certified logical authority mediate external physical-resource effects
  with explicit authorization and replay contracts across trust boundaries?
- What evidence and operational semantics justify safe reconfiguration,
  state transfer, key rotation and progress for more complete BFT providers?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[generals]: https://www.microsoft.com/en-us/research/wp-content/uploads/2016/12/The-Byzantine-Generals-Problem.pdf
[pbft]: https://www.usenix.org/legacy/events/osdi99/full_papers/castro/castro_html/castro.html
[hotstuff]: https://arxiv.org/abs/1803.05069
[tendermint]: https://github.com/tendermint/tendermint/blob/main/spec/consensus/consensus.md
[flp]: https://www.cs.princeton.edu/courses/archive/spr22/cos418/papers/flp.pdf

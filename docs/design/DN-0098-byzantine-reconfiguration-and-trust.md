# DN-0098: Byzantine reconfiguration and trust

- ID: `DN-0098`
- Status: exploring
- Related: [DN-0097](DN-0097-byzantine-agreement-and-replication.md),
  [DN-0096](DN-0096-consensus-and-replicated-state-machines.md),
  [DN-0095](DN-0095-distributed-transactions-under-partial-failure.md),
  [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md)

## Question and scope

Can the resource and effect interpretation of Byzantine agreement in
DN-0097 extend to changing replica membership, quorum policy, and trust
assumptions? Can safe authority transfer between configurations, including
disjoint configurations, be derived from exact resource composition and
certified transitions?

This note considers an ordered sequence of configurations of one replicated
service. Each has authenticated equal-weight membership, its own Byzantine
fault bound, and a quorum policy satisfying DN-0097. A correct replica
validates one committed predecessor before voting at the next log position.
Reconfiguration is a committed command with an explicit activation boundary
and no pipelined voting across that boundary in the reference protocol.
The network can delay, duplicate or lose messages. Stable storage and
correct-process recovery are assumed as in DN-0097. The main safety argument
assumes the historical authenticity and fault premises continue to hold for
certificates used in the configuration chain. A later section examines how
future compromise can defeat this assumption. Byzantine faults migrating
within one voting period, dynamic weighted voting, concurrent independent
configuration proposals without total ordering, and a full asynchronous
reconfiguration implementation remain outside the reference profile.

The current [qualified-value rules][qual] track permission and retained
support on normal paths. The current [effect-row rules][rows] name unordered
exact operation requirements. Neither provides distributed agreement or
historical trust semantics. DN-0090 derives sealed resource accounting and
settlement. DN-0055 separates placement, access and identity. DN-0095
extends obligations across crash/recovery and DN-0096 and DN-0097 derive
agreement under fixed membership assumptions. This note reuses those
results conditionally and adds an interpretation of configuration change.

## Configurations index authority and evidence

Let the resource identity of a configuration be `C_e`, including the service
identity, a unique epoch identity `e`, an authenticated membership map `M_e`,
its voting policy and the relevant key versions. The map binds exact member
and signing-credential identities. A change to keys, membership or voting
policy creates a new configuration identity, even when some processes remain.
The actual Byzantine fault bound `f_e` and authentication assumptions are
part of the verification context. A declared bound in a committed record is
not evidence that the actual environment satisfies it.

For equal weights, take a quorum threshold `q_e` satisfying:

```text
2 q_e > |M_e| + f_e
q_e <= |M_e| - f_e
```

As before, votes and certificates bind the service, configuration, position,
round, phase and value. Evidence for one configuration is not counted toward
another's threshold merely because the same physical signer remains present.
A physical process may hold distinct epoch-specific signing obligations and
recovery state. Reusing an identity or credential requires proof that prior
messages and authority cannot be mistaken for the new role. A configuration
record denotes the authorized set for its own positions. Possession of a
new signing key establishes control of that key but does not activate the
new configuration.

Separate three facts:

- Membership authority establishes which identities may participate in a
  particular consensus instance.
- Voting endorsement evidence establishes which exact statements those
  identities authenticated, with protocol-specific conclusions under the
  stated correct-process assumption.
- Trust assumptions establish which signing and transition properties remain
  sound for a sufficient set of identities, including when certificates are
  examined after their original issuance period.

The algebra tracks these facts with explicit origins and identities. In
particular, adoption of a membership record does not prove that the declared
fault bound is true or that the new signers are independent failure domains.
The authorization policy for selecting a configuration and the security
assumptions about that configuration are different obligations.

## Direct cross-configuration quorum intersection

For `Q_old` and `Q_new` chosen from configurations `C_old` and `C_new`, let
`B_cross` contain identities in their shared membership which may violate
continuity of the correct-process protocol at either side of the transition.
This includes relevant key compromise or failure to retain a required lock.
The identity set law gives:

```text
|Q_old intersect Q_new| >= q_old + q_new - |M_old union M_new|
|(Q_old intersect Q_new) minus B_cross|
    >= q_old + q_new - |M_old union M_new| - |B_cross|
```

A negative lower bound provides no positive intersection guarantee. To
derive a common correct identity by this calculation requires:

```text
q_old + q_new > |M_old union M_new| + |B_cross|
```

A more precise quorum policy can establish the intersection directly for
all admissible cross-configuration quorum pairs. Arithmetic alone is not
a transition theorem. The common correct identity must actually preserve
the relevant accepted-value, locking or decision obligations when its role
changes. If the two certificates are scoped to unrelated operations, even
correct overlap does not establish a common interpretation.

For two four-member configurations with quorum threshold three and a stable
one-fault bound, replacing one member leaves three shared identities, a union
of five, and a guaranteed intersection of only one. That identity may be
the faulty one. Thus both configurations independently satisfy DN-0097,
and yet their quorums need not have a correct member in common. If the
fault sets can change between epochs, even unchanged membership can fail
to give a continuously correct intersection: with quorums of three, the
two common signers could be compromised in different epochs. An analysis
that counts only each epoch's separate fault bound misses that possibility.

A direct-overlap protocol can use stronger cross-quorum intersection and a
proved authority-preserving transition. It can restrict the speed of
membership evolution or use joint configurations. The following alternative
uses certification of an explicit predecessor boundary, so it admits
disjoint consecutive memberships.

## Reconfiguration as certified authority handoff

The delegation, sealing and settlement constructions in DN-0090 and DN-0095
suggest an authority-transfer protocol. Let `k` be the final log position
under configuration `C_e`. The old configuration decides a reconfiguration
command which names one exact successor `C_next` and fixes the activation
boundary. The committed predecessor, final command, resulting logical
state or its verified digest, and successor record form a handoff anchor.
Its certificate is an ordinary old-configuration Byzantine commit proof
under DN-0097, with the appropriate external validity checks.

Use a reference log discipline in which each correct replica verifies the
certified predecessor and determines the membership for the next position
from its state. The configuration is therefore a function of the agreed
prefix, not the replica's independently observed membership list. A correct
replica cannot vote at a later position until it knows the predecessor
certificate and the authorized configuration for that position. If the
predecessor commits a reconfiguration, later positions belong to its
successor. This prohibits a correct old member from producing a new vote
under the old configuration after the boundary. A delayed replica may not
yet know the boundary, but without the predecessor it cannot vote past it.
Any competing certified value at the boundary would contradict the
old-configuration agreement theorem. Pipelined implementations must establish
an equivalent boundary property, including disposition of already issued
higher-position votes. The reference profile avoids that extra proof.

Model the transition with the following conceptual authority states:

```text
Active(C_e, prefix) -> Sealed(C_e, handoff)
Sealed(C_e, handoff) tensor Ready(C_next, handoff)
    -> Active(C_next, handoff.prefix)
```

`Sealed` denotes the end of old voting authority for this log after its final
position, under the certified-prefix discipline. It is not a claim that
all old processes have stopped running or that all their keys have already
been erased. `Ready` denotes authenticated successor readiness for exactly
that certified handoff. The activation is one logical transition derived
from matching evidence. Any correct learner may reconstruct and distribute
its evidence without activating a second logical configuration. Each local
replica still needs to install its own state before serving or voting.

The handoff does not need a common replica identity across the two
configurations. What connects them is the certified predecessor identity and
preserved state interpretation. The sufficient protocol is:

| Transition | Required evidence or authority |
| --- | --- |
| Propose next configuration | Authorized membership-change command within the old service's deterministic transition policy |
| Seal old epoch | Old Byzantine decision certificate at its final position, binding the successor and handoff anchor |
| Install successor state | Verify the old certified prefix from a trusted configuration, then verify the checkpoint/state against that exact anchor |
| Acknowledge readiness | Persist the verified logical state and local starting obligations, authenticate readiness for that one anchor and successor identity |
| Activate | Obtain old boundary certificate and a successor quorum of matching readiness evidence |
| Vote in successor | Verify activation, correct local state and correct position, then use the successor's own Byzantine voting protocol |
| Retire old support | Settle or transfer outstanding storage, serving, replay and recovery obligations under a proved retention and availability contract |

A quorum of successor readiness receipts ensures at least `q_next - f_next`
correct replicas have persisted the certified state under the stated fault
model. Readiness is a separate evidence phase. It does not choose a
configuration independently of the old decision, establish a new Byzantine
fault bound, or guarantee that those replicas will remain online. It also
does not license deletion of old recovery state if the successor needs
additional history to recover later. A correct signer verifies the old
certificate and the complete local materialization before issuing readiness.
A Byzantine signer can claim readiness without having stored anything.

The new configuration's initial state can be checked by replaying the old
verified log or by using a checkpoint certificate whose validity predicate
binds the resulting state and prefix. A raw state digest from a leader is
insufficient. The state-machine transition must carry unresolved logical
obligations, including pending requests, deduplication records, logical
resource ownership, prepared transactions and recovery responsibilities.
The new replicas materialize copies of that logical state without creating
new logical instances of those resources. Physical storage conversion and
transfer must preserve representation and interpretation. A change of
application semantics needs an explicitly authorized deterministic migration
with its own invariant proof.

## Conditional safety proof of chained configurations

Assume every installed configuration satisfies DN-0097 agreement and
external validity for its authorized log positions. Assume every correct
replica verifies predecessor and handoff certificates and obeys the
position-boundary discipline. Historical certificates used by correct
replicas must satisfy their original security interpretation at verification
time, as discussed below.

Starting from a trusted initial configuration and state, perform induction
on the certified log prefix:

- If the next position is an ordinary command, the unique certificate for
  that position under the currently authorized configuration extends the
  unique prefix. Deterministic application preserves the service invariant.
- If it is a reconfiguration command, the current configuration's agreement
  theorem establishes one unique boundary command and successor. Any
  candidate using another command, successor or state anchor cannot be a
  valid extension of this prefix. Correct old replicas cannot vote past
  that boundary in the old epoch. Correct successor replicas activate only
  from the matching boundary plus readiness proof and begin from the same
  certified state. Their quorum proof applies to the next position.

Consequently two correct verifiers starting from the same trusted anchor
cannot accept divergent certified prefixes. If there were a first divergent
position, their common preceding prefix would determine the same authorized
configuration and same starting state at that position. DN-0097 excludes
conflicting commitments in that configuration. This also establishes a
single activation sequence despite independent reconfiguration proposals and
delayed activation messages. A later configuration can have entirely new
members, provided its authority and state are certified by its predecessor
and the new trust premises hold. Every correct replica's applied state
remains a deterministic fold of the unique certified prefix as in DN-0096.

This is a conditional safety construction. It assumes verified per-position
agreement and historical certificate validity. It does not derive actual
cryptographic security or consensus from resource conservation, require
simultaneous global process state changes, or establish that a reconfiguration
will complete. In particular, if the old quorum cannot decide its successor,
or the new quorum cannot install the anchor, the reference protocol can block.
An emergency external authority may authorize a new trust root under an
explicit policy. That changes the continuity premise and requires its own
resolution of potentially conflicting old history.

## Joint quorum handoff and independent settlement

Readiness receipts from the new group and the terminal certificate from the
old group are a composite authorization over two distinct contexts:

```text
JointHandoff(h) = OldBoundary(h) tensor NewReadiness(h)
```

Here both evidence components refer to the same complete handoff anchor
`h`. Counting votes across both memberships into a single undifferentiated
threshold could allow insufficient participation from one side. Even a
signer present in both groups contributes through two scoped roles with
different predicates and thresholds. The shared anchor constrains composition.

This describes a sufficient barrier between epochs. A protocol admitting
ordinary operations during a joint-membership phase needs a joint quorum and
position discipline for those operations, with safety across entry, joint
operation and exit. It cannot inherit that guarantee from the barrier alone.
If the joint phase requires separate old and new certificates for each
position, proving agreement still requires the correct signing protocols
and compatible transitions on both sides. A union of two quorum contexts is
not itself a quorum-transition proof.

DN-0090's accounting also applies to support that outlives the boundary.
For example, count outstanding state-transfer, query, prepared-operation or
recovery obligations by exact identity, seal new uses under the retired
protocol, and settle each only when its completion or handover is evidenced.
The logical ability to authorize new decisions can end while old storage,
terminal receipts, historical verification keys or recovery services remain
necessary. Retirement of voting authority and reclaiming its backing are
distinct transitions. A quorum of readiness receipts certifies a sufficient
initial transfer, whereas deletion of the original copies needs a separate
retention/durability contract. Scope closure must respect those obligations.

## Historical trust and long-range compromise

Consider an epoch while at most one of its four members is faulty. A quorum
of three legitimately certifies its successor. Suppose after retirement an
adversary obtains three old signing keys without restriction on which old
messages can be authenticated. It can construct signatures on an alternative
successor with the old epoch and log position. Those signatures can pass
ordinary verification even though the alternative command was never decided
in the original execution. A fresh verifier with only the old public keys
cannot distinguish the fabricated history by its signature threshold alone.
Configuration indexing prevents cross-epoch mixing but does not stop someone
holding an earlier credential from signing new statements labelled with that
old epoch.

The earlier inductive proof depends on an enduring interpretation of the
old certificates. It is insufficient to say that the bound held only at the
time the original decision occurred. For a verifier evaluating historical
messages, a sufficient premise is that at most `f_e` old identities can
produce arbitrary statements in the signing domain of epoch `e`, including
retroactively after retirement. The other identities' statements must still
have their correct-protocol origins. If different sets of keys are
compromised over time, the total set capable of producing arbitrary old
statements can exceed the old fault bound despite every active set meeting
its current bound.

### Forward-secure signing as authority evolution

A candidate provider interpretation uses forward-secure signing keys whose
secret authority evolves monotonically with a period index. The old public
verification material can remain valid for previously issued messages. An
honest key evolution consumes the ability to create signatures in the
retired domain and supplies the next period's signing authority:

```text
Sign(i, period e) -> Sign(i, period e+1)
```

For a retired member, the operation can instead end its signing role. An
implementation must establish unavailability of the old secret material,
including recoverable backups and crash-interrupted rotation, before claiming
this transition. Source-level consumption of a secret wrapper is insufficient
to establish erasure. A key evolution theorem requires cryptographic security
and an assumption governing compromise before erasure. Already leaked keys
cannot be made un-leaked retrospectively by changing the resource wrapper.

Under a forward-security interpretation with effective erasure before the
relevant later compromise, learning a later key does not enable authentication
in the old signing domain. This makes the historical authority transition
more amenable to resource conservation: old verification evidence persists
while the capability to issue additional old statements is lost. For the
reference epoch-induction proof, the provider must establish the above
historical bound on arbitrary old statements, counting keys compromised
before erasure and any identities whose erasure cannot be justified under
the failure model. An erasure acknowledgement from a Byzantine signer alone
cannot prove that it deleted its key. Secure erasure by only the quorum's
correct signers also needs care: other signers may later become compromised,
and correctly issued earlier-round endorsements for another value can remain
available to an adversary. Quorum size and fresh-key counts alone do not
establish historical consensus safety.

[Kuznetsov and Tonkikh's asynchronous Byzantine reconfiguration work][reconfig]
uses forward-secure signatures to neutralize superseded configurations in a
more general dynamic-object protocol. Its results support investigating such
an authority-evolution interpretation. This note does not derive their
protocol or claim that arbitrary application-level key rotation provides its
security guarantees.

### Trust anchors with expiry

An alternative trust model retains a previously verified checkpoint and
specifies a period during which its relevant historical validator assumptions
remain sound. Within that period the verifier may authenticate a successor
through the prescribed certificate chain or another justified overlap rule.
After expiration it requires a fresh trusted anchor or another historical
security proof. A signature chain starting from an expired root with no
independent current trust premise does not establish which history is real.

[A Tendermint Light Client][lightclient] formalizes a changing validator set
and a trusting-period fault assumption to justify verification of new headers.
This provides a comparison for carrying dependencies on time, configuration
and trust roots as explicit provider premises. A source-level lexical Scope
cannot supply an authenticated time source, current fault information or a
new trust anchor. A verifier may persist an already known valid prefix and
refuse incompatible histories; that does not make an offline verifier able
to reconstruct the original chain from compromised historical keys alone.

Time-bounded trust is a different guarantee from permanent historical
unforgeability. An evolving trust context records what may be verified now
and what evidence must be refreshed. Admission can fail or remain pending
when its prerequisites are unavailable. A verified decision does not confer
external control on its signers, and revoking future participation does not
retroactively remove valid historical decisions or undo logical state.

## Effects and authority across configuration changes

The candidate provider interface can expose operations to propose a change,
verify an old boundary, install a successor checkpoint, attest readiness,
activate a configuration, and settle retired obligations. The effect row
records these interaction requirements. Resource-indexed transition contracts
carry the expected epoch identity, authorized predecessor, readiness context,
state anchor and the remaining responsibilities.

A handler may interpret the operations using consensus, storage, signature,
clock and networking providers. The interpretation must establish the
appropriate trust dependencies at the verification boundary. For example,
a cached proof of an old key's membership cannot authorize an arbitrary
future vote; a retired key may still verify a historical statement, while
its old signing authority is no longer admitted. Epoch identities preserve
that relation without requiring distinct effect rows for every individual
message. A dynamically issued trust or membership witness needs a verified
construction and an exact lifetime/security contract, not just a nominal
state tag.

The logical resource composition can represent dependency on a historical
root, an evolving signing authority and certified membership changes.
This allows different reconfiguration and trust providers to be compared by
contracts about their verified prefixes, transition boundaries, replay and
failure assumptions. One global theorem can compose their conditional
results when those contracts and their security premises are compatible.
A provider cannot infer or improve an actual fault bound from local effect
handling or successful voting alone. Correlated failures or a compromised
admission authority may invalidate all of its declared quorum assumptions.

[DN-0099](DN-0099-mobile-adversaries-and-proactive-trust-renewal.md) extends
this historical trust interpretation to temporal fault accounting, guarded
proactive recovery and credential renewal.

## Verification boundary

| Property | Algebraic basis | Required interpretation |
| --- | --- | --- |
| Direct safe intersection | Exact membership and set cardinality | Bound on faults affecting the shared signers across epochs and preserved voting obligations |
| Unique successor | One certified predecessor-bound reconfiguration decision | Old Byzantine agreement and authorization of the configuration command |
| No old-epoch extension after boundary | Indexed authority and certified predecessor discipline | Correct voting implementation, disposition of pipelined work if allowed |
| Safe activation of disjoint membership | Compose exact old boundary and new readiness evidence | Verified state transfer, correct new membership and security premises |
| Joint state consistency | Induction over certified prefixes | Deterministic state and obligation preservation, including migration |
| Historical authenticity | Epoch-scoped evidence and monotone signing authority | Durable key evolution/security or an appropriate trusted-anchor model |
| Reclaim retired support | Sealed exact obligations and authenticated settlement | Recoverable state transfer, retention and availability contract |
| Progress across reconfiguration | Quorum geometry in each epoch | Communication, correct successor admission, per-epoch consensus and state-transfer liveness |

Safe reconfiguration is therefore expressible as a resource-authority handoff
whose certificate binds the exact successor and the preserved state. The
conditional agreement proof extends by induction over that handoff. Changes
in trust are explicit semantic dependencies of evidence, and require
correspondence to actual authentication, fault and historical-key models.
The algebra cannot establish those external facts simply by composing
well-typed configurations.

## Reproducible bounded evidence

The retained experiment is
[consensus-experiment/reconfiguration_model.py](consensus-experiment/reconfiguration_model.py).
It checks cross-membership quorum intersections, certificate-based activation
of disjoint successor configurations, the predecessor-boundary rule, and
historical key compromise under simple abstract security profiles. Negative
controls remove the predecessor authorization or old-epoch voting restriction,
and allow fresh historical signatures after key theft. The criteria are a
unique certified successor and no valid old-epoch continuation under the
reference guards, and reachable conflicting activation or historical evidence
under the corresponding weakened assumptions.

Run from the repository root:

```text
python3 docs/design/consensus-experiment/reconfiguration_model.py
```

The direct-overlap checker enumerated all pairs of three-member quorums in
four-member configurations sharing zero to four identities, with every
possible single faulty identity in their union. It found:

| Shared membership | Minimum quorum intersection | Pairs/fault choices without a correct intersection |
| --- | ---: | ---: |
| 0 | 0 | 128 / 128 |
| 1 | 0 | 58 / 112 |
| 2 | 0 | 22 / 96 |
| 3 | 1 | 6 / 80 |
| 4 | 2 | 0 / 64 |

With unchanged membership but independently varying the faulty identity in
each epoch, 24 of 256 quorum/fault combinations lacked a continuously correct
intersection. This checks only the intersection predicate, not a direct
cross-epoch locking protocol.

The anchored-handoff experiment enumerated 1,328 receipt patterns for one
old configuration and two alternative, mutually disjoint successor groups,
each with four members and at most one faulty signer. All 320 successful
activation patterns identified the sole old-certified successor and had at
least two correct readiness contributors. The 64 stale-continuation patterns
could not form an old quorum under the certified-predecessor guard. Removing
the old authorization and its prerequisite for correct readiness allowed both
candidate configurations to self-activate. Removing the old voting-boundary
guard allowed the old group to certify a later old-epoch continuation as well
as having a certified successor. The model abstracts the one final voting
phase with correct once-per-value-choice signers and assumes the agreement
proof of the old consensus protocol. It does not explore interleaved rounds
or concrete state transfer.

A separate historical-signature check enumerated previously issued authentic
alternate endorsements from up to one correct old signer, subsets of
protected historical keys and possible later compromises of three initially
correct identities. None of the 108 patterns within the original arbitrary
old-signing bound produced a conflicting certificate, nor did any of the 32
patterns with all correct old keys protected. In 94 patterns outside the
bound, enough conflicting old signatures could be assembled. These include
full theft and a partially erased quorum where already issued authentic
alternate evidence from a protected key is combined with new signatures
from unprotected compromised keys. The correct historical endorsement is
modeled as retained from an earlier round without a conflicting committed
certificate; the comparison does not enumerate its full issuance history.
The model assumes perfect historical-key protection when marked protected.

The model is retained as a design artifact for reproduction and challenge.
It explores finite certificate and authority transitions assuming the chosen
old-epoch agreement fragment, abstract authentication and certified-state
verification. It does not implement BFT consensus, cryptography, network
schedules, long-term trust renewal or a full state-transfer protocol. The
conditional proofs above and eventual language correspondence have wider
obligations than this bounded exploration.

## Open questions

- Can configuration-indexed authority and proof dependencies be encoded using
  ordinary Ash resource contracts, including time-bounded trust assumptions?
- What assertion model tracks the origin and validity of historical evidence
  across credential evolution, process recovery and trust expiry?
- Can jointly verified providers express overlapping memberships, migration
  and pipelined reconfiguration without privileged epoch constructs?
- What protocol and storage contracts justify safe retirement of old state and
  signing material while preserving transaction recovery and replay obligations?
- How can a provider declare and justify changing fault assumptions,
  correlated failure boundaries and emergency trust-root changes?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[reconfig]: https://arxiv.org/abs/2005.13499
[lightclient]: https://arxiv.org/abs/2010.07031

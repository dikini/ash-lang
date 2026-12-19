# DN-0099: Mobile adversaries and proactive trust renewal

- ID: `DN-0099`
- Status: exploring
- Related: [DN-0098](DN-0098-byzantine-reconfiguration-and-trust.md),
  [DN-0097](DN-0097-byzantine-agreement-and-replication.md),
  [DN-0096](DN-0096-consensus-and-replicated-state-machines.md),
  [DN-0095](DN-0095-distributed-transactions-under-partial-failure.md),
  [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md)

## Question and scope

Can the resource and effect interpretation of Byzantine reconfiguration in
DN-0098 extend to adversaries that choose compromises adaptively and move
between replicas over time? Can proactive recovery, cryptographic refresh
and trust renewal be derived from exact authority, settlement and certified
handoff, and under which temporal security assumptions?

The reference construction uses a fixed physical replica population with
changing authenticated signing periods and a certified service history. It
allows the adversary to select its targets based on the observed execution,
leave corrupted state and retain copied secrets. It deliberately assumes
bounds over effective compromised identities for an entire signing and
renewal window, a trusted recovery boundary, and secure authentication and
key renewal primitives. It does not attempt agreement under unrestricted
mobile faults within a round, construct proactive cryptography or claim a
specific mobile Byzantine consensus threshold. The discussion of threshold
shares is a separate cryptographic provider comparison. No particular
recovery hardware, key scheme, synchrony bounds or operational deployment
is selected.

The current [qualified-value rules][qual] track permission and retained
support on normal paths, and [effect rows][rows] identify unordered exact
operation requirements. They establish neither erasure nor security after
compromise. DN-0090 derives settlement from conserved obligations and sealed
admission. DN-0095 carries responsibility through crash/recovery. DN-0097
and DN-0098 establish conditional fixed-epoch Byzantine agreement and
certified membership transfer. They require a historical fault bound for
any certificate still used. This note strengthens the temporal interpretation
of those premises. All constructions are informative design results.

## Moving faults and effective authority

An adaptive adversary can choose whom to compromise based on protocol
messages and other observed state. In a monotone adaptive model, compromised
identities remain faulty. A mobile adversary can leave a corrupted machine
and compromise another. A formerly compromised machine may still contain
malicious code, altered lock state or a signing secret known to the adversary.
Its physical release by the attacker establishes no proof of restored
protocol correctness. Mobile Byzantine models differ on whether a cured
process detects its prior corruption and can abstain, or still sends
corrupted messages. See [Mobile Byzantine Agreement in a Trusted World][mobile]
for contrasting model assumptions.

Distinguish three observations over an execution with signing period `e`:

- `B(t)` is the set of replicas actively controlled by the adversary at time
  `t`.
- `U(t)` is the set whose local protocol state remains untrusted, including
  interrupted or incomplete recovery.
- `K_e(t)` is the set of credential identities for which the adversary can
  still authenticate arbitrary statements in domain `e`, including retained
  copies of previously stolen keys.

Let `W_e` be the security window covering all operations capable of producing
relevant endorsements, including recovery/refresh steps and any overlap
with adjacent periods. Define `F_e` as the set of identities that can issue
arbitrary relevant endorsements within that window, including through
untrusted local state, direct control, or compromised credentials. Extend
`F_e` with identities whose credentials can be abused retrospectively as
long as historical evidence for `e` is relied upon. An upper bound can be
constructed by taking unions of the applicable `B`, `U` and `K_e` sets over
those times. Which periods and authorities count depends on the specified
protocol, not simply on wall-clock intervals with disjoint endpoints.

This observation is monotone over the history relevant to the old evidence.
The secret copied by an adversary remains a potential authenticating
capability even if the original holder recovers and deletes its local copy.
The original resource context can record the local destruction. It cannot
consume an untrusted external copy. Nor may a recovery operation retrospectively
remove an identity from `F_e` for an earlier window whose evidence it could
already have invalidated.

## Temporal quorum bound

In the reference construction, require `|F_e| <= f_e`. For two quorums for
the same decision domain and window, the earlier intersection argument gives:

```text
|(Q intersect R) minus F_e| >= 2 q_e - n_e - |F_e|
```

When `n_e = 3 f_e + 1` and `q_e = 2 f_e + 1`, their intersection includes at
least one identity whose relevant voting behavior is correct throughout
the proof's signing domain. This is the property DN-0097's lock-preservation
argument needs. The set observation and the inequality follow from the
existing identity algebra. The temporal fault bound and correct-protocol
behavior supply their security interpretation.

A bound on `|B(t)|` alone is insufficient. For four replicas and quorum three,
an adversary that successively steals three distinct long-lived signing keys
can create a three-member certificate without controlling more than one live
replica at a time. Even with fresh per-round keys, changing faulty identities
between rounds can invalidate DN-0097's correct-lock intersection if those
rounds can decide the same position. An epoch used for this reduction must
cover the whole relevant agreement proof, or a separately proved certified
boundary must transfer its decisions and close the previous voting domain.
Changing the key per round does not by itself establish that boundary.

[Castro and Liskov's proactive recovery][proactive] provides precedent for
bounding compromises over a vulnerability window rather than over the
lifetime of the service. Their protocol introduces additional recovery and
authentication assumptions. The abstract `F_e` bound above is a sufficient
reduction to our previous fixed-fault proof, not a reconstruction of their
algorithm or an optimal threshold for arbitrary mobile adversaries. A
particular implementation must establish which operations belong to its
vulnerability window and how it can maintain the bound. Declaring a refresh
interval, observing a timer, or rotating a key label cannot prove how many
identities were compromised during it.

## Proactive recovery as guarded authority reconstruction

DN-0095 placed crash-surviving obligations in a durable recovery context.
Under Byzantine compromise the durable state held by the failed process may
itself be corrupt. Recovery must distinguish logical service authority,
local execution permission, and credential material.

For replica `i`, use the conceptual lifecycle:

```text
Active(i,e) -> Isolated(i,e) -> Restoring(i,e+1)
           -> Ready(i,e+1) -> Active(i,e+1)
```

A trusted recovery provider coordinates transitions. Correct replicas may
be proactively taken through recovery even without detected compromise,
which avoids treating lack of an observed fault as proof of health. The
following contracts give a sufficient reference discipline:

| Transition | Required semantic evidence |
| --- | --- |
| Isolate and fence | Stop admitted old execution, prevent stale sessions from acquiring current authority, retain unresolved logical work |
| Restore execution | Establish clean code and a trusted recovery environment, including protected credential issuance and appropriate external dependencies |
| Recover state | Verify the certified checkpoint and log suffix, retained obligations and the authorized configuration and position |
| Restore protocol protection | Reconstruct valid voting/locking state or enter a new certified voting domain which makes old positions inaccessible |
| Refresh authentication | Establish fresh credential/share authority through the recovery trust root, retire the old generation under the chosen security semantics |
| Attest readiness | Bind verified code/state, membership, signing period and recovery generation to an appropriate attestation and participation proof |
| Activate | Obtain the certified authority transfer, establish current trust assumptions and admit exactly the new execution role |

A recovered process must not simply restore a snapshot of its pre-crash
linear voting token. It could have signed votes after that snapshot was
made. Reissuing the same signing role from stale locking state can produce
conflicting endorsements. Even a clean process with a fresh process identity
requires either the latest verified protocol protection or a new decision
domain established by DN-0098's certified boundary. The reference profile
chooses that boundary before reissuing voting authority. A more concurrent
repair that rejoins the same active voting domain needs a separate sound
lock reconstruction and anti-rollback proof.

For logical commands already chosen, state transfer verifies the certified
prefix; it also restores request-result records, prepared work and outstanding
resource obligations. Recovering a machine does not settle those obligations
by erasing its local record. On failure partway through repair, the recovery
service retains responsibility, and the replica remains ineligible to vote
or serve under the new authority until it obtains all required evidence.
Retransmitted readiness or activation messages bind an exact recovery
generation and cannot grant a second execution authority.

The same lifecycle can govern API credentials and external resource handles,
provided their receiving providers enforce generation-specific fencing.
Stopping a local process cannot prevent an attacker from using an old copied
external credential unless the receiving service actually rejects it.

Resource composition accounts for independent repairs and their pending work.
For progress, account separately for already faulty responders and otherwise
correct replicas that are temporarily isolated. If `R_e` is the currently
unavailable recovery set, a sufficient count of potential correct responders
is `n_e - |F_e union R_e|`; a quorum requires this count to be at least `q_e`.
This is a sufficient availability condition under communication/progress
premises, not a guarantee that those replicas answer. With four replicas,
one Byzantine and one different correct replica undergoing repair, only two
correct responders remain. The service can safely pause but cannot guarantee
progress of the three-member quorum without cooperation of the Byzantine
replica. Scheduling and recovery capacity require their own contracts.

## Distinct key-evolution security properties

The authority algebra can describe key lifecycle transitions through sealing,
settlement and renewal. The underlying cryptographic properties must be
chosen according to the security objective.

### Forward security and recovery from compromise

A forward-secure signing scheme allows a later key to lose the ability to
produce new statements for an earlier period after effective erasure.
DN-0098 used this property for historical certificates, following
[Byzantine reconfiguration with forward-secure signatures][reconfig]. It
does not generally restore secrecy of future keys after the current key
has been copied; a key evolution computable from the exposed state may also
be computed by the adversary.

For proactive recovery, require a fresh authority-generation mechanism which
actually excludes the old adversary when its post-compromise assumptions are
satisfied. It may use fresh entropy, a protected update service or a
threshold refresh protocol with contributions inaccessible to the adversary.
Its authentication and recovery root must itself withstand the assumed
compromise. A request to rotate authenticated only by the stolen key is
insufficient to establish exclusive control of the new key.

An illustrative independent-key transition establishes:

```text
Sign(i,g) tensor FreshProvision(i,g+1)
    -> Retired(i,g) tensor Sign(i,g+1)
```

This describes the provider's intended authority transition, with a unique
fresh active generation and recoverable retirement obligations. `Retired`
means subsequent current-domain verifiers no longer accept the old credential.
It does not imply that the adversary lost any previously copied secret or
that earlier statements cannot be forged. Those historical guarantees need
forward security before compromise, an adequate historical fault bound or
an independently trusted anchor. A verifier must check the actual key and
generation binding to the certified configuration; a generation number
authenticated using the wrong credential is not proof of fresh authority.
Even honest erasure must cover volatile state, persisted copies, backups and
interrupted updates to the extent required by the cryptographic model.

### Proactive threshold refresh

As a separate comparison, consider a fixed secret `s` shared among `n`
participants using a threshold `t` polynomial over a finite field. In a
sharing generation `g`, let `p_g(0) = s` and `degree(p_g) < t`. Participant
`i` holds the share `p_g(i)` for a fixed distinct nonzero field identity.
A refresh can use a new polynomial `z_g` with `z_g(0) = 0` and degree below
`t`:

```text
p_(g+1) = p_g + z_g
p_(g+1)(0) = p_g(0) + z_g(0) = s
```

The secret is preserved by polynomial addition. The resource interpretation
assigns each generation-specific share a unique local responsibility and
uses exact compatible composition for the refresh contributions and their
settlement. A verified proactive secret-sharing provider must additionally
establish that a suitable hidden random refresh makes the new shares
independent of old leaked shares conditional on the secret, that each
share installed is valid, and that recovery and participants cannot gather
enough shares of a single effective generation. Authenticating and privately
transporting refresh contributions, verifying consistency, erasing obsolete
shares, handling malicious contributions and bounding exposure across the
refresh interval are concrete cryptographic requirements. A maliciously
chosen polynomial or public predictable refresh can invalidate the desired
secrecy even while preserving `s` algebraically.

[Proactive Secret Sharing][pss] provides this comparison, including the
central property of replacing old shares without changing the secret.
With a sound provider, fewer than `t` exposures in each properly renewed
generation can remain insufficient for reconstruction even if the adversary
visits every participant over time. Simply deleting old shares locally does
not delete shares previously acquired by the adversary. If `t` shares were
already compromised within one generation and the long-lived secret was
reconstructed, refreshing its sharing does not repair that exposure. A
new secret and externally authenticated authorization transition would be
needed for a guarantee about that compromised secret's future use.

Using the refreshed shares in a threshold signature protocol needs an
additional cryptographic theorem. Mixed-generation shares must not yield
an unauthorized signature. A threshold verifier using a stable public key
cannot infer the share-refresh generation merely from a valid aggregate
signature unless its scheme and protocol bind the signing context. The
threshold required for secrecy or authentication is separate from the
quorum threshold needed for Byzantine agreement. The latter must still
establish enough correct protocol endorsements for the exact value and
position. The polynomial conservation identity proves neither active-adversary
secrecy nor threshold signing or decision correctness alone.

## Derive a conditional proactive service theorem

Use DN-0098's certified handoff between signing domains. Let each completed
renewal certify its successor domain, authentication configuration and
verified state anchor, with the old domain closed for further service
positions. Preparations, state transfer and key provisioning can occur while
old operations are still governed by the old domain, but no authority for a
successor position exists until activation is valid. All operations capable
of authorizing conflicting decisions must be covered by their respective
window's fault and correct-process assumptions. Isolation and refresh overlap
must not allow an adversary to collect enough still-effective credentials or
mutate the accepted boundary. Old evidence remains sound under the historical
trust premise or anchor model stated below.

Assume for each activated generation:

- A complete effective compromise bound `|F_e| <= f_e` for the whole relevant
  signing domain, including the refresh overlap and any retrospective
  authentication capability relevant to the trusted history.
- Correct participants use the verified DN-0097 signing and locking protocol,
  or an equivalent proved service protocol for their domain.
- Each certified handoff uniquely authorizes its successor, recovers the
  logical state and protects the relevant voting obligations. Old credentials
  cannot authorize successor positions and fresh credentials are not
  effectively compromised beyond the new bound.
- Historical evidence used to validate the chain remains valid under the
  applicable trust model. Recovery and refresh operations obey their durable
  authority, cryptographic and external fencing contracts.

Then, within each generation, the temporal correct-intersection theorem
establishes the same effective fault premise as DN-0097. Its conditional
agreement proof applies under that interpretation. Between generations,
DN-0098's certified boundary supplies a unique next authorization and
preserves the agreed prefix and service state. Induction over activated
generations therefore gives compatible certified histories and invariant
preservation for correct replicas, even when the identities compromised
over the full service lifetime span the entire membership. This is a
conditional reduction for epoch-bounded effective faults, not a general
mobile Byzantine agreement algorithm. In particular, if a mobile adversary
can exploit more than the allowed identities within one signing domain or
corrupt a repair mechanism, the reduction's premises fail.

Progress requires the actual recovery cycle to sustain the security bound,
enough eligible signers to communicate, authenticated provisioning, retention
of certified state and an underlying consensus/refresh protocol with its
own progress theorem. If refresh, erasure or recovery is delayed, the
vulnerability window can lengthen. The old trust guarantee cannot be
extended by assuming the delay is harmless. A provider can refuse further
admissions or require new trust evidence when it cannot justify renewal.
Whether it can guarantee timely successful renewal is a separate problem.

## Renewal of a verifier's trust context

DN-0098 distinguished historical unforgeability from time-bounded trust
roots. Consider a provider holding a verified checkpoint `H`, an authorized
configuration and a security assumption valid over a defined period. Renewal
requires verification of a successor checkpoint through an allowed path
while the predecessor's relevant security premise still holds, or a newly
trusted external anchor. The verifier then acquires a new trust context
whose premise applies to its own checkpoint and period. The previous
checkpoint remains an authenticated fact about the accepted history.

The time-bounded comparison in [A Tendermint Light Client][lightclient]
illustrates this kind of trust renewal. The definition of the trusted period
and the security guarantee for the next validator set are assumptions of
that verifier, not just timestamps appended to a certificate. A new signed
statement cannot extend an expired credential's underlying security bound
by assertion. Revalidating the same expired certificate provides no new
trust evidence. A valid continuation verified before expiry is useful only
if the new context's own trust assumptions hold. If they cannot be justified,
renewal can remain pending or require an independent trusted anchor. An
external recovery of trust after a violation can change the trust root, but
preserving one history across that change requires a separate continuity
proof. It cannot retroactively make conflicting certificates from a compromised
window sound.

The algebra expresses this through dependence on a particular verified
anchor and security period, a trust-result contract for a fresh anchor, and
settlement of obsolete verification responsibilities. It cannot infer an
adversary's actual corruption rate, prove trusted time, or establish protected
hardware or a new key's secrecy from a type annotation.

## Effect interpretation across security windows

A library might expose operations for fencing, isolation, state verification,
credential provisioning, share refresh, readiness, activation and trust
renewal. Exact effect instances identify the corresponding service. Resource
contracts index signing authority, verification keys, checkpoint, epoch and
recovery generation. A handler can translate operations to storage,
cryptography, attestation, network or time providers while preserving
identity and authenticating their results.

Three distinct responsibilities must remain expressible in their
interpretation:

- Logical ownership and recovery obligations are conserved even when a
  compromised replica is removed or its local incarnation disappears.
- Usable local signing rights and verifier admission scope evolve with a
  certified epoch boundary, and physical keys require an independent
  cryptographic lifecycle proof.
- Facts about exposure and the historical origin of evidence are constrained
  by the adversarial execution model. The monotone observation of possible
  prior compromise is not a consumable linear token or a resettable counter.

Consequently a resourceful computation can specify that it requires a
particular authenticated and unexpired trust context, and returns a fresh
context only through a verified operation. It cannot give a recovered
process new authority simply by reconstructing an ordinary wrapper or
catching an error in a handler. Each new verification claim needs the
appropriate proof source, just as a transaction needs a durable decision and
an atomic access needs a synchronization event. Trust depends on both verified
code and the environment's actual security assumptions.

## Verification boundary

| Property | Algebraic basis | External or provider interpretation |
| --- | --- | --- |
| Temporal correct intersection | Union of effective compromised identities and exact signer cardinality | A bound covering the entire vulnerability/signing window |
| Quarantine and recovery | Stateful resource authority and retained completion | Trusted isolation, restoration, anti-rollback and external fencing |
| Unique active incarnation | Indexed identity and sealed handback | Recoverable activation and credential admission enforcement |
| Historical signature safety | Retired signing authority and retained verification evidence | Forward security, erasure and historical compromise bounds or trusted anchor |
| Proactive secret preservation | Compose generation-indexed shares and zero-secret refresh | Verifiable/private refresh, secrecy and correct cryptographic protocol |
| Post-compromise future authority | Certified fresh provisioning and old-generation retirement | Fresh secret material and trusted recovery channel/root |
| Agreement across mobile compromises | Temporal quorum proof and certified succession | Effective per-window security and correct-process correspondence |
| Trust renewal | Anchored evidence and explicit period dependencies | Current valid premise, trusted time or another adequate trust anchor |
| Availability during repair | Exact outstanding/unavailable identity accounting | Recovery scheduling, bounded exposure and communication progress |

The resource/effect algebra gives a structural interpretation of proactive
recovery and trust evolution. The conditional safety argument composes
fixed-domain Byzantine agreement with certified transfer and temporal fault
accounting. The security premises require an adversarial semantics of
credential extraction, erasure, trusted recovery and temporal verification.
Ash's present resource and effect judgments do not establish those premises.

## Reproducible bounded evidence

The retained experiment is
[consensus-experiment/proactive_model.py](consensus-experiment/proactive_model.py).
It compares static credentials, per-generation credential renewal, old-key
retention and an adversary that visits distinct replicas. It checks temporal
quorum conditions, guarded recovery and availability accounting, and a
finite-field example of independent polynomial share refresh under an
idealized leakage model. The comparison criteria are no conflicting quorum
from only the allowed arbitrary signers, detection of accumulated credential
exposure when the window bound fails, no new voting authority before guarded
recovery, and secrecy of the toy share model under the specified observations.

Run from the repository root:

```text
python3 docs/design/consensus-experiment/proactive_model.py
```

The exposure comparison enumerated 125 schedules across three periods with
one compromised identity (or none) per period among four replicas. With
static credentials, 96 schedules allowed the accumulated exposed identities
to occupy an entire intersection of two majorities; 24 allowed an adversary
to authenticate a quorum by itself. Independent fresh credentials under
separate signing domains and effective retirement maintained a correct
intersection in every modeled period. If old credentials remained accessible
in backups, 96 schedules instead lost the historical intersection property
and 24 permitted a forged quorum in a historical domain. These are credential
exposure and quorum-geometry checks, not executions of a signing or agreement
protocol. The model enumerates all finite target schedules under that budget
without modeling an adversary's observations or cryptographic computations.

The recovery abstraction explored 12 reachable states and 26 transitions,
including interruption and retry of repair. Its unique active state required
all modeled restoration, certified-state, fencing, fresh-key and boundary
evidence. Weakening activation to require only restored code admitted a
counterexample after isolation and code restoration, before the other
premises held. Availability accounting over 80 combinations of fault and
repair sets found 13 admitting a wholly correct eligible quorum, assuming
all those replicas can respond.

The finite-field check used threshold three over the field of five elements,
with one observed share at a different participant position in each of
three generations. For every one of the 125 possible observation vectors,
unchanged sharing uniquely revealed the secret, whereas independently
uniform refresh coefficients left all five secrets equally possible. All
3,125 polynomial/zero-constant-refresh pairs preserved the constant term
and the share update equations. A known-refresh negative control recovered
the original secret by normalizing the observations to the original
sharing. This is a toy information-theoretic calculation under ideal private,
independently random refresh, with a passive share observer. It does not
model malicious dealers, verifiable refresh, real secret destruction or
threshold signatures.

The model is retained as a design artifact for reproduction and critique. It
assumes the particular cryptographic leakage/erasure and recovery guards it
explores. It does not establish concrete proactive cryptography, secure
recovery or consensus safety under arbitrary mobile adversaries, and is not
product or language implementation.

## Open questions

- Can Ash's existing indexed contracts express a trust context which has
  temporal and adversarial assumptions, with explicit introduction, renewal
  and expiration evidence?
- What execution model distinguishes observed local faults, actual adversary
  control, retained keys and residual corrupted state?
- Which recovery and cryptographic provider primitives must form the trusted
  boundary, and what proof justifies fresh authority after compromise?
- How do proactive refresh, state transfer, voting-domain boundaries and
  long-lived resource obligations compose when renewal may fail partway?
- What progress and timing assumptions are sufficient to maintain the effective
  security window without introducing unverified trust in a timer or detector?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[mobile]: https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/html/LIPIcs.OPODIS.2025.7/LIPIcs.OPODIS.2025.7.html
[proactive]: https://people.eecs.berkeley.edu/~kubitron/cs194-24/hand-outs/castro-byzantine.pdf
[pss]: https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF
[reconfig]: https://arxiv.org/abs/2005.13499
[lightclient]: https://arxiv.org/abs/2010.07031

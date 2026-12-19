# DN-0092: Weak memory and resource composition

- ID: `DN-0092`
- Status: exploring
- Related: [DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md),
  [DN-0090](DN-0090-borrowing-through-resource-algebra.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0051](DN-0051-userspace-concurrency-and-scheduling.md)

## Question and scope

Can the resource and effect composition developed in the preceding notes
express memory ordering, visibility and happens-before? What must a memory
model supply for those derivations to justify concurrent access and recovery?

This is an informative derivation for a candidate release/acquire fragment
with ordinary payload accesses and atomic synchronization metadata. It uses
C++-style event relations as a comparison model. Ash has yet to select a
concurrent memory model. Fences, sequentially consistent atomics, compiler
and hardware correspondence, and general concurrent payload mutation remain
outside this derivation.

The current [qualified-value rules][qual] track permission and retained
lexical support. The current [effect-row rules][rows] use unordered,
idempotent sets of exact effect instances. Those rows track operation
requirements, without recording ordering, multiplicity, or actual execution.
[DN-0032](DN-0032-algebra-of-scoped-resource-composition.md) derives conditional
sequencing of resource-indexed computations and provider interpretation.
[DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md) anticipates
visibility as a premise of supported access and cross-actor handoff.
[DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md) preserves the
outstanding resource count over abstract synchronized commits. We retain
these accounting and sequencing results and add evidence about concrete
executions.

## Event composition

Represent one candidate execution by events with fresh identities, actor,
location, operation kind and memory order. Its relations include:

| Relation | Interpretation |
| --- | --- |
| `sb` | Sequenced-before within an actor |
| `rf` | A write supplies the value observed by a read |
| `mo` | Modification order for each atomic location |
| `sw` | Synchronizes-with, as established by the memory model |
| `hb` | Happens-before |

For this fragment, `hb = (sb union sw)+`, the transitive closure of the
combined relation. A direct release write synchronizes with an acquire
read that actually reads from it. The comparison model also allows an
acquire to synchronize through a release sequence. `rf` and `mo` alone
supply no general cross-actor happens-before edge. The memory model
constrains all these relations, including coherence and admissible reads.
See the C++ draft's [atomic ordering][atomics] and [race rules][races].

Two compatible fragments of an execution can combine their event sets and
authenticated edge sets. For just their happens-before summaries `H` and
`J`, define `H join J = (H union J)+` when the accumulated relation is
acyclic and represents the same execution. This join is associative,
commutative and idempotent on jointly compatible summaries, with the empty
relation as identity. Transitive closure of the union establishes the same
reachable pairs regardless of grouping. Adding an authenticated connection
between fragments and closing again can derive new cross-fragment facts.
The partial join rejects inconsistent event identities and cyclic orderings.
Acyclicity alone is insufficient to establish memory-model consistency.

This is a new observation of executions, analogous to the additive count of
resource obligations in DN-0090. It can coexist with Ash's ordered resource
product. The join describes evidence of ordering. In particular, it does
not imply that resource composition commutes, that two computations can run
in parallel, or that effects can be reordered.

Consider the indistinguishable effect rows of two executions in which a
reader performs an acquire load of a flag. In one execution the load reads
from the publishing release. In the other it reads an earlier write with
the same numerical value. The row and ordinary result type can be identical
while the synchronization edge differs. Even identifying the exact effect
instance and describing a release followed by an acquire cannot establish
which write was observed. The interpreter must justify that event relation.

## Visibility as evidence attached to access

Consider an initialized scalar `x`, its initialization event `i` and its
exclusive permission `P(x)`. In the sharing interval the provider holds
`P(x)` in escrow and issues read provisions with exact settlement obligations
as in DN-0090. A provision supports an actor's read only when the actor can
establish both a live access right and the required visibility relationship
from `i` to the actual read event.

One possible semantic interpretation associates an actor-local view `V_a`
with the events in the happens-before past of its current point. A verified
release publication records its preceding view and the associated resource
transfer. A matching acquire incorporates the published view into its own.
At a later local point each inherited event precedes that point by
transitivity. The identity of a view is tied to the execution, actor and
point. An arbitrary copy of a view from a different actor is not evidence
that the receiving actor has acquired it.

For authenticated event assertions, combination is idempotent. Exact owning
obligations remain linear. Sharing an assertion about a release event cannot
duplicate the permission that was sent through it. A provider must establish
that imported conclusions apply at the receiver's current point. This
separates proof knowledge from authority and from actual synchronization.
A view is a candidate semantic proof component, not a proposal for a value
representation or a complete operational viewfront semantics.

In resource-indexed computation notation from DN-0032, an operation can have
a specification of the following shape:

```text
publish : Comp(D with ticket, D with ticket in transit; Receipt; Publish)
claim   : Comp(D with pending receipt, D with ticket and acquired view;
               ReadView; Claim)
```

This notation abstracts over actor contexts and the shared provider invariant.
A receipt identifies a publication and its designated ownership transfer.
The claim contract requires a successful corresponding acquire and can fail
or wait otherwise. The ticket is transferred once. The receiver's new
visibility facts follow from the provider's memory interpretation. These
are semantic contracts under exploration, not existing Ash signatures.

Sequential composition carries the resulting visibility facts into subsequent
operations through actor-local sequencing. In a concurrent composition,
communication establishes cross-actor edges. Effect handling can translate
these operations to a mutex, channel, or atomic release/acquire protocol if
the translation preserves access, ordering and completion contracts. Handling
an effect removes an operation requirement from a row under the current row
rules. It does not erase the concrete synchronization event from a proof.

The relevant precedent is [Relaxed Separation Logic][rsl], which ties
ownership transfer to release/acquire synchronization, and [Strong Logic for
Weak Memory][gps], which reasons about acquiring published views. These
results support exploring the above interpretation. They do not establish
soundness of Ash's proposed provider contracts.

## Publication derivation

For one shared provision, the following graph is sufficient in the selected
fragment, with `p` the release publication, `q` the matching acquire claim,
and `r` the ordinary read:

```text
i --sb--> p --sw--> q --sb--> r
```

Transitivity derives `i hb r`. With backing protection, no competing
payload write, and the comparison model's ordinary-access rules, the read
is safe and observes the initialized payload. Both the exact ticket and
the event relationship are required. If the publication or claim is relaxed
and no alternative synchronization exists, the path is incomplete. An
ordinary payload access in another thread may then race with initialization.
If the payload is itself atomic, a stale observation may instead be admitted.

A successful count increment alone cannot publish initialized data. A
relaxed increment can still be adequate when the increment is made under a
separate already acquired access right and the resulting handle is later
transported through a verified publication mechanism.

## Completion and recovery derivation

Let `r_i` denote an actual read covered by ticket `i`, `s_i` its settlement
commit, `c` the recovery commit, and `w` a resumed exclusive access that may
modify or reclaim the backing. The proof target is `r_i hb w` for every
admitted read. The count proves that the set of unsettled tickets is empty.
It remains to show that recovery inherits the ordering of all the completed
accesses, including those performed by child actors.

A sufficient reference protocol uses one atomic metadata location encoding
installation state, gate, count and the recovery claim. The following
premises deliberately make the ordering proof simple:

- Every successful metadata mutation after installation is an acquire-release
  atomic read-modify-write on that location, including issuance, sealing,
  settlement, and recovery. Each reads its immediate predecessor in the
  location's modification order. The initial operation is released before
  the first acquiring mutation, or is covered by initialization handoff.
- Settlement is sequenced after the actual access ends, or follows a
  separately established synchronization path from every such access.
- Recovery successfully claims the unique withheld authority only from the
  sealed zero state and its subsequent incompatible accesses are sequenced
  after recovery or reached through a verified handoff.

The first premise provides a synchronizes-with edge between every adjacent
pair of successful mutations. Hence, for any settlement `s_i` preceding
recovery `c` in modification order, `s_i hb c`. The invariant and atomic
updates of DN-0091 establish that every admitted ticket has such a settlement
before recovery. Transitivity now supplies:

```text
r_i --hb--> s_i --hb--> c --hb--> w
```

This is a separate argument from count conservation. It derives ordering
for every completed access, including those whose settlements were separated
by gate or issuance updates. It establishes absence of races between the
sharing phase and resumed exclusive access in the stated payload fragment,
provided all other accesses are governed by the same protection. Multiple
readers need no order between their ordinary read events.

The reference protocol is sufficient, conditional on its premises. It is
not a claim that every atomic update requires acquire-release strength. In
a particular memory model, the definition of release sequences and fence
rules may derive the same ordering with weaker instructions. For instance,
under the cited C++ rule, intervening relaxed RMWs on the same contiguous
release sequence can carry the synchronization relationship from an earlier
release to a final acquire. A relaxed settlement itself contributes no
release of its preceding read. Any weakening needs a fresh proof of all the
required paths. Metadata bounds, identity reuse, failure of a conditional
update, and machine-level correspondence remain provider proof obligations.

## Recursive completion

DN-0091's nested read-activity accounting can use the same interpretation.
For each subordinate actual access, local drainage must contribute a
happens-before path from that access to its parent's upstream settlement.
If every parent recovery acquires the necessary child completion evidence
and publishes its own settlement, transitivity supplies the required path
through a finite hierarchy to root recovery. Local accounting alone cannot
establish this path. Structured joins may supply equivalent evidence if their
specified semantics orders child completion before parent execution.

This allows the same abstract resource protocol to be implemented with
synchronization at different levels. Resource identities track which uses
must be covered. Event relations establish that the chosen implementation
actually covers them. The combination is also needed for reclamation, where
a lifetime-ending operation conflicts with access to the same storage.
[RustBelt Meets Relaxed Memory][rustbelt] develops synchronized ghost state
for this problem and reports a race discovered in a reference-counted Rust
library. Its evidence motivates retaining both accounting and synchronization
in the provider proof.

## Derivation boundary and verification

| Existing structure | Derived use under the stated premises |
| --- | --- |
| Exact resource identities and compatible composition | Identify all access and settlement obligations, preserve their distribution and counts |
| Scope and retained support | Record backing dependencies throughout admission and settlement |
| Sequential bind and provider contracts | Carry postconditions and local order to subsequent computation |
| Exact effect instances and handlers | Name and interpret synchronization operations |
| Authenticated event evidence with transitive join | Compose local and cross-actor ordering facts supplied by the interpretation |

The last row is a candidate semantic observation of executions. It is not
yet present in the language's authority or effect-row judgment. A memory
model must establish the admissibility of execution graphs, value visibility,
atomicity and the sources of cross-actor synchronization. In particular,
a generic effect-row union cannot implement happens-before composition, and
an ordinary source-level law about counter arithmetic cannot prove a memory
ordering guarantee. Any provider equation used for program transformation
must preserve the claimed observable behavior in its chosen memory model.

For a concrete provider, the proof chain is therefore the correspondence
between concrete atomic or communication operations and resource transitions,
the preservation of accounting, and the derivation of the ordering paths
required at each ordinary access. The ordinary-access rules then establish
race freedom and visibility for the selected fragment. Source-level laws and
contracts can express the obligations once their assertions have a sound
interpretation. Ash's present law checker supplies no weak-memory theorem.

A temporary bounded graph check enumerated 24,576 settlement graphs, over
all permutations of three settlements and one intervening metadata update,
followed by recovery. Each of the five mutations had independently varied
acquire and release bits. Under the assumed contiguous RMW release-sequence
rule, all 1,536 graphs with complete paths had release on every settlement
and acquire on recovery. All other graphs lacked at least one path. The
all-acquire-release profile satisfied the target in every permutation.
The check also tested grouping, commutativity and idempotence of the evidence
join on these graphs, and eight publication cases varying release, acquire
and matching read identity. Only the matching release/acquire publication
case established the initialization path.

This check tests consequences of assumed relations, including some graphs
whose metadata operation order would be rejected by the resource protocol.
It neither enumerates valid executions of a complete weak-memory model nor
proves a code generator correct. The checker was temporary.

[DN-0093](DN-0093-concurrent-mutation-and-memory-coherence.md) extends the
derivation to concurrent ordinary and atomic mutation, including data-race
freedom and per-location coherence.

## Open questions

- What execution model supplies the event identities, admissibility and
  synchronization judgments for Ash providers and their foreign interfaces?
- Can ordinary indexed evidence express actor-local visibility assertions
  without extending the source effect algebra?
- Which synchronization guarantees belong to generic task and channel
  completion contracts, and which to atomic-memory-specific providers?
- What observational equivalence justifies compiler transformations across
  synchronization operations, and how do target memory models refine it?
- Can provider contracts hide concrete memory orders while still allowing
  independently verified reuse and composition of providers?

[qual]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[atomics]: https://eel.is/c++draft/atomics.order
[races]: https://eel.is/c++draft/intro.races
[rsl]: https://people.mpi-sws.org/~viktor/rsl/
[gps]: https://plv.mpi-sws.org/igps/ECOOP17/html/
[rustbelt]: https://plv.mpi-sws.org/rustbelt/rbrlx/

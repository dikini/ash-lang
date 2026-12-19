# DN-0075: Resource Guarantees from Use Cases

- ID: `DN-0075`
- Status: exploring
- Related: [DN-0031](DN-0031-resource-composition-concept-map.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0063](DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [DN-0073][refinements], [DN-0074][laws]

## Question

Which guarantees should Ash provide when programs use memory, files,
network endpoints, and UI registrations, and what is the smallest
shared set of checks that can establish them?

## Context

Current Ash has [exact effect rows][rows], [interface-backed handlers][effects],
[qualified values and lexical authority][authority], and
[managed construction][managed]. Qualified values track use permission
and retained lexical support. Callable state contracts can require live
authority and describe its transition on normal return. Current
[foreign declarations][foreign] have a bounded synchronous boundary and
rely on external behavior premises.

[DN-0063][interfaces] explores defining scoped resources through
ordinary types and interfaces. [DN-0055][ownership] explores authority,
ownership, and lifecycle algebras. Both supply candidate mechanisms.
Earlier region and worker experiments supply evidence about specific
ownership and settlement rules. The [trajectory][retired] records
which product mechanisms were retired. This study starts from the
client guarantees and compares what each mechanism would establish.

The 26 November 2026 exploratory memo
`ash_algebraic_indices_program_construction.md` suggests several models
for usage grades and state transitions. Its distinction between
reversible group indices and ordered consumption bounds is relevant.
A resource protocol needs a model of actual use and completion before
an index operation or law can describe it.

[Rattle's manual proof guide](https://github.com/anthropics/rattle/blob/main/rattle/docs/BY_HAND.md)
provides a useful comparison for the memory case. Its verified slice read
requires a numeric bound, a sharing assertion, and live-loan evidence.
The validity of a view and correctness of the returned element are separate
proof obligations. Rattle's
[contract reference](https://github.com/anthropics/rattle/blob/main/rattle/compiler/proving/statements/README.md)
also distinguishes owned resources, functional postconditions, I/O observations,
and restrictions on operations. Its lock contracts account for obligations
when a thread acquires and releases a lock, and require a proof of the
corresponding settlement. Compare these with Ash's exact rows, retained
support, and normal-return phase contracts when testing the file, network,
and UI cases. See
[DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md#rattle-as-an-ownership-and-access-protocol-comparison).

## Constraints

- Track the subject of a guarantee, including its resource identity,
  view, or observed state. Keep authorization to use it, retained support,
  and responsibility for completion distinct. An operation that retains
  access must preserve its dependencies through that use.
- Give each operation a contract for admitted success, failure, and
  ownership disposition. State who owns pending work when control returns
  early or transfers. Any eventual progress or retry guarantee needs
  additional protocol and runtime premises.
- Identify who establishes each promise. The compiler can check Ash
  calls, scope, and consumption. Libraries can implement and check
  transitions. The OS, peer, or UI framework can supply explicitly
  named external premises and runtime observations.
- Test the contracts through opaque calls and stored callbacks. A closed
  effect row accounts for operation requirements. Closure captures and
  completion obligations need their own evidence when they affect safety.

## Candidate directions

### Start from the client guarantees

**Memory.** Compare a read from an immutable collection, a read through
a temporary view, and an access through a mutable view after resize.
A checked integer refinement can prove the index is in bounds for a
particular snapshot. A view also needs a claim that its backing remains
valid throughout access. The mutable case must establish which aliases
can change the length, invalidate the view, or exercise conflicting
access. Use a copied slice as a comparison for the view.

**Files.** Compare read-only access, a short read into a supplied buffer,
and close reporting an error. Check access mode and bounds on the
request, then relate the actual byte count to the request and to the
initialized portion of the buffer. Track ownership disposition
separately from the returned close status. File durability is a
separate host or library contract. [DN-0039][files] records the relevant
file cases and host distinctions.

**Network.** Compare sending copied bytes with sending bytes borrowed
until local completion. For a split endpoint, check that sealing the
send side prevents further sends and identify the receive activity
which may continue. Track when each provider releases a queued send's
backing. Local acceptance, local completion, and peer acknowledgement
are different observations. Use the [pinned worker evidence][worker]
only for the modeled transport and settlement cases.

**UI.** Compare a widget event registration with a queued callback that
captures a view. Define what deregistration does to new dispatch and
what happens to callbacks already queued or running. Test cancelling
those callbacks, draining them, and retaining the view until they
finish. If invoking or destroying the widget requires a particular
dispatcher, its contract must establish that requirement at the use.
[DN-0010][identities] and [DN-0012][hooks] provide candidate distinctions
between withdrawal, draining, and final release.

### Compare how Ash could express the guarantees

Use current effects, nominal access types, lexical support, and
normal-return state contracts as a baseline. Try an ordinary interface
or library encoding for each example. Where it cannot expose an
essential guarantee to a caller, name the exact fact needed and compare
an opaque witness, a structural rule, and a relational contract where
applicable.

[DN-0073][refinements] could supply a collection bound, an initialized
byte count, or a fact relating a request to its reply. [DN-0074][laws]
could supply checked protocol invariants and composition laws, such as
preservation of the seal across subsequent transitions. The four cases
should determine which of these mechanisms is needed. Evidence of
numeric bounds, a proof of legal transitions, and permission to perform
a transition answer different obligations.

Compare using qualified handles and ordinary effects, adding a general
support or protocol judgment for a recurring gap, and introducing a
dedicated resource abstraction. The dedicated abstraction earns its
cost if it expresses and checks a shared obligation that the other
models cannot express clearly. Leave resource-specific policies with
their providers when the common checks can use the declared contract.

## Evidence and experiments

For each case, write a producer contract and client code that uses it
across an opaque boundary. Show where the fact originates, which calls
may invalidate it, what completion event settles each obligation, and
which runtime or external evidence the contract uses.

- **Memory:** Accept a justified window, and reject an out-of-bounds
  access and a view invalidated by resize or release.
- **Files:** Exercise short reads and two close outcomes with different
  ownership dispositions. Reject a use or retry after the owner is
  consumed and an assumption that an uninitialized suffix was filled.
- **Network:** Accept a send whose loan remains valid until local
  completion. Reject send after sealing, early reuse of borrowed backing,
  and use of local completion as evidence of peer receipt.
- **UI:** Accept a callback that finishes before view release or is
  proven cancelled. Reject teardown which leaves a queued callback
  able to use the released view.

Start the comparisons with small models for the file, transport, and
UI scheduler outcomes. Use a real host only to validate the external
premises a candidate requires. Compare expressibility, how much code a
client must inspect, which errors can be caught statically, and which
runtime checks remain. Retain the contracts, counterexamples, and
host correspondence as design evidence. Discard prototype machinery
unless a later proposal selects it.

## Open questions

- Which operations share a useful notion of completion, and which
  need provider-specific names and evidence?
- How should evidence about a current state survive aliasing, unknown
  calls, handler substitution, or suspension?
- Which guarantees are compositional with lexical scopes and where
  must Ash express transferred authority or support?
- What policy should an Ash contract promise on abortive control,
  terminal failure, and cancellation?

[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[effects]: ../../spec/static-semantics.md#local-interface-backed-requests-and-handlers
[authority]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[managed]: ../../spec/dynamic-semantics.md#managed-construction
[foreign]: ../../spec/static-semantics.md#source-foreign-declarations
[retired]: ../trajectory.md#retired-and-superseded-work
[interfaces]: DN-0063-resources-through-typed-capabilities-and-handlers.md
[ownership]: DN-0055-algebra-of-regions-lifetimes-and-ownership.md
[files]: DN-0039-files-and-filesystem-resources.md
[worker]: DN-0058-pinned-worker-host-and-channel.md#proof-and-verification-obligations
[identities]: DN-0010-identities-and-resource-lifetimes.md#separate-withdrawal-from-destruction
[hooks]: DN-0012-coeffects-and-hooks.md#treat-registration-as-a-resource
[refinements]: DN-0073-refinement-types-and-local-entailment.md
[laws]: DN-0074-algebraic-indices-laws-and-program-calculation.md

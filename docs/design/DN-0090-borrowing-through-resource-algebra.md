# DN-0090: Borrowing through the resource algebra

- ID: `DN-0090`
- Status: exploring
- Related: [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0035](DN-0035-region-memory-management-and-verified-providers.md),
  [DN-0075](DN-0075-resource-guarantees-from-use-cases.md),
  [DN-0089](DN-0089-rattle-resource-semantics-and-verification.md)

> This note derives a bounded candidate borrowing protocol within DN-0055's
> resource algebra. It is an informative mathematical comparison. It defines
> no current Ash semantics, accepts no architecture, and authorizes no product
> implementation.

## Question

Can the existing distinctions between placement, storage ownership, polarity
ownership, grants, usage, lifetime and completion express ordinary Rattle-like
ownership and borrowing? Which properties are consequences of the existing
algebra, which require an access-protocol invariant, and which require further
language or verification theory?

## Context

[DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md) supplies a
candidate shared state with protocol-specific refinements. Its definitions
include `Own(o, r)`, `place(x) = r`, `OwnPolarity_S(a, x, p)`, required
use and validity bounds, mode sets `R` and `RW`, time-indexed access grants,
and an ordered context of ownership obligations. Its access comparison
already calls for an additional compatibility and loan-accounting relation.

Current Ash's [usage permissions][usage] and [lexical authority][authority]
are relevant checking mechanisms. General borrowing and source-controlled
memory remain unimplemented. Current lexical Scope binds a name and tracks
normal-return authority transitions. It does not by itself establish exclusive
access to a region of memory or infer when loans cease to be usable.

Rattle's [manual proofs][rattle-borrows] establish reading and mutation
through separately managed access assertions and lifetime evidence. Its
[language reference][rattle-reference] describes ordinary owners, shared and
mutable references, and a path-sensitive borrow checker. This investigation
models the common sequential, unmediated initialized-memory case. Rattle's
whole program logic, unsafe pointer operations, interior mutability, and
concurrency demand further cases.

## Constraints

- Start with one initialized scalar object `x` at a fixed placement in region
  `r`. The object and its region have established fresh identities. The
  representation stays fixed during each loan.
- Accesses occur sequentially and operate on the whole scalar. A read produces
  an independent scalar. A write replaces it with another valid scalar.
- Start with a single active read/write authority and a separate storage owner.
  The provider must justify the initial authority and allocation.
- Scope and loan lifetimes bound admission across calls. Explicit loan return
  is the first comparison. Automatic early loan ending and abnormal completion
  would require additional evidence.

## Derivation using scoped resource composition

The grant tree below is one way to account for simultaneous live grants. Before
selecting that representation, compare an encoding with ordinary resource
contexts and a nested scope. The question is whether delegation and permission
recovery are structural consequences of transferring the existing authority into
an interpretation and returning it through the interpretation's completion.

### Exclusive access as a transferred context

Let `P(x)` be the one nonduplicable permission authorizing read and write of
`x`, justified by the provider. The identity `x` denotes the same object and
provenance throughout these operations. The storage owner and its backing
protection can remain separate in the ambient frame `D`.

For a computation that takes and returns the permission, DN-0032's ordinary
indexed sequencing gives the following composition (using its schematic
`Comp` notation):

```text
body : Comp(D tensor P(x), D tensor P(x); Y; E)
with_exclusive(body) : Comp(D tensor P(x), D tensor P(x); Y; E)
```

The body receives the existing permission once. The caller's continuation
receives its successor. While the permission is held by the body, that
continuation cannot make a competing use of it. If each operation uses and
returns the same authenticated permission, repeated operations require only
linear state succession. There is no separate grant identity in this case.
This is the linear threading comparison already explored in
[DN-0038](DN-0038-resource-properties-and-mutable-variable-usage.md).

This explains exclusive handback for a computation that explicitly returns
its current authority. The proof uses the existing context transfer, linear
use and sequencing laws. Exclusivity still depends on the provider having
issued a single permission and on all access to the relevant footprint being
mediated by it. A linear field in a type establishes neither premise by itself.

### Conceal the permission in a scoped interpretation

For implicit scoped handback, use DN-0032's provision and composition roles.
Transfer `P(x)` to an interpretation for a fresh Scope `S`. Its private state
holds the permission and returns its successor as part of completion. Supply
the body a fresh scope-dependent access value `View(S, x, M)` for the
selected mode `M` and exact operations of that interpretation. This is a
schematic resource contract, parameterized here only to explain the model.

Write `Held(S, P(x), M)` for the single private completion obligation. The
following composition uses a fresh `S` throughout and keeps the ambient frame
unchanged.

```text
establish(S, M)
  : Comp(D tensor P(x), D tensor Held(S, P(x), M); View(S, x, M); E_open)

body(view)
  : Comp(D tensor Held(S, P(x), M), D tensor Held(S, P(x), M); Y; E_body)

complete(S)
  : Comp(D tensor Held(S, P(x), M), D tensor P(x); Unit; E_close)
```

The body uses the public operations of the interpretation. The private
obligation is retained by the interpretation and inaccessible as a caller
permission. `Held` denotes an obligation in a context, not a proposed
language kind. The completion transition consumes this obligation and returns
the current `P(x)`. In particular, closing `S` does not reopen an outer Scope:
its original phase remains live, and its temporarily unavailable permission
becomes available again as an ordinary returned resource value.

Ordinary indexed bind composes the three transitions with the body's value
carried through completion. Discharging the exact scoped operation
requirements, and ensuring that `Y` and other retained evidence do not depend
on `S`, yields a computation over the original resource context. External
opening, body and completion effects remain in the composed contract. The
use of a fresh name and the scoped no-escape premise ensure that completing
the scope can retire all its public access. These correspond to current
Ash's qualified-value support and normal-return Scope rules.

The crucial provider obligation is a conservation and representation law.
Establishment consumes the caller's authority, retains it privately, and
exposes only the selected operations. Completion returns the same resource
identity and a valid current representation. When the body mutates the
resource, the restored permission refers to its updated contents. Indexed
sequencing ensures that the context connects; the provider supplies the
transition correctness. The common algebra cannot prove that arbitrary
establishment and completion are inverse operations, or that removing an
arbitrary resource scope is observationally equivalent to never opening it.

The bounded current compiler does not provide generic source allocation or
memory-access authorities. Its Scope construction initially establishes only
an unissued name; becoming live requires an admitted acquisition contract.
Its generic value parameters also have restricted expressiveness for linear
actuals. The displayed contracts are a derivation in the existing design
algebra, not a claim that this general provider is currently expressible as a
single Ash library function. A particular admitted provider could establish a
monomorphic instance through explicit contracts. No new proof of native memory
safety follows from the composition.

### Shared access as a scoped read interpretation

Choose `M = R`. The interpretation exposes reusable access values with support
`S`, so the usual unrestricted usage and retained-support rules permit copies.
The original `P(x)` remains inaccessible in the private interpretation;
therefore every access within the group is read-only. The lender may read by
using the same scoped access interface while the read group is active. The
interpretation can supply multiple identical access values without duplicating
`P(x)` or its completion obligation.

All access in the group depends on `S`; after checked completion no use of
such an access value remains valid. The scope may close while an unrestricted
handle still exists but has no subsequent admitted use. The provider then
returns `P(x)`. This construction has one completion obligation regardless of
how many shared handles are copied. The group can represent any finite number
of readers within one common scope; it conservatively keeps write authority
unavailable until the group ends.

Choose `M = RW` for exclusive access. The interpretation supplies a restricted
unique access value and mediates operations under the held permission. An
ordinary linear or affine value alone is not proof of uniqueness: the provider
must refuse additional incompatible views and alternate access routes. If the
access is linear, explicit return of its successor is one way to establish
settlement. An affine public view requires its separate private completion
obligation to remain accounted for when the view is omitted.

Reborrowing can nest the same construction. Consuming the currently usable
permission or view into the inner interpretation temporarily removes it from
the outer client context. Returning it at inner completion restores precisely
that outer authority; the original resource remains protected throughout.
Mode restriction and the lifetime meet supply the bounds on new views. A
shared view cannot provide write authority to the nested interpretation. A
mutable view can supply a read-only interpretation and recover its previous
mode at that interpretation's completion.

### When a separate accounting relation becomes necessary

In the well-bracketed model the grant tree is recoverable from the open
resource provisions and their input authorities. Nesting and the origin of
the transferred permission establish the parent relation. At entry, an
exclusive provision removes the usable parent permission and supplies a
restricted child view. A read provision restricts the available operations
and may represent the entire sharing group by one node. At exit, consuming
the provision's obligation restores the prior permission. Ordinary accesses
and handle copies preserve this abstract state. Induction over these nested
establishment, access and completion transitions yields the corresponding
exclusion and restoration cases from the tree model. In this restricted
comparison a second runtime tree would duplicate information already carried
by the provisions. The encoding of a sharing group as one node is a coarser
accounting than the tree of independently returnable shared grants.

This correspondence is conditional on the access interface and its
establishment/completion laws. Two nested lexical scopes could provision
unrelated resources, or the inner scope could restrict access to the outer
object. The lexical ancestry alone cannot distinguish the cases. The scope's
resource contract identifies the originating permission and its footprint.
This is capability provenance, a concern already present in the common
resource algebra.

Consider independently retained shared views, with lifetimes `L_B` and `L_C`
that overlap but can end in either order. The original owner must regain
write access only after the final relevant use has settled. One common read
scope can implement a conservative bound on both extents. Recovering write
access at the actual last settlement requires the context to establish the
conjunction of the independent obligations' completion. A scoped group may
use ordinary restricted settlement tokens and a provider-defined join, or a
checker may infer a common closing point from proved lifetime facts. The
existing context product provides a way to combine those obligations; it
contains no general law permitting a single authority to be split, or
recovering it after an arbitrary subset of obligations closes.

Similarly, returning a borrowed view across its originating call is possible
when the scope is supplied by the caller and survives the call, subject to
retained support and completion ownership. A scope introduced and closed
inside the called body cannot itself escape. Reconstructing suitable scopes
from arbitrary path-sensitive uses calls for an inference and elaboration
judgment. A separate static loan relation may be a useful representation of
that evidence, especially where access extents overlap independently. It need
not be a new source-level notion if the elaborated scopes and resource
contexts faithfully carry the relevant evidence.

### Independently ending shared scopes

Consider two shared access provisions for the same object with extents
`L_A` and `L_B`. They overlap, and either may finish first. In particular,
`open A < open B < close A < close B` is admissible in the intended protocol.
The two scopes are peers in the access contract, even if their fresh names
are lexically nested. Each depends directly on the common backing and
retains no support, evidence, operation requirement or pending completion
that needs the other scope. This independence is a premise to establish;
sharing placement alone cannot establish it.

The lifetime model from DN-0055 bounds each scope separately:

```text
L_A <= valid(x)
L_B <= valid(x)
L_A union L_B <= valid(x) <= region_lifetime(r) <= backing_protection(r)
```

The last inequality chain follows from set inclusion. Neither loan extent
needs to contain the other. The backing and underlying permission must also
remain available until the authority-recovery operation has completed.

#### Factor the shared provision into independent obligations

Transfer the original linear `P(x)` into a common provider and withhold it
until both subordinate provisions have settled. The provider issues separately
identified read-provision rights. A client cannot obtain an additional right
by copying a read view. Each right is authorized only for this object,
provider installation and designated slot; the provider may offer read-only
operations while keeping write authority private.

For a finite family known at establishment, reserve one linear obligation
per provision. A reserved obligation may issue one fresh scope or be settled
without opening a scope if the corresponding provision is never needed.
Use `H` for the common provider's withheld authority, `Ready_i` for a reserved
right, `Live_i` for its open settlement obligation, and `Done_i` for the
completion witness. The slots are identified by their originating provider
and reservation identities. Each `Live_i` is associated with its own fresh
Scope `S_i`.

For two provisions in a fixed ordered context the initial transition is:

```text
establish : P(x) -> H tensor Ready_A tensor Ready_B
```

This specialized provider operation establishes a conservation boundary. The
common algebra supplies the context product and tracking of restricted values.
The provider contract supplies justified issuance of both read-provision
rights while the sole `P(x)` remains inaccessible in `H`. This does not split
`P(x)` into two independently usable write permissions.

The subordinate transitions and authority recovery have these schematic
contracts. Effects and unchanged backing support are omitted from this
notation; individual operations must supply those parts of the contract.

```text
open_i  : Comp(Ready_i, Live_i; ReadView_i; E_open_i)
close_i : Comp(Live_i, Done_i; Unit; E_close_i)
skip_i  : Comp(Ready_i, Done_i; Unit; {})
finish  : Comp(H tensor Done_A tensor Done_B, P(x); Unit; E_finish)
```

These are local context transitions, lifted into the corresponding fixed slot
of the full context. All actual backing dependencies and effects must be
included in their contracts. The abstract `skip_i` is pure. `open_i`
establishes the scope's live phase.
`ReadView_i` has reusable use and retained support on `S_i` and actual backing.
`close_i` consumes the authenticated live obligation, discharges its required
completion, and changes only `S_i` to `Closed`. It requires that no further
admitted uses or held operations need `S_i`. `skip_i` is possible only before
any access was established, so it leaves its scope unissued. `Done_i` records
settlement for the designated provider slot, whether by close or skip. It
carries no retained dependency on a retired scope. `finish` consumes the
withheld permission's unique completion obligation and all matching settlement
witnesses, returning the same authenticated `P(x)` in its current state.

An equivalent finite encoding uses an ordinary linear completion closure
capturing the original permission:

```text
complete_AB : (Done_A tensor Done_B) -o P(x)
```

This is the completion behavior of `H`. A caller cannot unpack the privately
captured permission or invoke the closure with only one witness. The two
witnesses must authenticate distinct slots of this specific installation.
When both become available the closure consumes them and returns its captured
permission. Individual settlement witnesses can have outer provider or batch
identity and fixed ordinary slot types; they need not carry the closed child
Scope as retained support. The construction is a metatheoretic contract.
Authenticating these transitions in a future memory provider, and expressing
the precise identities and phase consequences through current source
signatures, are separate obligations.

#### Composition permits independent completion

Let the resource context after establishment be
`D tensor H tensor A tensor B`, with `A` and `B` the ordered slots. DN-0032's
context lifting allows a transition in one slot with the other slot framed and
unchanged when the provider establishes the frame property. Both scopes can
be live at the same time. The following two sequences then reach the same
resource context by performing the close transitions in either order:

```text
H tensor Live_A tensor Live_B
    -> H tensor Done_A tensor Live_B
    -> H tensor Done_A tensor Done_B
    -> P(x)

H tensor Live_A tensor Live_B
    -> H tensor Live_A tensor Done_B
    -> H tensor Done_A tensor Done_B
    -> P(x)
```

The order of slots is fixed throughout. No general exchange law for ordered
resource contexts is required. The phase context independently records the
change in each scope. In the first sequence, closing `S_A` leaves `S_B` live
and its read operations remain admitted. In the second, the converse holds.
The common authority remains withheld in both intermediate contexts.

The two close schedules establish the same final authority facts. They need
not be observationally equivalent computations: for example, logging each
close gives a different event sequence. The frame premise guarantees
preservation of the sibling's authority and its admitted uses. Commutation of
actual operations would require the stronger observation and interference
premises discussed in DN-0032. In the bounded read-only scalar comparison,
no close changes the shared contents and each close modifies its own slot and
Scope phase only. That supplies the abstract frame argument for the access
facts; concrete provider operations still require a correspondence argument.

The difference from a reborrow is essential. If `ReadView_B` has retained
support on `S_A` rather than directly on the common backing, then ending
`S_A` while `B` requires it violates the independence premise. A nested loan
with that dependency cannot independently outlive its parent. Detaching a
view from a parent would require a separately justified provision whose
actual authority and support were established before the parent ended.

#### Preservation and authority recovery

For a fixed family `I` of reservation identities use one context slot per
member of `I`. While `H` is outstanding, every slot is exactly one of
`Ready`, `Live`, or `Done`. Each `Ready` slot can establish its live scope
once, `Live` can settle once, and `Ready` can also settle by skipping. Only
`Live` yields public read access. `H` is the only holder of `P(x)` during this
phase. The private provider keeps the backing valid until recovery. The
operation `finish` is authorized only when every slot is `Done`.

Initial establishment satisfies this invariant by its provider contract.
Opening replaces one `Ready` slot with `Live` and changes no other slot.
Closing retires one `Live` slot, after its required uses and operations end.
Skipping retires a `Ready` slot that never issued any view. All three
transitions retain `H`. Ordinary view reads and copies preserve all slots.
Consequently induction on a finite sequence of these operations preserves
the invariant. If any slot is `Live`, at least one read scope remains usable
subject to its validity and no write permission is obtainable. If a slot is
`Ready`, future read issuance is still reserved. Recovery may consume `H`
only when all rights to issue or use these views have been settled. Then no
read view from this family can be used or established again, so returning the
original permission preserves ordinary read/write exclusion. Linearity of
`H` and of the slot witnesses excludes repeated recovery.

For a family of fixed size, no changing global set of loans or reference
counter is necessary in this abstract encoding. The ordered context itself
accounts for the independent obligations, and the captured completion
closure specifies which witnesses establish recovery. This result is
conditional on exact issuance, phase transitions, authenticated witnesses,
view support, and sibling frame preservation. It establishes recovery for
the specified provider protocol, rather than a universal rule that finishing
any two resource scopes restores an arbitrary owner.

#### Crossing usable extents under lexical names

Fresh Scope names in current Ash are lexically delimited, but their live
phases can end earlier through explicit checked close. The schedule with
crossing extents can therefore be described with `S_B` lexically nested in
`S_A`'s name scope and a common backing Scope outside both names:

```text
scope S_A
  open A
  scope S_B
    open B
    close A
    read B
    close B
    finish common provision
```

This is a schematic schedule, not executable Ash syntax. The current
[qualified-value and lexical-authority rules][authority] distinguish closing
an activation from leaving its lexical name scope. `S_A` is closed while
its lexical name is still present. Neither `B`'s access nor the held frames
may depend on `S_A`. Admitted acquisition and close contracts are needed
to realize each transition, and the bounded current checker imposes exact
apartness and result-support requirements. A witness depending on a closed
scope would not meet the assumed completion contract. This explains why the
semantic construction can reuse lexical binding with early close without
asserting that a complete memory provider works in today's compiler.

If the client needs write access immediately after the final live view ends,
any still-reserved unissued rights must first be consumed or otherwise ruled
out. A fixed-size group can issue all rights initially, or settle unused
reservations explicitly. The source elaborator may place `finish` at a proved
program point after all required settlements. Choosing that point through
control-flow analysis is distinct from the composition law.

For overlapping mutable access to the same scalar, the exclusivity condition
still rejects the conflicting grant. Independent mutable scopes for disjoint
footprints could use the same context composition, provided the provider
establishes a sound decomposition of the original authority into those
footprints and the recombination law. This requires the projection and layout
model beyond the one-object comparison. Independent scope ending supplies no
permission to ignore footprint conflicts.

#### Dynamically many or independently extended provisions

For a family that is built incrementally, a related candidate is a single
linear state value `H(U)` with an outstanding set `U` of exact reservation
identities. It holds the original permission while the set is nonempty or
while issuance remains available. Establishment issues a fresh identity and
adds it to `U`; settlement consumes the matching right, removes its identity,
and returns the new state. Recovery consumes the state when `U` is empty and
ends the issuance capability. A provider can equivalently own this accounting
and supply authenticated completion results. The set describes protocol state,
not a required new source kind or a particular runtime representation.

In the finite family model, `U` can be derived as the set of slots in
`Ready` or `Live`. The proof that empty `U` coincides with every slot being
`Done` follows immediately from the slot invariant. This connects the direct
context representation and aggregate accounting without counting copied
read handles. Dynamic identities, indefinite retention, opaque transfer and
concurrent settlement may require the explicit provider state or a more
expressive static evidence representation. The common algebra describes how
such a context transforms, but does not choose an inference algorithm,
existential representation, synchronization discipline or progress policy.

A temporary exhaustive check of four finite slots enumerated all 81 reachable
withheld-authority phase vectors and the recovered state. Across 325 transitions,
including optional unopened-reservation settlement, each subordinate transition
preserved the other slots and only the all-settled context enabled recovery.
All 54 pairs of simultaneously enabled closes reached the same phase vector in
either order. This finite check covers only the ordered context and phase
protocol described here, with unique issuance and witness authentication as
premises. It does not evaluate scope support, memory validity or effects. No
prototype is retained.

Thus the finite crossing-scope case can use existing resource composition
with independent completion obligations. The additional semantic contract is
that the provider withholds the original permission until every issued or
reserved access has settled. Scope nesting does not impose that join law by
itself. There is still no demonstrated need for a primitive loan type or a
universal loan ledger. A ledger is one possible accounting implementation
when a family of independently settling obligations cannot be enumerated or
tracked statically.

### Derive dynamic accounting from the resource context

The finite family used fixed ordered slots and a completion closure requiring
all their witnesses. Here the number of provisions is determined during
execution, their lifetimes can overlap, and their settlement order is
arbitrary. The question is whether dynamic accounting can be derived from
the existing partial context product and typed state transitions without
requiring a new loan-specific context operation.

The comparison remains sequential and read-only over one initialized
footprint. It admits arbitrarily many successful issues over a finite
execution, with no static bound on the number of simultaneously outstanding
provisions. The group's common backing is protected until recovery.
Individual views depend on that backing and their own provision lifetimes.
Independence requires that none relies on another provision's lifetime.

#### An additive measure of ownership obligations

Let `b` identify a particular sharing-provider installation, and let `T(b, i)`
be the unique unsettled obligation of its provision `i`. The provider
establishes each obligation with fresh identity, an origin in `b`, and a
valid read interpretation. The obligation may move between holders or be
retained in a closure under the ordinary resource-use rules. Copying an
access value does not duplicate its obligation. If acquisition is staged,
a reserved right to issue access is also counted until it settles.

For an admissible context `D`, define `U_b(D)` as the set of exact unsettled
identities of this group in the complete resource context. Complete here
includes obligations held by clients, providers and suspended computations.
Define `n_b(D)` as their cardinality. The uniqueness premise in the existing
compatible context product ensures that two composable contexts never contain
the same obligation as two separate owners. Thus for compatible `D` and `E`:

```text
U_b(I) = empty
U_b(D tensor E) = U_b(D) union U_b(E)
U_b(D) intersect U_b(E) = empty

n_b(I) = 0
n_b(D tensor E) = n_b(D) + n_b(E)
```

The last equation follows by cardinality of disjoint union. Equivalently,
measure each occurrence of an unsettled `T(b, i)` as one and all unrelated
context entries as zero. Compatible concatenation sums those contributions.
This defines an additive measure from the ordered partial context product to
natural numbers. It imposes neither a commutative context product nor an
exchange law on execution. The number forgets identity and order; it is an
observation of the resource context.

One fresh obligation therefore adds one, settlement of an existing obligation
removes one, and transferring an obligation across context boundaries conserves
the measure of the complete context. These equations already follow from
DN-0055's ownership-context product and DN-0032's restricted resource
composition once the provider establishes and settles genuine obligations.
No law of addition authorizes issuing or settling an obligation by itself.

#### Dynamic issuance and the recovery gate

The provider retains a single linear `H_b` containing the withheld original
permission `P(x)`. There is also one authority `Issue_b` permitting fresh
read provisions to be established. This authority is consumed when further
root issuance is sealed. Sealing is a provider protocol transition; existing
live views remain valid. The underlying Scope need not close at sealing.

Using the common algebra's `Comp` notation, the following are local schematic
context transformations, subject to the appropriate identity, support and
phase premises. Read access is reusable and therefore remains separate from
the restricted ownership context. The ambient backing owner and other
resources are framed; actual operation effects belong to each contract.

```text
issue_i  : Comp(Issue_b, Issue_b tensor T(b, i); ReadView(b, i); E_issue)
settle_i : Comp(T(b, i), I; Unit; E_settle)
seal     : Comp(Issue_b, I; Unit; E_seal)
recover  : Comp(H_b, P(x); Unit; E_recover)
```

Here issue is mediated by the provider that holds `H_b`. Its proof preserves
the authority and establishes the fresh provision's correct backing and
interpretation. Settlement consumes the matching obligation and ends its
scope only when all required uses and dependent completion have finished.
Sealing stops new root issues, with no change to outstanding obligations.
Recovery additionally requires the absence of `Issue_b` and `U_b(D) = empty`
in the whole relevant context. It consumes `H_b` exactly once. Merely
receiving a context fragment containing no unsettled obligations cannot prove
the premise about the entire group. This is the dynamic join contract.

The issue operation may be separated into reservation, publication and
settlement. Reservation contributes one; making that reservation live changes
no count; cancelling an unused reservation or settling its live access removes
one. The minimal transition uses issue and publication together. Failed issue
must establish whether an obligation was created. Failure cannot lose a
created obligation or fabricate an additional usable view. Sealing can stop
new reservations while previously reserved issuance rights remain accounted
for until publication and settlement or cancellation.

Write `open` and `sealed` for the availability of the issuing authority. The
following equations describe the aggregate transitions:

| Transition | Premise | Change to the outstanding measure |
| --- | --- | --- |
| Establish group | Original permission is consumed into `H_b` | `n = 0`, issue authority present |
| Issue | Root issuance is open and `i` is fresh | `n -> n + 1` |
| Move or copy access | Valid transfer or reusable view, respectively | `n -> n` |
| Settle | Exact outstanding obligation is consumed after completion | `n -> n - 1` |
| Seal | Unique issuing authority is consumed | `n -> n`, issuing authority absent |
| Recover | Issuance sealed, `n = 0`, and unique `H_b` present | Return `P(x)` and retire the group |

Subtraction in the settlement row is justified by removal of one actual
entry. It is not unrestricted subtraction from the natural-number algebra.
While the group's issue authority is live, an empty count says only that
there are no current outstanding provisions. It cannot authorize recovery,
because the group may issue another view. If the owner decides to reacquire
write authority immediately at an empty count, sealing and recovery can be
composed into one provider transition that consumes both issuing and held
authority. A later sharing group must have a fresh installation identity.

#### Delegated dynamic issuance

An optional protocol refinement lets an existing live borrower establish
further read provisions directly under the same group. It supplies an
explicit operation that consumes and returns its current settlement right
while establishing a fresh one. For example:

```text
fork_i,j : Comp(T(b, i), T(b, i) tensor T(b, j); ReadView(b, j); E_fork)
```

This is a provider-approved delegation transition. It must justify the new
view's origin, backing and independent settlement right. The new view may depend
on `i`'s lifetime, in which case `i` cannot settle while that view still
requires it. To admit independently ending provisions, the provider has to
establish the new view directly under the common backing, with its own
independent support and completion obligation. The shared access permission
of a copied handle alone does not establish such a delegation right.

The same additive measure gives `fork` a delta of `+1`. A profile may forbid
forking after sealing, or may allow already authorized outstanding rights
to fork. In the latter profile, a sealed group with an empty outstanding
context still cannot issue anything: the fork premise requires an existing
obligation, and root issuance has been consumed. Thus sealed emptiness is a
stable recovery condition in both profiles. There is no requirement that
root sealing terminates a group of live borrowers, or that those borrowers
will eventually stop creating descendants. Those are progress questions.

#### Conservation and recovery for arbitrary finite executions

For this protocol establish the following invariant:

- Before recovery, `H_b` is the sole holder of the original permission.
- Root issuance is authorized exactly when the unique issue authority exists.
- Every still-admitted provision or reserved access right has exactly one
  outstanding obligation. Every usable view belongs to such a live provision.
- `U_b(D)` and its measure account for the complete relevant context,
  including withheld or transferred obligations. Backing remains protected
  until recovery and any earlier required completion.
- A recovered installation can neither issue nor settle another obligation.

The establishment contract satisfies it with an empty context of tickets.
Issue and authorized fork each add a fresh ticket and preserve `H_b`. Actual
transfer and capture preserve the identity contributed by a ticket, and view
copy leaves that contribution unchanged. Settlement consumes an existing
matching ticket and retires its dependent access after the stipulated uses
end. Sealing consumes the issuing authority and changes no ticket. Recovery
requires sealed emptiness, which by the invariant implies that no view can
still access the object, and consumes the only remaining held authority.
These cases establish preservation by induction on arbitrary finite sequences
of admitted transitions. The argument does not depend on a fixed upper bound
on outstanding tickets or on their ordering in contexts.

If a stored counter `c_b` is chosen as implementation state, initialize it
to zero and prove the correspondence `c_b = n_b(D)` after each transition.
The additive equations above supply the update values. Since `n_b(D)` is
nonnegative and finite at every finite prefix, `c_b = 0` then proves emptiness
of the outstanding group under the representation invariant. The root issue
state and retained `H_b` must still be checked for recovery. A finite-width
counter would require a representability premise or checked failure before
publishing a new right; an arithmetic wrap would invalidate correspondence.

This derives the count from the resource algebra. The ledger of exact
identities can remain proof or verification state if clients supply authentic
linear tickets and every transition is checked. A concrete provider may use
an explicit set, a counter, or another verified representation. A count alone
is not an adequate authorization test: equally sized contexts can contain
different identities. If a client settles a stale or unrelated ticket when
`c_b > 0`, decrementing it would incorrectly reduce the measure. An open
resource type, arbitrary foreign code or an unchecked runtime must address
such forgery or duplicate settlement through its own verification or checks.
Copies of the reusable data view also must not decrement the count at drop;
settlement corresponds to the distinct obligation and its actual completion.

A temporary exhaustive check used a monotonically increasing fresh-identity
source, a ghost set of outstanding tickets, and a separately updated natural
counter. With at most six total successful issuances over an execution, it
reached 261 states in each profile, examining 839 transitions for root-only
issuance and 1,097 when delegated fork was enabled. The check confirmed
counter/set correspondence, recovery only at sealed emptiness, and stability
of sealed emptiness in all reached states. It abstracts the authentic ticket
and settlement premises as admission rules and omits actual data, scope
support, storage and concurrent behavior. The induction argument above does
not depend on the bound of this check. No prototype is retained.

#### Dynamic scopes, captured obligations, and current Ash

This derivation uses the existing general resource context transformation
rather than a distinct loan ledger in the semantics. It relies on the
common algebra's compatibility, restricted-use and frame premises. Several
checking and implementation questions remain for Ash:

- In current source, a fresh lexical Scope cannot be exported from its own
  name scope. If arbitrary numbers of introduced scopes are to remain live
  across returns, iterations or independently scheduled activations, the
  language needs a suitable general representation of retained generative
  identities and their authority. Caller-supplied scopes or nested captures
  may cover some cases. A shared long-lived backing Scope with per-provision
  tokens would require a different precise revocation proof. A runtime
  counter does not resolve any of these source typing questions.
- Closure capture and ordinary movement of a restricted ticket must preserve
  its contribution to the whole accounting context. Tracking just the
  executing thread, visible bindings or a provider's local context would
  miss transferred or dormant obligations. The provider may maintain a
  count with an authenticated global invariant, while static checking can
  use a context with obligations held by their actual owners.
- Concurrent issue, settle, seal and recover transitions require a verified
  shared-state protocol and a suitable linearization or other memory-model
  proof. The sequential conservation law specifies the accounting relation;
  it does not establish atomicity, freedom from ABA effects after identity
  reuse, fairness, or eventual completion. Closure abandonment and resource
  exhaustion likewise require explicit disposition of unresolved obligations.
  [DN-0091](DN-0091-concurrent-borrowing-and-synchronization.md) develops that
  concurrent comparison and separates synchronized commits from memory-order
  and lifetime correspondence.

The result extends the existing composition algebra to dynamic cardinality
for this shared-read protocol. The new provider-specific rule concerns
withholding, issuing and recovering authority, and its accounting can be
represented by the derived natural-number measure. General memory semantics
and verification of the provider's operational implementation remain open.

### Counterexamples to an unconditional derivation

- A live outer Scope and a fresh live inner Scope can both expose write
  operations on the same address. Nesting and phase checks alone do not
  establish that the outer permission is unavailable or that the provider
  mediated all access.
- An unrestricted view may have a support dependency on its provider and
  remain usable while another recipient releases a copied handle. Returning
  one handle does not close the group or prove that remaining access is inert.
- An early completion operation may observe resource contents, fail, or have
  effects. Scope freshness and the context identity law do not justify moving
  this completion across unrelated computation.

The necessary additions are protocol-specific authority conservation,
operation compatibility, and settlement rules, plus any general checking
needed to establish their premises. For the well-bracketed comparison these
can be written using existing resource roles and the scope and composition
algebra. More expressive source borrowing would require additional analysis
and possibly more general context evidence. No independent loan calculus is
established as necessary at this point.

## Candidate protocol

### Owners, grants and obligations

Let the storage owner be `O`, and let `A` own both read and write polarities of
`x`. They may be the same actor. The starting state uses the existing facts
and bounds from DN-0055.

```text
place(x) = r
Own_S(O, r)
OwnPolarity_S(A, x, R)
OwnPolarity_S(A, x, W)
required_use(x) <= valid(x) <= region_lifetime(r)
region_lifetime(r) <= backing_protection(r)
```

The last two inequalities constrain usable time and protection. The ownership
scheme establishes the first three facts. This separation permits `A` to lend
access without moving `x`, giving away its underlying polarities, or
transferring responsibility for `r`.

Model the root grant `g0` as the provider-established access authority of `A`.
A grant `g` has its holder, object identity, permitted mode `M(g)`, and lifetime
`L(g)`. Every loan creates a fresh child grant `h` with a parent `g`, preserving
both the object identity and the underlying polarity provenance.

```text
M(g0) = RW
M(h) in {R, RW}
M(h) <= M(g)
L(h) <= L(g)
L(g0) <= valid(x)
```

Here mode inclusion and lifetime inclusion are the existing orders. Every
child retains a unique settlement obligation identifying its parent. A
set of active child loans is additional protocol state. Copying an authorized
shared access value yields another reference to its grant identity. It creates
neither a fresh loan nor another settlement obligation. A grant's entry may
remain while some of its access is suspended.

Use a finite rooted tree of live grant identities. Every child has its parent
live and is a shared child (`R`) or an exclusive child (`RW`). A node has any
number of shared children, or exactly one exclusive child, or no children.
The root and exclusive children have nonduplicable access authority; a shared
loan can have multiple aliases. Each loan's settlement obligation remains
unique independently of handle usage.

The tree is a proposed representation of this protocol's ownership context.
It is additional to the common algebra. A shared lender can have more than
one child, so an ordered context alone does not determine the grant relation.

### Derive usable access from the loan state

Define the offered operation set at a live grant by its active immediate
children:

```text
Effective_S(g) =
    none                   if g has an exclusive child
    M(g) intersect R        if g has one or more shared children
    M(g)                   otherwise
```

An access also needs a valid holder or alias of `g`, a position in `L(g)`,
active backing, and the required initialized representation. The operation
must belong to `Effective_S(g)`. This is a specialization of the time-indexed
grant relation of DN-0055. It distinguishes authority retained by an owner
from authority usable at a particular event. An owner that shared access can
still read. An owner that delegated exclusive access cannot directly read or
write the scalar until the loan returns.

For this candidate, ordinary unmediated access is compatible when grant
identities are equal with one authorized holder, or their effective operations
are both in `R`. Shared aliases count as different usable handles but all have
at most `R` authority. The model admits no simultaneous executions of raw
operations. The absence of conflicting usable grants is an alias-authority
property even in a sequential setting.

### Typed transitions

A context records the live grant tree and its unique settlement obligations.
Access, delegation and return transform this context by DN-0032's composition
of compatible state transitions. The following table specifies the additional
rules necessary for this protocol. Resulting grants and obligations in a
predicate describe model state, with no commitment to surface syntax or a
runtime ledger.

| Operation | Premises | State change |
| --- | --- | --- |
| Share `g` | Read belongs to `Effective_S(g)`; child lifetime is admissible | Create fresh `R` child and its return obligation; any prior write at `g` becomes unavailable |
| Lend mutable `g` | Write belongs to `Effective_S(g)`; child lifetime is admissible | Create fresh `RW` child and its return obligation; suspend `g` |
| Reborrow | Same rules applied to a live child, with the nested lifetime bound | Original parent relationship and all older obligations remain |
| Read `g` | Authorised handle, effective read, valid initialized object | Observe current scalar; preserve context |
| Write `g` | Authorised unique handle, effective write, valid initialized object | Replace scalar; preserve context |
| Move handle | Handle usage admits transfer; receiver is eligible for the remaining lifetime | Change the applicable holder, invalidate transferred restricted handle at source; preserve grant and loan identity |
| Copy shared handle | Shared grant is live and valid for the additional use | Issue another access value to the same grant; preserve authority and return obligation |
| Return loan `h` | No live child of `h`; all required uses of its access values complete; return authority present | Remove `h`, consume its unique return obligation, recompute its parent's offered operations |
| Release region `r` | Storage release authority; all loans settled and no remaining required use or completion depending on the region | Retire the root grant and consume release authority according to the region's reclamation contract |

A return can consume a deliberately scoped settlement owner after all loan
handles cease to have admitted use. An affine access value can be omitted
without settling the separate obligation. The requirement that aliases no longer
have admitted use must be established by the enclosing scope or a future
liveness/dependency judgment. The table does not assume that syntactically
omitting one variable proves the premise.

Root-authority transfer is a different operation from moving a restricted loan
handle. One conservative profile permits moving the root authority to another
actor once its children have returned. It preserves placement and transfers
polarity ownership through a justified rule. Moving an inline object or
transferring its individually allocated or collective storage requires the
representation and storage ownership scheme's own transition. A root-authority
move alone promises neither relocation nor a physical copy.

### Derive lifetime containment and exclusion

For a chain `g0`, `g1`, ..., `gn`, each child lifetime is included in its
parent's. The existing lifetime order yields

```text
L(gn) <= ... <= L(g1) <= L(g0) <= valid(x)
      <= region_lifetime(r) <= backing_protection(r)
```

Thus any allowed access through a grant must lie within the established
usable lifetime and region protection, provided the actual dependencies and
all continuing obligations are respected. This is a containment theorem from
the common algebra and the proposed loan premises. It does not compute when
a loan ends or establish the premises for arbitrary source programs.

**Exclusion.** Suppose `g` can write. The effective-mode rule implies it is
an `RW` node with no children. Its ancestors must all have `RW` mode, because
no `R` node can lend write authority. Every edge on the path from the root to
`g` is therefore an exclusive-child edge. Such an ancestor has neither an
additional child nor usable access of its own. There are no other branches
along that path. Hence no distinct grant can have effective read or write
permission while `g` can write. Nonduplicable handle authority prevents a
second usable exclusive handle to that same grant.

**Preservation.** Creating a shared child is allowed only from an active
reader, so its parent cannot already have an exclusive child. Creating an
exclusive child requires active write, hence a childless `RW` parent. Both
rules preserve the allowed tree shape and mode inclusion. Returning a leaf
removes exactly one existing obligation and preserves the remaining tree.
Every other operation preserves the tree. By induction on a finite sequence of
these transitions, a well-formed initial tree preserves the shape invariant
and the exclusion property. Lifetime validity additionally requires each
transition's stated premises.

**Restoration.** After a mutable child returns, the parent has no children, so
the next effective mode equals its original mode. After return of a shared
child, `R` remains the maximum available mode if another shared child remains.
When the final shared child returns, restoration again yields `M(g)`.
Restoring access is justified by the remaining parent grant and settlement of
the last restriction, rather than by constructing an unrelated write token.

These are mathematical derivations for the bounded protocol. They establish
neither correspondence with the entire Rattle borrow checker nor the safety
of its raw memory semantics or Ash's future implementation.

### Worked executions

For the shared case, start at a root `A` with mode `RW`. Successive loans `B`
and `C` have mode `R`. The following table shows effective modes, with `-`
meaning no live grant. `none` denotes an existing grant whose access is frozen.

| Transition | A | B | C |
| --- | --- | --- | --- |
| Initial | RW | - | - |
| Share A to B | R | R | - |
| Share A to C | R | R | R |
| Return B | R | - | R |
| Return C | RW | - | - |

For the exclusive case, the parent is frozen during the child's loan. A mutable
child can itself lend mutable access.

| Transition | A | B | C |
| --- | --- | --- | --- |
| Initial | RW | - | - |
| Lend A to B | none | RW | - |
| Lend B to C | none | none | RW |
| C writes 7 | none | none | RW |
| Return C | none | RW | - |
| Return B | RW | - | - |

The `Own` fact, placement, and original polarity provenance remain fixed in
both examples. In the second example `A` regains access to the scalar with
value 7. A further example lends shared access from mutable `B` to `C`. `A`
stays frozen, `B` becomes read-only, and `B` regains write authority on return
of `C`. Releasing `A`'s region with outstanding `B` or `C` uses fails the
reclamation premise in all cases.

### Fractional permissions are a possible refinement

The loan tree supplies the needed shared/exclusive exclusion without counting
rational shares. Rattle's proof logic also reasons about fractional permission
when opening memory assertions, as described in its [manual proof guide][rattle-borrows].
A separate refinement can attach a nonnegative rational share `q(g)` to each
live node, partition the parent share on delegation, and conserve the total
for this one location:

```text
sum(q(g) for live g) = 1
read requires q(g) > 0 and R <= Effective_S(g)
write requires q(g) = 1 and W <= Effective_S(g)
```

Here `q(g)` is the residual share at `g`, excluding shares at its descendants.
Shared deletion returns precisely the residual share from a settled leaf to
its parent. Exclusive delegation transfers the whole available share, and
shared delegation splits a positive parent share into positive parts. A shared
handle copy refers to the same grant and therefore does not allocate another
fraction. Opening individual aliases concurrently would require additional
partitioning rules. A shared-only grant remains read-only even if it recovers
a complete numerical share. Consequently the numeric share is insufficient to
establish operation mode or correct origin of restoration by itself.

Conservation follows by addition for the split, transfer, and recombination
operations. Full share implies the absence of other positive shares, providing
an additional route to access exclusion. This comparison suggests that a
fractional separation algebra is useful for compositional proofs, while a
core grant tree may suffice for the simple sequential surface restrictions.
Neither representation is selected for general Ash resource accounting.

### Mutable models and deferred observations

Rattle's `&mut` specifications refer to the initial contents and the eventual
contents after a loan is relinquished. The latter can become known after a
function returns. For a loan identity `h` in this candidate, define `initial(h)`
as the scalar at creation and `final(h)` as the scalar at settlement. A settled
child's last contents pass back through the same shared object. A function
that returns `h` may therefore leave a conditional obligation on its future
settlement.

For example, `final(h) = initial(h) + 1` is established if the protocol and all
permitted uses until settlement guarantee that relation. A write during the
loan alone proves the scalar's value at that event. A subsequent permitted
write can change it. Attaching the assertion to function return instead of
loan return would therefore be unsound for a returned mutable view.

The candidate can identify the settlement event using its unique obligation,
but the common algebra's lifetime bounds and mode relations do not establish
functional identities about the final contents. Ash would need a way to
transport and discharge these deferred proof obligations through calls,
retained values, and control transfer. Explicit handback gives a natural first
comparison; implicit future-value reasoning analogous to Rattle's is richer.
Termination or eventual return remains a separate property.

## Evidence and gaps

An exhaustive temporary Python check of the abstract grant tree enumerated
all reachable unordered tree shapes with at most six live grants, starting from
one `RW` root. It explored 69 shapes and 261 share, lend and leaf-return
transition instances, including instances with equivalent targets. All reached
states satisfied mode inclusion, the child restriction and writer exclusion.
All leaf returns restored the mode required by the remaining children. The
enumeration abstracts identities by tree position and omits lifetimes, aliases,
values, holders and storage. It checks consistency of the tree and effective-mode
rules only. The finite check and the mathematical argument are independent of
Ash or Rattle compiler execution. No prototype is retained.

### What follows from the existing algebra

| Existing concept | Consequence under stated premises |
| --- | --- |
| Separate placement and ownership | Delegated access may preserve storage owner and location |
| Lifetime order and dependency intersection | A nested loan's admitted use is bounded by the ancestor authority and backing |
| Separate polarity, mode and grant | An owner can retain polarity ownership while temporarily losing usable access |
| Usage permissions | A restricted access or settlement value cannot be duplicated through ordinary well-typed use |
| Compatible context composition | Successive admitted loan transitions can be composed and regrouped without changing their order |
| Reclamation constraint | A region cannot be reclaimed while an admitted loan or dependent completion needs its backing |

These conclusions are structural equalities, conditional implications, or
constraints the existing design explicitly states. The algebra is exploratory,
so they supply neither a general checked Ash borrow system nor an implemented
storage contract.

### What is added by the protocol, and what remains open

| Question | Bounded protocol result | Remaining gap |
| --- | --- | --- |
| Exclusivity and handback | Proved by tree shape and effective modes, given justified issuance and return | General ownership-context splitting, overlapping footprints and independently mediated access |
| Shared copies | Several handles can retain one grant identity | Check all retained aliases and early loan endings through opaque calls, aggregates and closures |
| Lifetime inference | Transitive bound for explicitly related loan extents | Infer path-sensitive, potentially nonlexical loan extents across branches, calls and loops |
| Moves and reborrows | Distinct modeled transformations of grants and their holders | Concrete movable and pinned places, field projection, payload ownership, and source elaboration |
| Region release | Reclamation premise forbids reclaiming backing still needed by live loans | Provider proof of address validity, allocation identity, representation and correct reclamation |
| `Drop` and linear completion | Separate access permission from responsibility for settlement | Resource-specific destruction and cleanup rules, including failure, cancellation, and omitted affine values |
| Functional correctness | Define initial and final observations by creation and settlement events | Proof logic for stateful and deferred contracts, abstract models, and proof transport |
| Interior mutation and threads | Outside unmediated sequential profile | Invariants, atomicity, memory visibility and synchronization contracts |

For the footprint extension, two disjoint fields should admit independent
`RW` grants despite common storage ownership. A direct whole-object grant
must account for both footprints. The candidate requires a projection model
that preserves address identity, overlap, initialization, alignment, and actual
retained dependencies. DN-0055 already anticipates a compatibility relation
indexed by footprint. The one-scalar proof cannot justify a particular
representation or disjointness checker.

Rattle's borrow checker tracks loans by path. Representing lifetime extents as
sets in DN-0055 accommodates such a semantic description, but a checker must
establish the relevant constraints for every admitted execution. Lexical
Scope can supply a conservative case, including falsification by capture or
escape. Early ending after the last admitted use and branch-specific returns
require further source and Core correspondence evidence.

## Open questions

- Can a grant's identity and live descendants be tracked through existing
  qualified values and exact context transitions, with no additional runtime
  ledger for the statically admitted fragment?
- Which authority is returned explicitly by source and which return can be
  derived from checked use and control? What contract settles a loan when
  control diverges or is abandoned?
- Does an algebra of disjoint projections and partial authority generalize the
  one-object proof to overlapping typed views, or require additional provider
  evidence about the representation and footprint?
- Is a separate logical share algebra needed for proofs of low-level memory
  access, while source operations can retain a simpler grant discipline?
- Which source contract can express a pending mutable observation across
  returned closures or transferred access, and what rules close the proof?

The central result is that transferring authority into and returning it from a
scoped provider can realize well-bracketed borrowing through the existing
resource composition algebra. Independent settlement obligations extend the
construction to crossing scopes and dynamically sized shared-read families.
Their count is an additive measure of the exact outstanding resource context.
The delegation and recovery invariants are contracts of this provider
protocol. The grant tree and an aggregate counter are alternative accounting
representations with different correspondence obligations. General admission,
inference of access extents, proof of provider behavior, and correspondence
with source and machine execution remain separate design work.

[usage]: ../../spec/static-semantics.md#value-usage-permissions
[authority]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rattle-borrows]: https://github.com/anthropics/rattle/blob/main/rattle/docs/BY_HAND.md#borrows
[rattle-reference]: https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md

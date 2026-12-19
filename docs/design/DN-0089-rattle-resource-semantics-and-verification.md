# DN-0089: Rattle resource semantics and verification

- ID: `DN-0089`
- Status: exploring
- Related: [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0034](DN-0034-one-shot-kernel-soundness-and-practicality.md),
  [DN-0035](DN-0035-region-memory-management-and-verified-providers.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0075](DN-0075-resource-guarantees-from-use-cases.md),
  [DN-0081](DN-0081-stage-0-laws-and-contracts.md)

> This note is informative. It compares Rattle's December 2026 research preview
> with current Ash and Ash's candidate resource theory. It defines no source
> semantics, selects no architecture, and authorizes no implementation.

## Question

What can Rattle's memory model, resource logic, and verification architecture
teach Ash about bridging low-level and high-level programming? Can Ash's
candidate resource algebra express a concrete ownership protocol comparable
to Rattle's while admitting other storage, access, and reclamation policies?

Ash aims to support both precise control of memory and other resources and
high-level abstraction within a common language. This motivates explicit
semantic accounts of scopes, authority, usage, effects, and resource state.
The memory and general resource theories remain under development. Rattle
provides a concrete comparison with elaborated memory semantics and substantial
verification evidence within one systems programming model.

## Context

### Current Ash and its developing theory

Ash currently provides rank-1 functional abstraction, nominal data, interfaces,
and typed computational requirements. Its [value-use rules][usage] distinguish
linear, affine, and unrestricted usage. [Qualified values][authority] retain
lexical support, and Scope state contracts track live authority on normal
return. [Effect rows][rows] express exact operation requirements and can carry
an open tail.

Ordinary [managed construction][managed] supplies initialized persistent
backing without exposing a source allocator or release operation. Bounded
[foreign calls][foreign] transport opaque addresses and admitted values under
external premises. General borrowing, mutable places, alternative storage
policies, and verified native memory providers are areas of exploration.
The earlier lexical-region implementation and its [finite model][region]
retain evidence within their historical scope.

[DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md) explores an
algebra combining lifetime order, placement, ownership contexts, access
polarities, and state transitions. [DN-0035](DN-0035-region-memory-management-and-verified-providers.md)
explores storage providers with independently composed lifetime, ownership,
and reclamation contracts. [DN-0017](DN-0017-resource-management-and-storage-policy.md)
records the broader motivation for plural storage policies. These are candidate
models for comparison.

### Semantic comparison

Rattle uses a Rust-like imperative language, a formally defined intermediate
language (MIR), and AnTT, its dependent proof assistant. Its proof logic uses
ideas from Iris, RustBelt, RustHornBelt, and RefinedRust. The project discusses
these influences in its [related work][related].

| Dimension | Rattle | Current Ash and further Ash exploration |
| --- | --- | --- |
| Programming model | Imperative, with Rust-like ownership and references | Functional core with explicit resource and computational requirements |
| Value usage | Linear by default; `Drop` and `Copy` admit weakening and duplication as appropriate | Linear, affine, unrestricted; unrestricted default |
| Resource lifetime | Loans, lifetime relations, and ownership assertions | Lexical support and live-authority state; general lifetimes remain open |
| Memory representation | Explicit locations, typed storage, allocations, alignment, pinning and pointer operations | Managed backing; source-selectable placement, general memory access and reclamation remain open |
| Behavioral specification | AnTT mathematical and resource contracts, including mutable objects | Bounded first-order laws and pure callable contracts; resource phases have separate static rules |
| Effects | Behavioral contracts and operation allowances, including panic and I/O | Exact extensible effect rows; broader behavioral reasoning about effects remains open |
| Compilation evidence | Proofs over MIR and verified backends to modeled x86/Linux execution | Normative source semantics, independent Core validation, scoped mechanized models, and tests |

The usage categories correspond at the level of permission. A Rattle `Drop`
value is affine, with an additional destruction mechanism. A `Copy` value
is unrestricted, with a representation-copying rule. Ash's usage judgment
alone determines neither destruction nor the physical cost and method of
copying. The two languages also differ in how they admit restricted generic
arguments and account for abnormal control. [Rattle language reference][reference].

## Constraints

- Preserve Ash's ordinary immutable sharing, closure captures, interface
  composition, and current source semantics in applicable comparisons.
- Keep value usage, authority, lifetime, access, initialization, layout,
  storage placement, and responsibility for reclamation distinguishable.
  A particular protocol may relate them through stronger invariants.
- Connect proof obligations to actual resource identities and use extents.
  Equal addresses, equal lifetimes, or copied names supply insufficient
  evidence of ownership or access authority.
- Require providers to establish the representation relation and preserve
  resource and functional contracts across their implemented operations,
  including partial construction and admitted failure.
- State the observation boundary for each claim. Safety, functional results,
  termination, cleanup, progress, and quantitative costs require different
  obligations and may depend on different premises.

## Candidate directions

### Distinguish storage, values, and access

Rattle's [MIR syntax][mir] separates value locals from memory places and
includes address and provenance operations, storage allocation, page mapping,
byte operations, and atomics. Its [ownership formulas][formula] and
[raw memory specifications][memory] distinguish available storage, raw bytes,
typed contents, and the resources represented by a value.

For example, reserving storage for a typed value does not establish that the
value has been initialized. A pointer can identify an address without yielding
permission to access or reclaim its allocation. These distinctions matter when
reusing an address, publishing a partially constructed object, or moving data.

For Ash's developing algebra, explicit storage and access state would enable
comparison of stack placement, arena storage, individually owned objects, and
managed graphs. Each placement and reclamation scheme would need to establish
that admitted uses and retained dependencies remain valid. The general state
and preservation target in DN-0055 supplies the starting point. Rattle supplies
one concrete vocabulary for testing it.

### Compose access and ownership through resource assertions

Rattle's [manual proof guide][hand] demonstrates separating conjunction and
entailment over ownership assertions. Separating conjunction describes jointly
held resources with the separation required by their meanings. Entailment
relates a held assertion to an obtainable assertion.

The logic accounts for fractional access shares. Partial shares allow reading,
while writing a location directly requires a whole share. Lifetime tokens
support temporary access to borrowed storage. Opening and restoring the
corresponding assertions accounts for the authority used by an access.

This provides a comparison for the access-polarity and ownership-context
models in [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md#rattle-as-an-ownership-and-access-protocol-comparison).
The candidate algebra could compare exclusive loans, shared reads, alternating
producer/consumer access, and mediated concurrent access. Each protocol needs
compatibility and restoration rules appropriate to its guarantees. A lock or
atomic operation may establish access in a different way from a direct loan.

The separation properties of a resource context also matter for compositional
reasoning about an unrelated resource preserved across a call. This is a
comparison with [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md)'s
context composition. A separation-logic assertion and an Ash sequential scope
context have different meanings. Their laws need to be established against
Ash's admitted control and resource transitions.

### Separate normal return from eventual settlement

Rattle models the initial and final mathematical values of a mutable borrow.
The final observation becomes established when the borrow is surrendered,
which may occur after the function that produced the borrow returns. Its
[related work][related] identifies RustHornBelt as an influence on this
reasoning, and its [manual proofs][hand] show the opening, updating, and
closing of a borrow.

This suggests a useful class of Ash resource contracts. An operation may
return a value and transfer an obligation whose settlement occurs later.
The proof must identify the event that settles it and the owner responsible
for arranging that event. A normal-return state contract would be sufficient
for obligations settled by return. A retained loan, queued send, suspended
continuation, or registered callback may require another observable phase.

Rattle also distinguishes thread accounts used in acquiring and releasing
locks from ordinary functional postconditions. A thread account can express
an obligation that survives the acquisition call. Its release establishes
settlement. [Rattle contract translation][contracts].

In Ash the corresponding questions include invalidation on resize, retention
of backing during zero-copy communication, completion of queued callbacks, and
responsibility after cancellation. [DN-0075](DN-0075-resource-guarantees-from-use-cases.md)
records these use cases. Comparing their common obligations may reveal where
existing qualified values and Scope state suffice and where new judgments are
needed.

### Verify high-level abstractions over low-level providers

A Rattle type with a custom ownership definition can carry an abstract model
whose concrete representation includes a pointer and its allocated backing.
The type's implementation proves the relation and its ownership consequences.
Clients use the exposed model and operation contracts. The manual proof guide
contains such a type, and the [bump allocator proofs][bump] instantiate a
related approach for allocation. Rattle cites StarMalloc for allocator contract
design in its [related work][related].

Consider an abstract sequence with a mathematical content model. A managed
persistent representation, an arena-backed one, and an individually allocated
buffer could share some functional laws while offering different contracts for
update, allocation, aliasing, release, and cost. Their valid uses and additional
resource obligations may differ. The high-level client can rely on common
content equations and request stronger representation or resource guarantees
when it needs them.

This is one possible bridge between high-level and low-level Ash. A provider
would verify its representation and transitions against a stated abstract
contract. Client checking would establish the premises under which those
transitions are valid. A generic abstraction could select suitable providers
through declared interface evidence, provided the selected evidence establishes
all relevant resource and functional guarantees. This extends the questions in
[DN-0035](DN-0035-region-memory-management-and-verified-providers.md) without
selecting a universal allocation or ownership strategy.

### Keep resource safety and progress claims distinct

Rattle's linearity is compatible with some indefinite resource retention and
its panic behavior terminates the process without unwinding. It also limits
linear values across cancellable suspension points. A resource's use category
therefore supplies only part of its lifecycle contract. [Rattle reference][reference].

Rattle's verified-executable theorem has environmental assumptions and allows
certain exhaustion outcomes. Termination and freedom from undefined behavior
do not by themselves establish that a resource is eventually collected or
that an allocation succeeds. [Rattle threat model][threat].

For Ash, the following properties should remain independently examinable:

| Property | Additional evidence needed |
| --- | --- |
| No invalid access | Authorization, initialization, backing validity, and access compatibility |
| No double release | Conservation and consumption of release authority |
| No premature reclamation | Validity of all relevant retained dependencies |
| Eventual settlement | Progress, completion policy, and environmental assumptions |
| Bounded resource usage | Quantitative accounting and applicable execution bounds |
| Safe cancellation | Ownership and support disposition along cancellation and cleanup paths |

A single resource type or proof obligation may establish several of these
properties. Their connection must follow from its stated contract and
semantics. The lack of a complete current memory and control theory makes
these separate comparison targets particularly important for Ash.

### Compose structural checking and general proof checking

Rattle produces proof obligations from MIR and uses borrow analysis and proof
generation to handle routine cases. Remaining goals can be proved with AnTT.
Even operations marked `unsafe` are subject to verification in a proved
build. AnTT independently checks elaborated proof terms. Its dependent cubical
logic, deterministic checking limits, and declaration-level caching support
expressive and incremental proofs. [Rattle language guide][guide],
[AnTT][antt].

Ash's current checks have specialized domains, including type and index
equality, effect admission, use permissions, lexical support, and first-order
logical obligations. The delivered [laws and contracts][laws] track exact
identities and explicit assumptions. The compiler checks the logical fragment
with bounded discharge. It does not expose a general source proof language.

A future comparison could retain structural checking for routine programs and
provide independently checkable evidence for more complex provider obligations.
In particular, a proof generator might be replaceable if the checker verifies
its result against an authenticated statement of the source obligations. This
raises questions about logical representation, proof erasure, module summaries,
assumption provenance, and which evidence may justify execution or lowering.
[DN-0081](DN-0081-stage-0-laws-and-contracts.md) supplies the bounded logical
baseline.

### Carry verified properties through compilation

Rattle's proof goals concern its formally defined MIR. The backend proofs
relate admitted MIR behavior to executable behavior under a formal x86/Linux
model. Source lowering, proof infrastructure, definitions, compiler bootstrap,
and model adequacy remain in the stated trust base. Foreign contracts are
assumed, and the preview's executable theorem does not cover foreign-code
composition. Known holes and unsatisfied research goals are documented in the
[threat model][threat] and [project overview][rattle].

Ash uses [normative small-step semantics][smallstep] and independently
[validated typed Core][core]. Its retained formal models establish bounded
properties of specified fragments, and implementation tests and differential
evidence cover other correspondence obligations. Core validation establishes
admission and structural facts; it does not establish general semantic
preservation of arbitrary native lowering.

Rattle's achievement is evidence for the feasibility of a machine-checked
backend preservation chain. For Ash, source-to-Core correspondence, Core
transform preservation, provider implementation correctness, and machine-level
correspondence are separate obligations in such a chain. A formal proof of a
resource contract must ultimately connect to actual execution for the intended
claims. [DN-0034](DN-0034-one-shot-kernel-soundness-and-practicality.md) records
the Ash verification direction and scoped evidence.

[DN-0090](DN-0090-borrowing-through-resource-algebra.md) develops a bounded shared and exclusive borrowing
protocol using these distinctions and derives its access exclusion and
restoration invariants. Its additional grant tree and return rules are
exploratory.

## Evidence and experiments

Rattle provides external implementation and proof artifacts for the comparisons
above. This note records an analysis of those sources. It claims no new Ash
model, implementation, experiment result, or theorem.

The following cases would help distinguish the candidate approaches when the
relevant Ash design work is undertaken. Compare the required resources, the
producer/client boundary, the proof burden, and which invalid executions each
candidate rejects.

| Case | Expected positive evidence | Discriminating negative case |
| --- | --- | --- |
| Read from a borrowed view | The element satisfies its abstract content contract and backing remains valid | An otherwise in-bounds access after invalidation |
| Mutable view and handback | The owner recovers the updated contents and its access authority after settlement | Conflicting access before return of the loan |
| Allocation and initialization | Successful publication establishes storage, contents, and authority | Publishing uninitialized contents or retaining an unjustified release token |
| Alternative reclamation policies | Bulk and individual reclamation preserve admitted client guarantees within their contracts | Reclaiming a resident object with a live external dependency |
| Resource-bearing suspension | A suspended computation retains authority and follows its settlement policy | Cancellation that loses an outstanding release obligation |
| Representation abstraction | Two providers establish a common content contract through opaque calls | A representation change that preserves typing but invalidates content or backing guarantees |
| Verified lowering | A transformation preserves the proved observations and required resource transitions | A well-typed transformation whose release or access behavior differs |

These comparisons extend existing investigation points in DN-0035, DN-0055,
and DN-0075. Any prototype should be governed by a bounded investigation with
explicit comparison criteria and retention conditions. Its results would be
design evidence until a separately justified proposal or decision adopts them.

## Open questions

- What common authority and storage algebra can account for borrowing,
  immutable sharing, region ownership, and individual release without
  prescribing one reclamation strategy?
- Which resource and representation guarantees can be exposed through
  ordinary Ash interfaces and which require new static judgments?
- How should a deferred obligation be expressed, transported through a
  computation, and discharged at its actual settlement event?
- Can Ash's effect requirements compose with behavioral specifications about
  the same operations, including failure, termination, and resource use?
  Rattle itself identifies unification of effect restrictions as an open
  question in its project overview.
- Which additional proof form and checking boundary would allow verification
  of low-level providers while keeping routine Ash authoring predictable?
- Which observations and correspondence theorems are needed for verified
  compilation of resource-bearing programs, including those with selected
  memory providers and external interactions?

[usage]: ../../spec/static-semantics.md#value-usage-permissions
[authority]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[managed]: ../../spec/dynamic-semantics.md#managed-construction
[foreign]: ../../spec/static-semantics.md#source-foreign-declarations
[region]: lexical-regions/evidence.md
[laws]: ../../spec/static-semantics.md#propositions-and-laws
[smallstep]: ../decisions/AD-0004-small-step-semantic-method.md
[core]: ../decisions/AD-0007-typed-core-dialects.md
[rattle]: https://github.com/anthropics/rattle
[guide]: https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md
[reference]: https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md
[hand]: https://github.com/anthropics/rattle/blob/main/rattle/docs/BY_HAND.md
[mir]: https://github.com/anthropics/rattle/blob/main/rattle/logic/semantics/language/src/Syntax.antt
[formula]: https://github.com/anthropics/rattle/blob/main/rattle/logic/ownership/src/Formula.antt
[memory]: https://github.com/anthropics/rattle/blob/main/rattle/library/core/specs/Unsafe/Memory.antt
[contracts]: https://github.com/anthropics/rattle/blob/main/rattle/compiler/proving/statements/README.md
[bump]: https://github.com/anthropics/rattle/blob/main/rattle/library/bump/proofs/Methods.antt
[related]: https://github.com/anthropics/rattle/blob/main/rattle/RELATED_WORK.md
[antt]: https://github.com/anthropics/rattle/blob/main/antt/README.md
[threat]: https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md

# DN-0063: Effects and Resources through Typed Interfaces

- ID: `DN-0063`
- Status: exploring
- Related: [DN-0061](DN-0061-effects-and-resources-first-slice.md),
  [DN-0060](DN-0060-typed-data-and-control-roadmap.md),
  [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md),
  [DN-0038](DN-0038-resource-properties-and-mutable-variable-usage.md),
  [DN-0062](DN-0062-hygienic-surface-macros.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md).

> This note records an exploratory direction and open questions. It does not
> define current Ash, accept new syntax or typing rules, or authorize changes to
> the effects implementation. Examples using value capability annotations are
> design notation, not currently executable Ash.

The [concept reference](effects-logic/redesign-catalogue-and-proof-plan.md#concept-reference)
indexes related explorations, reusable results, theorem names and their premises.
The [common typing judgments](effects-logic/common-typing-judgments.md) develop
the 2026-11-12 foundation, including early close, general usage/capture rules,
authority transitions, worked derivations and current-check dispositions.

## Shared design and delivery split

On 2026-11-05 the user combined the effects and resources-as-effects work in
this design record, with [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md)
as its follow-up foundation proposal. Resources are a primary use case that
guides the effect contracts, not a later adapter onto a completed effect design.
The stable DN-0063 ID, path, resource examples and research references are retained.

This direction incorporates the user-owned discussion **Review resources
elaboration**, thread `01a1a804-3138-7c13-9e4e-070e56a6cf88`, inspected again
for this revision. Its central requirements are lexically scoped services,
typed dependencies and access decomposition, many allocations under one
arena, fixed binding types and an explicit general usage gap.

Separate the work into two layers:

| Layer | Scope and owning record |
| --- | --- |
| Common foundation | Explicit Ash values, interfaces, implementations, functions and continuations, with general scope/dependency/completion contracts; CP-0032 and [TASK-0065](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md) |
| Syntax sugar and DX | Effect/resource notation, syntax-directed expansion, idempotency and sugar-oriented diagnostics over the demonstrated base; [follow-up design](effects-resources/effect-interface-elaboration-proposal.md) and [TASK-0066](../tasks/TASK-0066-effects-resources-syntax-and-dx.md) |

The base does not require new `effect`, `perform`, `handle`, `resume`, `discard`
or `let mut` sugar. Its positive and negative programs must work as explicit
ordinary code. General language extensions may be needed; identify them by
the contract and consumer they enable. They must not be hidden in a privileged
effects/resource expander. The split and shared direction are agreed; the
complete general rules and source transition are not yet accepted.

## Question

Can effects and lexical resources share an ordinary interface/function
foundation in which Ash-authored service implementations and general typing
express and check access, retained dependencies and completion, without a
primitive resource type, resource kind or resource-specific compiler analysis?

The objective is a smaller surface-to-Core pipeline. Expanded expressions should
state their constraints through types, rows and evidence, and ordinary checking
should establish the resulting guarantees. Checked constituent contracts should
be sufficient at composition boundaries; the compiler should not reopen opaque
bodies to reconstruct behavior.

The earlier effects delivery is paused following withdrawal of its worker
assumptions. This joint design does not accept its proposed type extensions,
resume delivery or authorize retiring existing resource, cleanup or Store
obligations. The syntax follow-up consumes the foundation rather than defining
another base contract.

## Context

### Current language and implementation boundaries

The [current type system](../../spec/static-semantics.md#kinds-monotypes-and-schemes)
has nominal types, constrained schemes and effectful function arrows. Its
[effect rows](../../spec/static-semantics.md#computation-types-and-effect-rows)
are computation requirements. It does not provide the general value annotations
used below, associated types, or general linear or affine typing.

Current resources have dedicated treatment. The
[generic cell](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#generic-cell-foundation) combines
`Cell<R,T>`, sealed provider evidence, an exact operation effect, a scoped owner
and dependency admission. Ordinary construction now uses managed backing,
without Source region/allocation-provider selection or implicit allocation
rows. It preserves actual field/capture support and explicit foreign Scope obligations.
The completed [lexical-region design](DN-0054-base-lexical-region-memory-contracts.md)
remains historical evidence for separating allocation access from release
ownership; its finite proof is not a proof of managed storage. The
[resource rules under DN-0061](effects-resources/first-slice-resource-rules.md)
map the existing obligations; they are exploratory replacements, not language
truth.

Per-variable cells are useful implementation tests but are not the desired
primary programming model. A region should support many mutable allocations
without each variable requiring a separate storage owner and lifecycle.

### Effects as interfaces

Keep three roles distinct:

| Role | Arena example | File example |
| --- | --- | --- |
| Interface | Allocation and access contracts between types | Read, write and completion contracts between types |
| Impl | Methods for an arena implementation type | Methods for a file implementation type |
| Installed values | A particular arena's backing state and access | A particular open file's state and access |

Interfaces are not values. An impl establishes a relation between types and
provides methods. Handler installation associates the actual values and
implementation evidence with a scoped service. Many installations can share an
impl while supplying different state. There is no need to introduce a parallel
service-binding mechanism just for resources.

The revised [CP-0032 foundation proposal](../proposals/CP-0032-row-indexed-handler-contexts.md)
uses ordinary typed interface and continuation composition. In explicit code,
a service parameter is supplied at invocation, while a service deliberately
captured by a closure follows its lexical binding. Defining a function inside
a service scope does not alone require retaining that service. The types must
express the dependencies actually retained. A later sugar contract must state
its service-selection rules rather than infer them from where an ordinary
function was defined. This direction is not integrated current Ash.

For an operation `op : P -> Q`, the ordinary method contract is schematically:

```text
op : (H, P, Q -> A ! E) -> A ! E
```

`H` supplies the installed handler value; applicable interface evidence selects
its implementation. The actual boundary supplies answer type `A` and outward
row `E`, while `Q` remains the operation reply type. Owner and completion
obligations remain additional premises where required. This is explanatory
notation for the ordinary contract, not a selected surface expansion or a claim
that the remaining resource and lifetime rules are implemented.

The paused worktree uses a worker/`Comp` representation. That representation is
withdrawn from the governing effects design and does not constrain this note's
resource direction. The revised boundary map must distinguish invocation-time
requirements, retained service dependencies and backing validity without
assuming worker types or computation-wrapped construction. See the
[ordinary operation contracts](../proposals/CP-0032-row-indexed-handler-contexts.md#ordinary-operation-and-callable-contracts).

### Explicit library baseline

The following skeleton shows the ordinary interface shape before effect or
resource sugar. It omits outward rows and still-open lifetime/completion
premises to isolate operations and value passing; it is not the complete
accepted resource API.

```text
interface Memory<H, Ref, T, A> {
    allocate : (H, T, Ref -> A) -> A
    read     : (H, Ref, T -> A) -> A
    write    : (H, (Ref, T), Unit -> A) -> A
}

read_after_allocate(handler, initial, after) =
    allocate(handler, initial, fn(reference) {
        read(handler, reference, after)
    })
```

An impl provides methods for the related types; `handler` supplies the actual
arena state. One instance can allocate many references. A lexical binding and
ordinary parameter passing supply the selected service; the interface is not
itself an installed value. Calling a method requests an operation, and calling
its supplied continuation resumes the computation. No special installation
or operation-capture form is needed merely to express these calls.

A file or endpoint should use the same general account, with its own access
and completion contracts. Concrete memory/file primitives can remain runtime
or FFI facilities, while policies and composition belong in Ash. The open
question is whether the general types establish the required scope and
completion facts, not whether a macro can construct these method calls.

### What the paper contributes

[Effects, Capabilities, and Boxes](https://pl.cs.uni-tuebingen.de/publications/brachthaeuser22effects.pdf)
connects lexical capability availability with type-level capability dependencies.
Its blocks use scoped capabilities; boxing exposes requirements in a value's
type so functions can be returned or stored. Its region extension supports
multiple mutable allocations under one capability (§5.2).

The transferable idea is explicit dependency information, rather than a required
adoption of its block/box distinction. Ash can investigate expressing that
information through effect-row annotations on values. Invocation requirements
and retained capability dependencies must remain distinguishable. The paper's
repeated resumption and backtrackable state are future Ash pressure, deliberately
deferred pending usage typing; they are not rejected design goals.

Its region extension adds region/reference operations and rules, and its
prototype's implicit region introduction is a separate choice. Do not infer
that arbitrary resource lifetime or disposal follows from plain CPS, or adopt
an implicit arena for every Ash function. The transferable requirement is a
typed account of scoped dependencies; System C's block/box split is not selected.

## Constraints

1. Prefer general types, effects, constraints and elaboration to recognizing
   resource categories in the compiler. This is a hypothesis to test, not a
   claim that the replacement rules are already complete.
2. Policies should be implementable in Ash, with FFI or small runtime operations
   where necessary. Do not require an arena, reference-counting policy, collector
   or file wrapper to become a compiler-recognized resource family.
3. Begin with lexical lifetime bounds and bulk scope completion. Independent
   processes later require relations between otherwise independent scopes.
4. A binding's type remains fixed. Decomposing or restricting a capability
   explicitly produces outputs; it does not silently change the type of the
   original name.
5. Usage remains unrestricted for ordinary values. General linear or affine
   typing is a known missing guarantee, not an assumption of these examples.
   Existing structural restrictions on `resume` and `discard` are a separate
   current mechanism.
6. Semantic simplification is permitted. Compare lost useful programs and reduced
   compiler machinery explicitly rather than assuming all current precision must
   be preserved.

## Candidate directions

### Working direction: no special resource construct

Use ordinary values for identity and representation, interfaces for relations and
operations, effects for service requirements and access, and handlers for scoped
binding and interpretation. Acquisition, allocation, capability decomposition
and disposal are functions or effect operations with ordinary contracts.

Nominal types can distinguish implementation types, identities and access roles.
Associated types could expose relationships selected by impls, but are not a
prerequisite already established by this discussion. Multi-parameter interfaces
and current determination rules supply an existing comparison. Associated types
vary with impl type arguments, not independently with each runtime value.

Compare three possibilities:

| Candidate | Benefit | Cost or unresolved requirement |
| --- | --- | --- |
| Ordinary types, value capability rows, effects and handlers | One common account for memory and other services; working direction | Specify row rules, lexical dependencies and control guarantees |
| Nominal access types and interface relations without general value rows | Uses more existing Ash; useful baseline encodings | May require wrappers or many relations; test generic decomposition and inference |
| A primitive resource category or kind | Could make some guarantees direct | Additional language/compiler machinery; identify a concrete case the general account cannot express before selecting it |

"Is there a resource kind?" remains an explicit question. No example so far
establishes that one is necessary. Similarly, the design has not selected a
built-in permission lattice or associated-type facility.

### Value capability rows and computation effect rows

The following is exploratory notation. `A{C}` annotates a value with capability
row `C`; `X -> {E} Y` states the effects of calling a function. An empty value
row states that no capabilities are carried in that annotation. It is not by
itself a claim that the value has no backing-storage lifetime dependencies.

```text
sig : A{Read} -> {Read} A{}
```

This signature explicitly states a transformation: the input carries `Read`, the
computation may use `Read`, and the result does not carry it. It does not mutate
the input binding's type or establish consumption of that input.

Two uses should be expressible:

- Compute an independent result by using a capability now.
- Preserve underlying objects while exposing a restricted access view.

The latter need not copy storage or erase a physical reference. Its contract
restricts accessible operations. Ordinary type checking must establish the
declared contract; no special inspection of "resource-like" representations is
intended. The precise relationship between access annotations and retained
lifetime dependencies remains to be specified.

### A returned reader: invocation is not retention

```text
make_reader : Ref<Int>{Read} -> {|R} (Unit -> {Read} Int{}){}
```

The positions describe different facts:

| Position | Intended meaning |
| --- | --- |
| `Ref<Int>{Read}` | Input access includes `Read` |
| `{\|R}` | Effects incurred while constructing the reader |
| `Unit -> {Read} Int{}` | Calling the reader requires `Read` and returns an integer without that capability |
| Final `{}` | The function value does not retain a read service capability |

The function may retain the ordinary reference while resolving the read service
at invocation. Requiring an effect on an arrow does not force capture of a
particular handler. Conversely, a function deliberately retaining a particular
installed capability needs that dependency expressed in its value contract.
The syntax for that second form is not selected here.

For comparison, schematic bodies distinguish a delayed read from a snapshot:

```text
make_reader reference = fn() { read reference }

make_snapshot_reader reference = {
    let n = read reference
    fn() { n }
}
```

The first callback needs a read service when called. The second performs the
read during construction and returns the saved value without reading again.
Current Ash already distinguishes these invocation effects through nested arrow
types. General value capability annotations and a fully typed account of scoped
retention are the proposed extension.

Absence of `Read` is not an automatic proof that an opaque value or callable
has no retained dependency. Current large integers use managed digit backing;
the old integer-residency argument depended on the retired
[construction dependency rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#lexical-regions-and-construction-dependencies).
Actual fields/captures and explicit foreign Scope support still require their
own contracts.

### Capability decomposition and access polarity

```text
polarities : Variable<A>{Read, Write} -> {} (ReadAccess<A>, WriteAccess<A>)

let (v_read, v_write) = polarities v
```

This is a contract sketch, not selected result-row syntax. Each result's type
describes its operations. An impl or type relation must describe how those parts
relate to the original capability and the same underlying objects. The operation
decomposes authority; it need not copy or relocate the objects. No automatic
change to `v`'s type follows.

With ordinary values, the caller may retain `v`. With a future consuming usage
contract, the split can consume the original combined capability. Both are
meaningful operations; the usage rule is separate from the decomposition.
Read/write coexistence or exclusive access is the particular access contract's
choice. Neither linearity alone nor the labels `Read` and `Write` select that
policy.

The same question applies to a channel split into send and receive endpoints, or
a connection split into inspect, send and administer capabilities. General
ACL-like access should be expressible through type and effect relations, without
assuming that all permissions form a built-in ordered lattice. Revocation,
recombination and time-dependent access remain tests, not established features.
See [DN-0055's polarity analysis](DN-0055-algebra-of-regions-lifetimes-and-ownership.md#access-polarity-and-lifetime-indexed-permissions)
for distinctions among storage ownership, polarity ownership and access grants.

### Memory allocation and mutable bindings

An arena service can expose allocation and memory access as effect operations.
One installation can support many allocations. Allocating a value does not
require creating a separate owner and release protocol for that variable.

```text
let mut v = initial             -- default arena service
let mut [arena selection] v = initial
```

The second line deliberately leaves arena-selection syntax unspecified. The
earlier `let mut<a>` spelling is not selected: `<...>` already suggests type
arguments in Ash, while the intended selection names a value/service.

The long form allocates through the selected service and binds mutable access
through a handler expression. The allocation capability must be available in the
definition's lexical context, including through captured bindings. Knowing an
arena type alone does not supply its service.

The binding scope and arena scope are distinct. Leaving the binding scope does
not necessarily dispose of its containing arena; arena scope completion can
release many allocations together. An escaping access must satisfy the general
dependency contract. The precise expansion is unchosen; syntax sugar, or a macro
when available, must generate an ordinarily checked expression. See
[DN-0062](DN-0062-hygienic-surface-macros.md).

Any selected resource-sugar expansion must also be idempotent: expanding its
ordinary output again leaves it unchanged, including its contracts and source
origins. This follows the effects package's
[fixed-point requirement](effects-resources/effect-interface-elaboration-proposal.md#idempotent-expansion);
it does not select the still-open mutable-binding expansion.

### A non-memory example: a file service

An open file is an ordinary value supplied by a handler installation. Its
implementation can expose reading, writing and flushing, with types and effects
distinguishing access. An opening function can acquire the backing descriptor;
the scoped handler can arrange disposal on completion.

```text
restrict : File{Read, Write} -> {} File{Read}
snapshot : File{Read} -> {Read} Bytes{}
```

These proposed signatures express different operations. `restrict` exposes a
read-only view of the same file; `snapshot` performs a read and returns data
without file-read authority. Neither implies consumption under today's usage
rules, and `Bytes{}` still needs whatever storage validity its representation
requires. The file example does not select an FFI ABI or filesystem API.

### Disposal, ownership and policy

Handlers can implement acquisition, scoped service installation and disposal.
There is no selected requirement for a universal compiler-recognized resource
interface. Common library interfaces may still be useful conventions.

The general handler/control contract must account for normal completion,
resumption, discard and any later transfer of control. Writing cleanup after a
normal return is not evidence that every admitted exit runs it. The goal is to
express those obligations through general rules and contracts, replacing the
current dedicated mechanisms only when their guarantees are accounted for.
Current [cleanup rules](https://github.com/dikini/ash-lang/blob/23cd784809422f1551ddeb91e1b4f564dc6b7dbc/spec/static-semantics.md#scoped-cleanup-actions)
remain authoritative in the meantime.

Ownership, placement and access remain separate relationships. Allocating inside
an arena bounds the validity of arena-dependent access, but does not alone decide
ownership of the stored value or of its access capabilities. Values can include
other service objects; borrowing and nested acquisition need explicit contracts.

### Policy and process pressure

| Example | What the common account must express | What is not established |
| --- | --- | --- |
| Bulk arena | Many allocations depend on one scoped service | Complete allocation, layout and lifetime contracts |
| Reference-counted region | Ash-authored retention/release policy within a region | Cycle policy and interaction with bulk completion |
| Collected region | A collection policy beneath a scoped service | Tracing, roots, cross-region edges and finalization contracts |
| File or connection | Restricted operations and scoped disposal | Wider FFI contracts and all completion paths |
| Shared queue | Endpoint access and a third-party owner supporting both endpoints | Relations between independent process scopes |
| Chatroom | Several participants with related access and temporal obligations | Dynamic membership, revocation and completion rules |

For the initial lexical model, a third-party owner can enclose the endpoint uses.
The longer-term question is how endpoint lifetimes constrain a shared service
when the endpoint processes have independent scopes. No dynamic last-endpoint
reclamation or general concurrent lifetime inference is selected.

### Known gap: usage

Ordinary values are not currently governed by general linear or affine typing.
A signature can describe restricted or decomposed access without proving that
the caller relinquished the original authority. The same gap matters for
continuation consumption and disposal obligations.

Choose a suitable usage foundation later; do not assume both linear and affine
systems are required. The intended use includes qualifying arrows so permissions
to resume, discard or repeat control follow from types and their constraints.
Repeated resumption and backtrackable state remain intentionally deferred. Their
sound interaction with captured values and services must be established before
being admitted. The current effects elaboration's acknowledged one-shot checking
gap must not be described as solved by ordinary function types.

## Evidence and experiments

### Joint foundation cases before sugar

The first evidence must use explicit ordinary functions, continuations and
interface contracts. Effect-syntax tests may supply comparison observations,
but cannot substitute for the library foundation's own evidence.

- One actual arena backs at least two mutable objects accessed through one
  service; copied access does not acquire release ownership.
- A returned reader takes either of two invocation services while its enclosing
  backing stays valid. A corresponding younger-backing escape rejects even if
  a read service remains available. Compare a deliberately captured service.
- A snapshot removes later read requirements while preserving any backing
  dependency of its result. Restriction/decomposition preserves shared referents
  and fixed binding types without claiming consumption or revocation.
- Normal completion, resume and admitted abandonment preserve disposal order,
  method work after resume and unfinished completion. Test the same contract
  with a non-memory resource; closing after ordinary return alone is not enough.
- An imported opaque helper, interface evidence, linking, transforms and native
  execution consume the same declared facts without reopening its body.
- Classify double invocation, dropping and escape of an ordinary continuation
  against the explicit usage gap and any retained scope rules. Do not infer
  one-shot or nonescape guarantees from the CPS arrow alone.

### Observed returned-callback behavior

On 2026-11-05, a small probe ran using the existing executable in
`/home/dikini/Projects/ash-lang-effects-interfaces`. The following is its complete
source, using that worktree's syntax rather than the proposed value annotations:

```ash
newtype Ref = Ref(Int)

effect Read<H> {
    read : H -> Int
}

make_reader : Ref -> (Unit -> Int ! {Read<Ref>})
make_reader reference = fn(ignored) {
    perform Read<Ref>.read reference
}

main : Unit -> (Int, Int)
main () = {
    let reader = handle ({
        let _ = perform Read<Ref>.read (Ref(0))
        make_reader (Ref(40))
    }) with Read<Ref> {
        read reference => resume 999
    }
    let first = handle (reader ()) with Read<Ref> {
        read reference => match reference {
            Ref(value) => resume (value + 1)
        }
    }
    let second = handle (reader ()) with Read<Ref> {
        read reference => match reference {
            Ref(value) => resume (value + 2)
        }
    }
    (first, second)
}
```

The construction scope explicitly performs a request because Ash rejects a
handler whose handled computation does not require that exact effect. The probe
returned `(41, 42) : (Int, Int)`, rather than retaining the construction handler's
reply of `999`. Two variants were rejected:

- Change the returned arrow to `Unit -> Int`, omitting its `Read<Ref>` effect.
- Call the returned function without a matching handler or outward requirement.

The existing worktree test
`returned_captured_callback_uses_each_invocation_handler`, in
`tests/effect_runtime.rs`, also passed when run directly from its existing test
binary. It captures an integer and observes `(true, 42)` under two handlers.

This is bounded implementation evidence. The probe's `Ref` is a nominal integer
wrapper, not a real mutable reference or scoped arena allocation. Existing
binaries were used without rebuilding; correspondence to the exact then-current
source was not established. The observations prove neither the proposed value
annotations nor general lifetime or retention rules. No product regression test
for the full scoped-reference case was added.

### Cases that must distinguish candidate rules

| Case | Required distinction or question |
| --- | --- |
| Returned reader invoked under two services | Retain the argument while resolving the service at invocation |
| Reader deliberately retaining an installation | Express the selected capability dependency; reject uses outside its validity |
| Snapshot callback | No repeated read requirement; preserve any actual storage dependencies |
| Restricted view with the same representation | Hide operations through its contract without requiring storage copying |
| Attempt to recover write access from a read-only view | Reject unless an explicit available contract grants that authority |
| Decomposition under unrestricted usage | Permit retained original access without claiming consumption |
| Future consuming decomposition | Enforce the chosen usage discipline on original and resulting capabilities |
| Reference from an enclosing arena | Permit use while the actual arena dependency remains valid |
| Reference escaping a completed arena | Reject even if its callback uses an invocation-time read handler |
| File completion through discard | Establish required disposal through general control contracts |
| Opaque imported helper and selected method evidence | Check composition from retained contracts without reopening bodies |

For any later bounded prototype, retain results only as evidence for its named
questions. Compare accepted and rejected programs, inferred contracts and removed
compiler machinery. Discard experiment-specific mechanisms unless separately
accepted. Include examples admitted by current dependency analysis but rejected
by a simpler proposed rule, and explain the expressiveness lost.

## Open questions

The common foundation must first settle the ordinary callable/interface types,
the admitted heterogeneous boundaries and the introduction/abstraction of
lexically scoped service and backing identities. Each missing general rule
needs a concrete positive/negative case and an actual consumer. Any remaining
compiler-only authority or compatibility bridge must be named and justified;
neither syntax sugar nor the old worker implementation supplies that rule.

1. What are the exact formation, equality, inference and checking rules for
   value capability rows? Which existing row rules transfer, and which need an
   explicit extension?
2. How do the types distinguish permitted operations, retained service values
   and storage/lifetime dependencies? Can these relationships all be expressed
   through row annotations and ordinary type parameters without conflating them?
3. How does a row identify a particular service installation where needed,
   including distinct installations of the same exact effect? How are those
   identities introduced and abstracted?
4. What constraints justify restriction, decomposition, delegation and
   recombination? How do they propagate through data, nested arrows, interface
   evidence, aliases, recursion and opaque module boundaries?
5. Can nominal types and current interface relations express the needed
   associations ergonomically? Would associated types add useful expressiveness
   or mainly notation? Is there a resource kind at all?
6. What is the exact `let mut` expansion, and how does explicit arena selection
   name a lexically available allocation service? Which parts are surface sugar
   and which require typed elaboration?
7. How are borrowing and access to the same underlying objects represented?
   Is an operator such as `&` useful? No representation or reference operator
   is selected by capability decomposition alone.
8. Which general handler and usage contracts establish disposal through every
   admitted control path? What is expressible before general usage checking,
   and what must remain a stated gap?
9. Which usage foundation should Ash adopt? What obligations must arrows express
   before one-shot checking, discard, repeated resumption and backtracking can
   rely on the type system?
10. How do nested service objects, region ownership and borrowed values interact
    without equating placement, ownership and access? What changes for
    reference-counted or collected regions?
11. How are temporal relations between independent process scopes expressed for
    shared queues and larger groups? Which lexical subset is sufficient first?
12. Which current resource, cleanup, capture and Core validation obligations
    become ordinary typing, which remain operational contracts, and which useful
    programs would a smaller rule set reject?

## Research references and transfer limits

These sources guide comparisons; none establishes the proposed Ash system's
soundness. The list is selected for this direction rather than a complete survey.

- Brachthäuser, Schuster, Lee and Boruch-Gruszecki,
  [Effects, Capabilities, and Boxes](https://pl.cs.uni-tuebingen.de/publications/brachthaeuser22effects.pdf)
  (OOPSLA 2022), especially §§3–4 and §§5.2–5.4. Compare typed scoped dependencies,
  higher-order functions and region capabilities. Its calculus does not establish
  arbitrary Ash FFI, disposal or memory-policy correctness.
- Yanovski, Dang, Jung and Dreyer,
  [GhostCell](https://plv.mpi-sws.org/rustbelt/ghostcell/paper.pdf)
  (ICFP 2021). Compare separating access permission from data and controlling many
  objects with one permission token. This does not select per-variable cells for
  Ash or establish an arbitrary read/write split. Its §3.2 separates a
  permission brand from arena lifetime; the safety account also relies on
  fresh brands and shared/exclusive borrowing, not unrestricted write tokens.
- Tang, Hillerström, Lindley and Morris,
  [Soundly Handling Linearity](https://arxiv.org/abs/2307.09383)
  (POPL 2024). Control-flow linearity is relevant to the known usage gap: handling
  must respect the usage requirements of captured values.
- Radanne, Saffrich and Thiemann,
  [Kindly Bent to Free Us](https://arxiv.org/abs/1908.09681)
  (ICFP 2020). Affe supplies a comparison for constrained usage kinds, borrowing
  and inference. Its inclusion of both linearity and affinity does not decide
  whether Ash should have both.
- Spiwack, Kiss, Bernardy, Wu and Eisenberg,
  [Linear Constraints](https://arxiv.org/abs/2604.21467)
  (2026 extended preprint). Compare qualified constraints elaborating to implicit
  linear arguments, including the simpler revised solver. This is a future usage
  comparison, not evidence of present Ash support.
- Ahman and Bauer,
  [Runners in Action](https://arxiv.org/abs/1910.11629)
  (ESOP 2020). Compare effect-based service implementation and structured
  finalization. Its guarantees depend on its calculus; ordinary arbitrary
  handlers do not inherit them automatically. The finalization result uses
  restricted continuation behavior and has explicit interruption limits;
  it is guidance for Ash's common completion contract, not a selected runner
  construct or proof for an ordinary post-return callback.
- Arvidsson and colleagues,
  [Reference Capabilities for Flexible Memory Management](https://arxiv.org/abs/2309.02983)
  (OOPSLA 2023). Compare per-region policies under reference-capability rules.
  Region isolation and a controlled mutability window are substantive assumptions,
  not general Ash guarantees.
- Elsman and Hallenberg,
  [Integrating Region Memory Management and Tag-Free Generational Garbage Collection](https://elsman.com/mlkit/pdf/jfp2021.pdf)
  (JFP 2021). An implemented comparison for lexical regions combined with GC; it
  does not show that collection and foreign finalization require no extra contract.
- He, Jia, Bao and Rompf,
  [When Lifetimes Liberate](https://arxiv.org/abs/2509.04253v3)
  (2026 revision). Compare arena-scale higher-order reachability and scoped
  allocation with a uniform reference type. Its broader lifetime choices are
  comparison pressure, not the initial lexical-only policy selected here.

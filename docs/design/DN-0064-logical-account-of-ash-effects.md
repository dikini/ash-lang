# DN-0064: A Logical Account of Ash Effects and Delimited Control

- ID: `DN-0064`
- Status: exploring
- Related: [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md),
  [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0060](DN-0060-typed-data-and-control-roadmap.md),
  [DN-0061](DN-0061-effects-and-resources-first-slice.md),
  [DN-0063](DN-0063-resources-through-typed-capabilities-and-handlers.md).

> This draft derives a bounded logical account from the current specification.
> Its context notation, logical classifications and candidate models are
> explanatory; they do not define current Ash, select a new calculus, change
> the type system or authorize implementation. The specification remains
> authoritative where this note simplifies a rule or leaves a premise open.

The [concept reference](effects-logic/redesign-catalogue-and-proof-plan.md#concept-reference)
indexes related explorations, reusable results, theorem names and their premises.
The [common typing judgments](effects-logic/common-typing-judgments.md) turn
those comparisons into a candidate rule fragment, including early close and
explicit proof-transfer limits. They do not change this note's account of
current Ash.

## Question

What Curry–Howard-style account describes Ash's effect requirements, operation
requests, handlers and delimited control, and what established logical rules
are needed to compose them? Can a contextual modal account, a delimited-control
account, or a combination explain the same observations with smaller judgments
and less mandatory reconstruction?

The investigation is about logical correspondence, not a proposal to add
modalities, general linear or affine types, a proof language, or new syntax.
Interfaces and implementations may later carry evidence for a rule, but their
use as such evidence is not assumed here. A correspondence may inform a later
compiler or language design without selecting an implementation now.

## Result and limits

Current Ash supports the following bounded reading:

1. A computation judgment classifies a result and its effect requirements.
2. A request adds the exact effect instance whose operation is requested.
3. Strict composition accumulates requirements while retaining evaluation
   order. Checking may allow a larger row without performing extra operations.
4. A handler interprets one exact instance and discharges it from the handled
   body, while its clauses may introduce outward requirements.
5. A request is connected to a delimited context: a response enters the saved
   remainder, and that remainder's answer returns to the handler clause.

The row alone does not identify the saved context or its handler nesting. The
context alone does not determine the row or a handler's interpretation. A
logical account needs both relationships, whether represented by two judgments
or by a single richer judgment. The candidate context judgment below derives a
small instance; it is not yet a complete type system for all Ash contexts.

The [six-point correspondence investigation](effects-logic/correspondence.md)
extends this draft with frame and row cases, a finite nearest-selection proof,
control-transition correspondence cases, comparisons of the three candidate
accounts, separately checked calls, and cleanup and cell counterexamples. It
identifies the installed-handler admission boundary and the missing general
residual-interface producer. A [Lean list model](effects-logic/Selection.lean)
checks finite selection independently of any claim about the Ash compiler. A
complete preservation or simulation theorem and the full logical
correspondence remain open.

The [target judgment and control rules](effects-logic/target-and-rules.md) fix a
forward-simulation target and instrumented observations, then state candidate
context, handler, selection, resumption and resource-free closing rules. Their
coverage and preservation remain proof obligations. The
[certificate and simulation investigation](effects-logic/certificate-and-simulation.md)
derives the conditional cut and control cases and identifies what is needed to
discharge their premises for reachable Ash configurations. The
[credibility assessment](effects-logic/credibility-assessment.md) compares the
account with checked evidence and an executable model. It judges the account
credible for discussion of the current one-shot fragment, while leaving its
stronger typing and Ash-to-model correspondence unproved. The intended
logical account must also support multiple resumption and other continuation
usage policies. The [multiplicity and witness analysis](effects-logic/multiplicity-and-witnesses.md)
records that broader requirement and the boundaries of the current evidence.
The [guarded-use derivation](effects-logic/guarded-use-derivation.md) applies a
common contract to one-shot and repeated use and records its remaining premises.
The [multi-shot structural witness derivation](effects-logic/multishot-structural-witnesses.md)
examines contraction, close and the captured-context evidence they require.
The [captured-support derivation](effects-logic/context-support-and-close.md)
combines separate continuation and context witnesses and describes one
candidate replay and close policy for captured owners.
The [generic support composition](effects-logic/generic-support-composition.md)
derives the cross-component conditions independently of a particular owner or
replay policy, and identifies the remaining proof obligations.
The [evidence construction investigation](effects-logic/evidence-construction.md)
studies residual use, certificate validity, and parametric caller boundaries.
The [bounded generic witness calculus](effects-logic/generic-witness-calculus.md)
fixes an initial control model and constructs candidate links for two generic
owner policies; its checked sublemmas and remaining obligations are stated there.
The [clause-boundary and capture-transfer contracts](effects-logic/boundary-transfer-contracts.md)
develop those two obligations and distinguish successful-step preservation
from progress.
The [component contract composition](effects-logic/component-contract-composition.md)
examines transport of authority and coordination of close actions.
The [operational evidence bridges](effects-logic/operational-evidence-bridges.md)
develop the selected-activation, replay and cleanup-interpreter obligations.
The [machine invariant bridges](effects-logic/machine-invariant-bridges.md)
examine selection freshness, local control phases, demand and request provenance.
The [replay support and interpreter investigation](effects-logic/replay-support-and-interpreters.md)
develops candidate support transitions, linked witness obligations, reference
conditions and a bounded cleanup-context model for subsequent design decisions.

The [subject-indexed proposition direction](DN-0059-compositional-contracts-and-evidence.md#subject-indexed-proposition-facts)
now treats simple witnesses as static facts without methods or runtime payload.
The [effect-interface examples](effects-logic/interface-witness-examples.md)
separate checked body demand, operation permission and actual capture support,
and contrast once-consumed and explicitly closed retained use for one effect.
Their syntax, fact validation and effect-to-handler mapping remain open.
Neither those examples nor the conditional logical and Lean results establish
soundness or completeness for current Ash, metadata erasure, or general
multi-shot control.

The derivations use an assumed-total fragment: every computation and effect
interpretation under discussion completes normally for its admissible inputs.
This is an external premise, not a property established by current Ash typing.
Internal capacity, host behavior and other external assumptions must be stated
where relevant. The assumption does not turn arbitrary Ash code into proof of
its result type, establish totality for recursion, or justify induction over
cyclic values. See [recursive observation](../../spec/dynamic-semantics.md#observation).

## Current scope and boundaries

The bounded subject contains value and function typing, strict application and
sequencing, ordinary declared effect instances and rows, `perform`, `handle`,
`resume`, and resource-free checked `discard`. It includes nested handlers,
same-instance requests from a clause, and forwarding across a nonmatching
handler. The complete source programs below use closed effect rows; open-row
formation, lacks constraints and partial union are catalogued but are not
claimed proved by the examples.

Source functions have the default allocation requirement even when their
written row is empty. Write `delta` for that exact instance. Arithmetic that
may allocate also contributes `delta`. The examples assume the generated root
provides the default allocator successfully. No rule below silently removes
`delta` from an individual source function. See [row formation and default
allocation](../../spec/static-semantics.md#computation-types-and-effect-rows)
and [initial execution](../../spec/dynamic-semantics.md#initial-configuration).

The first account excludes custom regions and provider effects, cells, Store
retention, hooks, cleanup actions, workers, foreign calls and source-visible
first-class continuations. Exclusion does not declare any of these features
unimportant or change their existing admission rules. In particular, discard in
full Ash may invoke effectful cleanup; the resource-free derivation below does
not transfer to that case without its closing and interpreter premises.
General multiplicity and new control operators remain open rather than being
specified here. The current hidden continuation's admission and nonescape
conditions continue to apply to every executable example.

## Current judgments and logical reading

`GAMMA |- e => A ! epsilon` synthesizes a value type and a row of exact effect
instances; checking uses an expected computation type instead. An exact
instance includes its declaration identity and all instantiated arguments.
Rows are unordered and idempotent requirements, with at most one open tail.
They are not execution traces or handler stacks. See [static
semantics](../../spec/static-semantics.md#kinds-monotypes-and-schemes) and
[computation rows](../../spec/static-semantics.md#computation-types-and-effect-rows).

| Current rule | Established fact | Candidate role |
| --- | --- | --- |
| Effect declaration | Identity and signatures. | Form a signature. |
| Row formation | Well-kinded requirements. | Form a context or index. |
| Literal or variable | Empty expression row. | Introduce no requirement. |
| `perform` | Reply type and requirement. | Request an operation. |
| `let` and application | Union of requirements. | Compose computations. |
| Effect weakening | Checks against larger row. | Enlarge allowed effects. |
| `handle` | Checks clauses; discharges instance. | Interpret a requirement. |
| `resume` | Supplies reply; obtains answer. | Compose with a context. |
| `discard` | Closes captured control. | Close a context. |

Each correspondence has a boundary. A declaration supplies neither laws nor
an interpretation. A row does not identify the runtime handler, and the
`perform` rule selects none. Literal and variable rules do not make function
or data construction allocation-free. Row union does not reorder evaluation;
weakening neither performs nor handles an effect. Handler clauses can introduce
effects, including the same instance. A captured context and its capability
are not ordinary source function values. Full discard can have effects and is
not unrestricted logical weakening.

This is a classification of rule shapes, not an identification with a named
logic. An effect requirement is not itself a proof object or a handler. A
judgment of `A ! epsilon` does not prove `A` without a sound interpretation of
the requirements and the stated termination assumptions.

### Row formation and composition

For the following explanatory rules, `E` is one exact effect instance, `P` and
`Q` are its operation's operand and reply types, and each written union must be
defined under the specification's lacks and open-tail conditions. `OP` is the
authenticated operation-signature registry. The first rule restates the
request rule; the second shows the row-lifting rule for a monomorphic `let`.

```sequent
family effect-computation-shapes:
  Request :=
    OP(E.op) = P -> Q
    GAMMA |- operand ⇐ P ! epsilon
    result_row = epsilon union {E}
    ===>
    GAMMA |- perform E.op operand ⇒ Q ! result_row

  Sequence-Monomorphic :=
    GAMMA |- initializer ⇒ P ! epsilon_1
    GAMMA, x : P |- remainder ⇒ A ! epsilon_2
    result_row = epsilon_1 union epsilon_2
    ===>
    GAMMA |- let x = initializer; remainder ⇒ A ! result_row
```

The sequence rule is a schematic instance of block typing and row lifting; it
does not replace the specification's pattern, generalization or checking
rules. Runtime evaluation enters the initializer before the remainder. A row
does not record the order or number of requests, and equal rows do not prove
that two computations commute.

Effect weakening allows a computation inferred at `A ! epsilon_1` to check at
`A ! epsilon_2` when the former's requirements are included in the latter
under the same tail constraints. This is a checking relation; synthesis retains
the row established by the expression rules. In particular, union is partial
for some open rows and never invents lacks facts. See [row
algebra](../../spec/static-semantics.md#computation-types-and-effect-rows).

### Handler and clause shapes

Let the handled body synthesize `A ! ({E} union rho)`. Every operation of `E`
has a clause checked against the same result type `A` and output row
`epsilon_out`. For an operation `P -> Q`, its clause receives a `P` pattern and
an active resume capability accepting `Q`. The remainder `rho` is included in
`epsilon_out`; direct clause requirements also contribute to that output row.
The specified rule selects the least row satisfying those constraints.

The following is an abbreviated current rule: `clauses_ok` stands for the
specified exhaustive clauses, typing, continuation-use and applicable closing
premises. It is not an additional proof rule.

```sequent
Handle-Shape :=
  GAMMA |- body ⇒ A ! ({E} union rho)
  clauses_ok(GAMMA, E, A, epsilon_out)
  rho subset-of epsilon_out
  ===>
  GAMMA |- handle body with E { clauses } ⇒ A ! epsilon_out
```

This identifies handler interpretation with **conditional discharge**, not
unconditional cancellation. A clause can request the same `E` directly;
that request is outside the selected handler and adds `E` to the handler's
output row. Ordinary return passes through its `A` unchanged; current Ash has
no source return clause. [Handler typing](../../spec/static-semantics.md#effects)
and [execution](../../spec/dynamic-semantics.md#effect-handlers-and-completion)
state the complete rules.

## Delimited contexts: a bounded derivation

Let `K[ ]` be a metalinguistic evaluation context with a hole; it is not an Ash
value or syntax extension. The candidate judgment
`GAMMA |- K : Q => A ! sigma` means that, in the specified local scope, filling
the hole with an already obtained value of type `Q` leaves a computation of
type `A` with remaining row `sigma`. It does not include effects already
performed before capture. The judgment must retain the actual delimiter and
lexical instantiations where those affect selection.

The two following *candidate* rules cover only an empty context and a strict,
monomorphic `let` remainder. `x` is fresh for the surrounding environment;
`body` has no recursive or polymorphic binding introduced by this rule.

```sequent
family simple-contexts:
  Context-Hole :=
    ===>
    GAMMA |- [ ] : Q => Q ! {}

  Context-Let :=
    GAMMA, x : Q |- body ⇒ A ! sigma
    ===>
    GAMMA |- (let x = [ ]; body) : Q => A ! sigma
```

The empty context returns its supplied value. The `let` context first binds
that value and then executes the body. If `GAMMA |- v ⇒ Q ! {}` for the
already available value expression `v`, current block typing gives
`GAMMA |- K[v] ⇒ A ! sigma` for this second case. This local derivation follows
the current block and row-lifting rules; it is not a proof for arbitrary
evaluation contexts.

For an arbitrary hole computation rather than an already obtained value, a
row for the remainder is insufficient. A context can contain an intervening
handler that removes an effect introduced at the hole. A complete judgment
must therefore describe how admissible input rows and exact identities map to
output rows, including partiality and lacks constraints; simply unioning one
fixed `sigma` with every hole row is unsound. It must also describe the
selected handler boundary, clause continuation and the ordering of intervening
handlers. Whether this is a row transformer, a contextual judgment or another
representation remains open.

For an operation `E.op : P -> Q` within a body whose handler answer is `A`,
the operational cut identifies a context that accepts `Q` and eventually
returns `A` to the clause. The candidate typing description is not sufficient
on its own to reconstruct the exact machine cut or establish safe closing.
Those are explicit correspondence obligations, not facts inferred from a row.

## Worked derivation: request and return to a clause

This complete current-Ash program was run with the interpreter and observes
`111 : Int`:

```ash
effect Ask {
    ask : Int -> Int
}

main : Unit -> Int
main () = handle ({
    let value = perform Ask.ask 5
    value + 1
}) with Ask {
    ask input => {
        let result = resume (input * 2)
        result + 100
    }
}
```

The derivation follows the static and dynamic rules:

1. `Ask.ask` has operand and reply type `Int`. The literal `5` has empty
   expression row, so the request synthesizes `Int ! {Ask}`.
2. Under `value : Int`, the remainder `value + 1` synthesizes `Int` and carries
   the default allocation requirement `delta` for arithmetic. The whole
   handled body therefore has `Int ! {Ask, delta}`.
3. The local context at the request is `let value = [ ]; value + 1`. By
   `Context-Let` its input and answer are `Int`, and its remaining row is
   `{delta}`. This describes the remainder; the actual captured segment also
   includes the selected handler boundary and its lexical environment.
4. The clause evaluates `input * 2`, resumes with an `Int`, receives the
   resumed computation's `Int`, and adds `100`. Its outward requirements
   include `delta`. `T-Handle` removes the body's `Ask` and gives the handler
   expression `Int ! {delta}`. The source `main` arrow also includes `delta`.
5. Dynamically, the request supplies `5`. The clause resumes with `10`; the
   restored remainder computes `11`; the clause then computes `111`.

This establishes the stated derivation and observation for this program. It
does not prove that every typing derivation has an equivalent context model.

## Worked derivation: same effect in a clause and deep resumption

This complete program observes `25 : Int`:

```ash
effect Ask {
    ask : Int -> Int
}

main : Unit -> Int
main () = handle {
    handle {
        let first = perform Ask.ask 1
        let second = perform Ask.ask 2
        first + second
    } with Ask {
        ask input => {
            let outer_result = perform Ask.ask input
            resume (outer_result + 1)
        }
    }
} with Ask {
    ask input => resume (input + 10)
}
```

The inner body requires `Ask` and `delta`. The inner clause itself requests
`Ask`, so the inner handler's outward row still includes `Ask` and `delta`.
The outer handler discharges that outward `Ask`; `delta` remains.

The first request reaches the inner handler. Its clause's direct request is
outside that selected inner handler and reaches the outer one: `1` becomes
`11`. The inner clause resumes with `12`. Resumption restores the inner
handler around the saved body, so the second request again reaches it; the
outer handler turns `2` into `12`, and the inner clause resumes with `13`.
The body returns `12 + 13 = 25`.

This example distinguishes three facts: rows are not handler stacks; a direct
request in a selected clause can reach an outer same-instance handler; and
resumption reinstalls the inner handler for later requests in the captured
body. An account that treats the handler clause as always inside its own
handler, or fails to restore the handler on resume, does not describe this run.

## Worked derivation: forwarding across another handler

This complete program observes `111 : Int`:

```ash
effect A {
    a : Int -> Int
}

effect B {
    b : Int -> Int
}

main : Unit -> Int
main () = handle {
    handle {
        let value = perform A.a 1
        perform B.b value
    } with B {
        b input => resume (input + 100)
    }
} with A {
    a input => resume (input + 10)
}
```

The inner `B` handler does not match the first `A` request. The request reaches
the outer `A` handler, which resumes with `11`. Resumption restores the
intervening `B` boundary; the subsequent `B` request is then handled and
returns `111`. The inner handler removes `B` from the body's outward row while
forwarding `A`; the outer handler removes `A`. Arithmetic still requires
`delta`. The specification contains a related [forwarding
derivation](../../spec/dynamic-semantics.md#forwarding-and-deep-resume-effect-001).

## Worked derivation: closing without resumption

In the following resource-free program the captured suffix is abandoned. It
observes `8 : Int`, not `1008 : Int`:

```ash
effect Ask {
    ask : Int -> Int
}

main : Unit -> Int
main () = handle ({
    let value = perform Ask.ask 1
    value + 1000
}) with Ask {
    ask input => {
        let ignored = discard
        input + 7
    }
}
```

The selected clause closes the captured body rather than supplying an `Int`
to its hole. `discard` returns `Unit` to the clause; the clause continues and
returns `1 + 7`. There is no owned resource or cleanup action in this bounded
case. A logical account must distinguish this closing action from returning a
dummy value to the context. Full Ash's close operation includes the additional
ownership and cleanup premises specified in [discard
execution](../../spec/dynamic-semantics.md#effect-handlers-and-completion).

## Two boundary checks

These negative observations prevent two tempting but invalid simplifications.

First, a handler requires its exact instance to be explicitly present in the
handled body's inferred row. This complete program is rejected with
`effect.handler-missing-input`:

```ash
effect Ask {
    ask : Unit -> Int
}

main : Unit -> Int
main () = handle 42 with Ask {
    ask ignored => resume 7
}
```

A metatheoretic equation describing an already-installed handler returning a
value is therefore not automatically an admissible source rewrite around an
effect-free body.

Second, this complete entry is rejected with `entry.main-effects`:

```ash
effect Ask {
    ask : Unit -> Int
}

main : Unit -> Int ! {Ask}
main () = perform Ask.ask ()
```

The row records an outstanding requirement; it is not a handler or proof that
one exists. Both cases were checked with the interpreter. They establish the
named rejections for these examples, not a general soundness theorem.

## Candidate interpretations

### Contextual modal account

Write `M_epsilon A` only as metalinguistic notation for an `A`-producing
computation with requirements bounded by `epsilon`. This is not a current
source type constructor. Row weakening and composition suggest rules on that
index. A handler may be interpreted as relating the body's requirement
context to the clause's residual context.

Zyuzin and Nanevski's [Contextual Modal Types for Algebraic Effects and
Handlers](https://arxiv.org/abs/2103.02976) studies effects as contextual modal
types and handlers as witnesses between contexts in its own calculus. The
comparison must establish how Ash's exact identities, open rows, lack of a
source return clause, clause context and delimited control map to that
calculus. A superficial resemblance of `A ! epsilon` to a modal type is not a
translation or an Ash soundness result.

### Delimited control and CPS

The operational cut provides a candidate account in terms of a delimiter and
a context with a hole. The selected handler's clause runs outside that handler;
resuming restores the selected handler and intervening boundaries. A CPS view
can make the input `Q`, boundary answer `A` and residual requirements explicit.
It must also preserve clause work before and after resume, direct clause
requests and resource-free discard.

The following separate current-Ash program manually passes an ordinary
continuation to an interface method. It observes `111 : Int`, like the first
handled program above:

```ash
interface AskMethod<A, B> {
    request : (A, A -> B) -> B
}

impl AskMethod<Int, Int> {
    request (input, continuation) = {
        let result = continuation(input * 2)
        result + 100
    }
}

main : Unit -> Int
main () = {
    let continuation : Int -> Int = fn(value) {
        value + 1
    }
    request(5, continuation)
}
```

Here the explicit `continuation` represents the first program's local
remainder, and the selected method represents its clause. The method calls the
continuation with `10`, receives `11`, and adds `100`. The ordinary function
and tuple construction retain their actual allocation requirements. This
manually written program does not implement general request capture, handler
installation, exact dispatch or discard. Matching the result establishes a
bounded comparison, not a general typed translation or equivalence.

Piróg, Polesiuk and Sieczkowski establish [typed relationships between
particular effect-handler and delimited-control
calculi](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2019.30),
including polymorphism conditions. That result motivates comparison of
`shift`/`reset` and `shift0`/`reset0` variants; it does not establish that any
one is equivalent to current Ash. Current Ash's rank-1 surface restrictions
also prevent assuming every polymorphic encoding transfers. See [rank-1
restrictions](../../spec/static-semantics.md#inference-and-rank-1-restrictions).

### Algebraic operation trees

A third metalinguistic view treats a computation as a return or an operation
request carrying a continuation. For the bounded resource-free deep-handler
case, one can read a handled matching request as running its clause with a
resumption that reinstalls the handler around the remainder. A nonmatching
request is forwarded with a remainder that reinstalls the intervening handler.
These are descriptive equations for the modeled execution, not unrestricted
source rewrites or established Ash equivalences.

Plotkin and Pretnar's [Handling Algebraic
Effects](https://arxiv.org/abs/1312.1399) supplies a comparison between
handlers and models of an algebraic theory. Ash effect declarations currently
provide signatures, not arbitrary equational laws. Inferring commutation or
handler-distribution equations merely from a row or signature would therefore
exceed the evidence. [DN-0032](DN-0032-algebra-of-scoped-resource-composition.md#providers-interpret-handlers-delimit)
records related candidate equations and their conditions.

## Implementation correspondence and simplification

The logical model must be compared with the full source-to-execution path for
its stated fragment. Current elaboration retains typed Core, exact effect and
operation identities, and private control summaries; linked Core validation
independently checks effect rows, handlers and their control obligations. See
[effect lowering](../../spec/elaboration.md#effect-core-lowering) and the
[validation boundary](../../spec/elaboration.md#validation-boundary).

A candidate simplifies the compiler only if it explains what information is
established at a boundary, how it composes at each consumer, and which
existing required reconstruction it can replace while preserving validation.
One equation or a successful CPS example does not establish that result.
Implementation size, checking complexity and diagnostic quality remain
unmeasured. No runtime representation is selected by this note.

The existing [one-shot formalization](direct-effects/one-shot/README.md) proves
results for its stated annotated models and premises. It supplies bounded
control evidence but no general simulation from all current Ash source or
validated Core. Its admission and proof assumptions must be retained in any
transfer; this note does not claim that its results prove the proposed logical
judgment.

## Evidence, comparisons and open obligations

The five positive programs above were executed with a freshly built offline
`ash` binary from checkout `23cd78480942`. In order they produce `111`, `25`,
`111`, `8` and `111`. The two negative programs produced the reasons named
above. These finite observations support the derivations; they are not proofs
of equivalence, termination, or compiler correctness. The examples are complete
programs and can be saved as individual `.ash` files and run with `ash FILE`.

The [six-point investigation](effects-logic/correspondence.md) works through
the following obligations and records which arguments remain conditional or
unproved. Establishing the whole bounded correspondence still requires:

1. Define context formation and plugging for every in-scope strict frame and
   nested handler, including exact instances and partial open-row operations.
2. Derive request selection, forwarding, resume and resource-free close from
   those judgments, preserving the actual delimiter and clause continuation.
3. State and prove preservation or an appropriate simulation against the
   specified transitions, with observations for results, requests, handler
   selection and order. Make totality and host assumptions explicit.
4. Compare modal, delimited-control/CPS and operation-tree presentations using
   the same derivations and counterexamples; distinguish translations from
   observational equivalence and require the necessary polymorphism explicitly.
5. Determine whether established judgments can cross a checked call or module
   boundary without reopening the callee, and what the independent validator
   must verify. Preserve current checks until their consumers are covered.
6. Reintroduce effectful cleanup and resource dependencies as separate cases;
   neither the row nor the resource-free discard case establishes them.

Open questions include whether the context judgment needs a row transformer or
a more general interpreter context; whether the modal and control accounts can
share one judgment; how exact matching and handler nesting are represented;
and what extra evidence, if any, interfaces would need to witness these rules.
No proof, prototype retention decision, compiler replacement or language
extension is selected by this draft.

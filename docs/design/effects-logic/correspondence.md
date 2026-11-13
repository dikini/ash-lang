# Effect and Context Correspondence: Six-Point Investigation

This is supporting evidence for [DN-0064](../DN-0064-logical-account-of-ash-effects.md).
It works through that note's six correspondence questions. Candidate judgments
and observations below do not change Ash semantics or authorize implementation.
The [specification](../../../spec/README.md) is authoritative.

The [target judgment and control rules](target-and-rules.md) fix the proposed
forward-simulation target, instrumented observations, and context/handler rule
schemas. Their remaining premises and proof obligations are stated there. The
[credibility assessment](credibility-assessment.md) compares the proposed
account with these cases and records its current design confidence.

The investigation yields a conditional frame-composition argument and a
kernel-checked finite-list selection lemma. It does **not** prove preservation
or a simulation for the whole Ash fragment. In particular, correspondence
between the list model and Ash selection, a reusable residual-interface
producer, and its correspondence to validated Core are still missing. Each
section states what it establishes and what it leaves conditional.

## 1. Context formation, plugging and rows

### Subjects

Let `F` denote one pending evaluation frame, `K` an ordered sequence of such
frames from innermost to outermost, and `K[e]` metanotation for plugging a
computation into the sequence. For this account, each frame description must
identify its checked source or Core origin, applicable lexical environment,
type and row instantiation, and any saved values. It is not in general
expressible as an Ash source context: a saved runtime value need not be
reconstructible as a source expression without re-evaluation.

Write `T_F(r) = s` for a **partial static relation**: when a computation at the
hole has the required input type and row `r`, this frame admits the composition
with output row `s`, under its recorded type, scope and row premises. It is
candidate metanotation, not a new Ash type. Different outcomes or unresolved
conditions must be retained as guarded cases, not guessed into one equation.
`delta` is the canonical default allocation instance. The row equations below
apply only when the existing partial unions and lacks checks succeed.

- **Empty context:** the hole returns `Q`; `T(r) = r`.
- **`let p = [ ]; body`:** the hole result matches `p`, and `body` is checked
  with its binders; the output is `r union row(body)`.
- **Function position `[ ] arg`:** the hole returns a function and the
  argument remains pending; the output is `(r union row(arg)) union latent`.
- **Argument position `f [ ]`:** `f` is an already obtained function value;
  the output is `r union latent`.
- **Primitive operand:** the other strict operand and primitive step remain
  pending as applicable; the output is `r` union their specified requirements.
- **Tuple field:** later fields and tuple construction remain; the output is
  `r` union the later field rows and `{delta}`.
- **Match scrutinee:** one checked arm runs after the scrutinee; the output is
  `r` union the checked arm-row join.
- **`perform I.op [ ]`:** the operand returns the operation's parameter; the
  output is `r union {I}`.
- **`resume [ ]`:** the reply enters an active clause capability; the output
  is the checked row `eta`, provided `r` weakens to `eta`.
- **`handle [ ] with I`:** the original body and all clauses satisfy the
  handler rule; the output is the least admitted row described below.

The function-position rule retains the function's complete arrow type, including
`latent`; its type must be established before selecting the applicable result
row. In the argument-position rule the callable has already been evaluated, so
its earlier effects do not execute again. The tuple and primitive rows describe
the pending suffix; a source expression that produced an already saved prefix
may itself have performed effects. A match joins all statically possible arm
rows even though one arm executes. An application beta step enters the
callable's checked body under its captured environment; its contract supplies
that body and its latent row. Function materialization and tuple construction
retain the specified default allocation requirements. These entries summarize
the [source typing](../../../spec/static-semantics.md#functions-and-application),
[row lifting](../../../spec/static-semantics.md#row-lifting-for-existing-expression-rules),
[binding and application execution](../../../spec/dynamic-semantics.md#bindings),
and [match execution](../../../spec/dynamic-semantics.md#tuples-constructors-and-matches).

For a handler, the relation is more than removal of a set member. The original
body must establish `r = {I} union rho`; clauses must check against a shared
answer and output row `eta`; and `rho` must weaken to `eta`. The specified
output is the least `eta` satisfying those premises and the clauses' direct
requirements. A clause that requests `I` can therefore make `I` part of `eta`.
For open rows, each union, removal and weakening remains subject to its actual
tail identity and established lacks facts. This is the [current handler
rule](../../../spec/static-semantics.md#effects), not a newly defined solver.

### Conditional plugging result

For a sequence of frames `F_1, ..., F_n` in inner-to-outer order, define its
candidate relation by composition: apply `T_F1` to the hole's row, then
`T_F2` to that result, and so on. Suppose each local relation is established
by the corresponding checked frame rule, every intermediate type, lexical
scope and row premise fits, and the composed operations are defined. Then the
composed row and result type follow by induction on the finite frame sequence:
the empty sequence is the identity; the inductive step applies the next
frame's established rule to the previous result.

This is a proof of the *composition principle under those premises*. It does
not prove that such a relation can be produced for every dynamic frame from
today's retained metadata, that open-row constraints are always decidable, or
that a source expression is obtained by printing a runtime frame sequence.
Pattern typing, closure environments, branch joins, possible requests,
handler admission and allocation are part of the local premises, not supplied
by the induction itself.

### Installed boundary versus source formation

There is an important boundary between source formation and runtime plugging.
In DN-0064's first example, the original handler body contains `Ask`, but
after its request the saved suffix `value + 1` has row `{delta}`. The handler
remains installed around that suffix on resume. Reconstructing and rechecking
`handle (value + 1) with Ask { ... }` as a new source expression would fail
because that new body does not explicitly contain `Ask` in its synthesized
row. The original checked handler nevertheless remains a valid runtime frame.

Thus a context proof must carry the **original handler admission and residual
control facts** across the step. It cannot require every runtime frame to be
re-admitted by treating its current residual as a fresh source handler. This
does not weaken source admission; it distinguishes a validated active boundary
from a newly written one.

## 2. Selection, forwarding, resumption and close

### A finite selection lemma

Consider a finite sequence of ordinary source-handler and non-interpreting
frames, already instantiated at a runtime request's exact instance `I`.
Assume the selected handler has a clause for the authenticated operation and
that builtin and foreign interpretation boundaries are outside this lemma.
A source boundary accepts exactly when its instantiated effect identity and
all argument types equal `I`. Write the sequence as `inner ++ [H] ++ outer`,
where `H` is the selected *occurrence*, not merely a possibly repeated handler
declaration identity.

**Claim.** If some boundary accepts, there is a unique least index `j` of an
accepting occurrence. The sequence has a unique split at `j`; every element of
`inner` passes this request and `H` accepts. If no boundary accepts, the entire
sequence is crossed and the request remains outward.

**Proof.** A nonempty finite set of accepting positions has a least element
`j`. Any earlier accepting element would contradict minimality, so every
earlier frame passes. The list positions uniquely determine its prefix, the
occurrence at `j`, and its suffix. If another split claimed a different first
accepting position `k`, either `k < j` or `j < k`, contradicting the claimed
nonacceptance of the corresponding prefix. If no position accepts, every
position passes. This is ordinary finite-list reasoning; it is not a proof of
the compiler's implementation of `select_nearest`.

At runtime this split matches the source-handler case of
[`E-Request-Select`](../../../spec/dynamic-semantics.md#effect-handlers-and-completion):
`inner` and `H` move into the selected capture, and the clause runs outside
them. A request issued directly in that clause considers locally introduced
boundaries and then `outer`; it does not see the moved `H` until resumption.
For a symbolic generic context, equality may be undecided before substitution.
The static analysis must preserve both feasible cases rather than turn
unknown equality into inequality. An actual runtime selection uses the actual
instantiations. The existing [nearest-boundary
analysis](../effects-resources/first-slice-nearest-boundary-judgments.md)
states the corresponding coverage obligation.

### Bounded selection proof experiment

Question: can a finite, instantiated source-handler stack search be shown to
return precisely a nearest accepting occurrence, including its crossed prefix
and outside suffix? The comparison is the finite selection lemma above and the
source-handler case of the specified request step. A successful check must
establish soundness and completeness of the split and uniqueness of its
position for the stated abstract list model, without admitted proof holes or
new axioms. The model excludes builtin and native selection, static uncertainty,
runtime payloads and resource ownership. It is not compiler correspondence.

Retain a self-contained checked Lean file as bounded design evidence only if
those claims check; otherwise discard the scratch model and record the failed
or unresolved claim here. A checked list lemma does not authorize product
implementation or retire any existing Ash check.

[Selection.lean](Selection.lean) is the retained model. It defines a finite
list relation for selecting the first frame satisfying a Boolean predicate.
`sound` proves the returned prefix, match and suffix satisfy the stated split;
`complete` proves that such a split yields a selection; `exists_of_member`
proves a selection exists when any frame matches; `none_when_no_match` rules
out a selection when all frames pass; and `unique` proves the selected split
is unique. The declarations contain no proof holes or custom axioms. Lean's
axiom report lists only `propext` and `Quot.sound` for these theorems.

Reproduce the file check with the existing pinned Lean toolchain:

```sh
cd docs/design/retained-control
lean ../effects-logic/Selection.lean
```

The abstract Boolean predicate stands for an already instantiated decision.
The file does not prove that Ash's actual matching function, operation
registry, saved lexical substitutions or evaluator implement that predicate
and list relation. Static generic uncertainty and builtin and native
interpretations are outside the model.

### Restoration and resource-free close

Let `inner ++ [H]` be the selected capture. Let the live clause context consist
of `clause_prefix ++ [Clause(owner, live)] ++ outer`, again innermost first.
When the actual reply has the operation's result type, the specified resume
step restores the capture ahead of the clause continuation:

```text
inner ++ [H] ++ clause_prefix ++ [Clause(owner, consumed)] ++ outer
```

The equation follows by expanding the specified `restore` step on that exact
split. It preserves the order of the crossed frames, places `H` back around
the remainder, and leaves the clause continuation after it. A later request
is selected against its *then-current* context; the equation does not promise
that every later request chooses the same boundary.

Discard uses a different transition: it closes the owned capture and returns
`Unit` to `clause_prefix`, without entering the saved body. In the present
resource-free comparison, no cleanup or cell action is invoked, but nested
live clause captures and their completion dispositions cannot be ignored.
The actual close relation and admission remain those of the specification.

### Reply type is not answer type

The following complete program observes `true : Bool`:

```ash
effect Ask {
    ask : Unit -> Int
}

main : Unit -> Bool
main () = handle ({
    let value = perform Ask.ask ()
    value == 42
}) with Ask {
    ask ignored => resume 42
}
```

The request reply is `Int`; the captured context compares it and returns
`Bool`; `resume 42` therefore has the handler answer `Bool`. A proposed
context or CPS contract that identifies reply and answer types cannot express
this valid case.

### Exact arguments remain part of the identity

This complete program observes `(1, true) : (Int, Bool)`:

```ash
effect Ask<T> {
    ask : Unit -> T
}

main : Unit -> (Int, Bool)
main () = handle {
    handle {
        (perform Ask<Int>.ask (), perform Ask<Bool>.ask ())
    } with Ask<Int> {
        ask ignored => resume 1
    }
} with Ask<Bool> {
    ask ignored => resume true
}
```

The inner handler removes `Ask<Int>` and forwards `Ask<Bool>`; the outer one
handles the latter. A generic handler for `Ask<T>` may coincide with another
instance after specialization; distinct type variables alone do not establish
inequality. The current focused tests
`open_row_union_requires_an_existing_lacks_fact` and
`generic_local_discard_closes_owned_clauses_when_type_parameters_coincide`
exercise those separate static constraints.

## 3. Correspondence and preservation argument

Use an *instrumented* observation sequence with request instance and operation,
selected boundary occurrence, resume or close event, and normal result.
These are metalevel observations for comparison; the specification does not
promise that source code can observe every handler identity. Keep the concrete
effect events in order. The generated default allocator may be hidden only
under the explicit comparison premise that its admitted execution succeeds and
that its hidden steps have no observations relevant to the result being
compared. No source or Core rule removes `delta` on that basis.

For the selected fragment, the following local cases follow directly from the
specified transitions and the finite selection lemma above:

| Transition | Matching context observation |
| --- | --- |
| Enter a handler | Add its instantiated boundary. |
| Evaluate a request operand | Push and consume its request frame. |
| Select a source handler | Split at the nearest accepting occurrence. |
| Enter the clause | Move the prefix and boundary into the capture. |
| Resume a reply | Restore the capture before clause continuation. |
| Return from the handled body | Remove the boundary; pass on the value. |
| Discard a resource-free capture | Close it without entering its suffix. |

For `resume`, the current typing rules yield a local type correspondence. If
the selected operation has result `Q`, its clause has handler answer `A` and
output row `eta`, and the supplied reply checks as `Q ! r` with `r` weakening
to `eta`, then `T-Resume` checks the resume expression as `A ! eta`. The
handler rule checks that clause against the same `A ! eta`. The restoration
equation explains where the reply and answer flow at runtime. This argument
uses the actual selected operation and clause premises; it does not prove that
an arbitrary machine state has a well-typed capture.

For `discard`, the table assumes the actual admission and close premises,
including contained live clause captures. It does not derive safe closing from
a type or row alone.

A full preservation or simulation theorem remains **unproved**. It requires a
defined abstract state relation for environments, saved values, instantiated
types and rows, source/Core origins, all listed strict frames and the
allocation abstraction; a case for each transition; and a proof that the
relation covers every accepted program in the claimed fragment. The local
table does not establish those premises or arbitrary expression reduction.
The existing [annotated one-shot model](../direct-effects/one-shot/README.md)
has its own proved scope and does not supply this theorem for all current Core.
The assumption that selected programs are total is not a substitute for the
missing simulation.

## 4. Compare the three accounts on the same cases

The accounts suggest the following readings of the same observations:

- **Request and reply:** modal contexts make an operation available; control
  captures a `Q`-accepting remainder; an operation-tree node carries that
  continuation.
- **Work after resume:** modal handling composes the remainder and clause;
  control returns the answer to the clause; a tree interpretation handles the
  continuation before continuing the clause.
- **Same effect in a clause:** the modal clause has an outward context; the
  selected control delimiter is absent; the tree account interprets clause
  work outside that handler.
- **Forward a different effect:** the modal account preserves the residual
  requirement; control restores the crossed boundary; a tree account forwards
  the node with a handled continuation.
- **Resource-free discard:** each account needs an explicit close condition;
  simply omitting a continuation call does not establish the full close rule.

These are candidate readings, not completed translations. In particular,
[ECMTT](https://arxiv.org/html/2103.02976) has a boxed computation type and
explicit handling forms; Ash's row annotates a computation judgment and its
handlers are lexical. A mapping must establish introduction and elimination
and their behavior rather than equating the notations.

The [typed handler/control comparison](https://drops.dagstuhl.de/storage/00lipics/lipics-vol131-fscd2019/LIPIcs.FSCD.2019.30/LIPIcs.FSCD.2019.30.pdf)
uses operation-local polymorphism and a polymorphic control-effect account in
its translations. Current Ash instead has effect-declaration parameters and
exactly instantiated instances; operations have no independent local type
parameters. `Ask<Int>` and `Ask<Bool>` above are distinct instances, not one
operation whose reply is locally quantified. This does not prove a translation
impossible, but it invalidates direct transfer of the paper's general result.

Likewise, an ordinary function `Q -> A` can describe one explicitly written
continuation, as in DN-0064's `111` comparison. That example does not translate
an arbitrary current Ash handler, establish equivalence of handler contexts,
or establish that necessary open-row and answer polymorphism is expressible.
The [operation-tree account](https://arxiv.org/abs/1312.1399) provides another
semantics to compare; a signature is not by itself a declared equational
theory. General translations and observational equivalence remain unproved.

## 5. Checked calls, module boundaries and validation

The following two files are a complete program. Both exported functions have
the same written result type and effect row. Save the first as `library.ash`:

```ash
pub effect Ask {
    ask : Unit -> Int
}

pub first : Unit -> Int ! {Ask}
first () = match true {
    true => 1
    false => perform Ask.ask ()
}

pub second : Unit -> Int ! {Ask}
second () = perform Ask.ask ()
```

Save this sibling as the entry file. It observes `(2, 42) : (Int, Int)`:

```ash
import library (Ask, first, second)

main : Unit -> (Int, Int)
main () = {
    let left = handle {
        let value = first()
        value + 1
    } with Ask {
        ask ignored => {
            let finished = discard
            42
        }
    }
    let right = handle {
        let value = second()
        value + 1
    } with Ask {
        ask ignored => {
            let finished = discard
            42
        }
    }
    (left, right)
}
```

The first function's statically covered false arm contributes `Ask` to its
row, although its actual call takes the true arm and returns `1`; the caller's
suffix then returns `2`. The second actually requests `Ask`, so the handler
discards the suffix and returns `42`. Both source arrows also include
`delta`. The example proves, for these programs, that the same public type and
row do not determine whether a request occurs or which residual is captured.
It does not prove that a conservative reusable contract cannot cover both.

Current module checking publishes checked lowerings and private control
summaries. Importers specialize those summaries without reopening a checked
dependency's source body. The summaries contain callable graph information;
the existing later analysis may traverse it, and linked Core validation
reconstructs relevant control obligations. See [effect Core
lowering](../../../spec/elaboration.md#effect-core-lowering),
[Core validation](../../../spec/elaboration.md#validation-boundary), and the
[current summary representation](../../../src/core/capture.rs).

To reuse a judgment without that reconstruction, its producer must establish
a covering contract for possible requests, their actual payload and lexical
instantiation, and the residual relative to a later delimiter. A consumer
must compose that contract with the new caller and handler and retain unknown
cases. The first producer, finite representation for recursive or unbounded
behavior, specialization and independent validation are not yet established.
The existing [request/capture investigation](../effects-resources/first-slice-request-capture-judgments.md#general-residual-interface-remaining-producer-gap)
records the same producer gap. The present two-file example does not close it.

## 6. Cleanup and resource dependencies

### A surviving interpreter during discard

This complete program observes `107 : Int`. The outer `Audit` handler survives
the `Ask` capture. Closing the capture invokes the action; its request resumes
the close and then the `Audit` clause adds `100` to the final result:

```ash
effect Ask {
    ask : Unit -> Int
}

effect Audit {
    mark : Unit -> Unit
}

main : Unit -> Int
main () = handle {
    handle {
        let action : Unit -> Unit ! {Audit} = fn(ignored) {
            perform Audit.mark ()
        }
        cleanup action {
            let value = perform Ask.ask ()
            value + 1000
        }
    } with Ask {
        ask ignored => {
            let finished = discard
            7
        }
    }
} with Audit {
    mark ignored => {
        let result = resume ()
        result + 100
    }
}
```

The captured body suffix `value + 1000` does not run. The owned cleanup action
does run before the `Ask` clause finishes. Its `Audit` requirement is a
closing requirement; the surviving boundary interprets it.

### A removed interpreter is not replaced by an outer one

The following complete program is rejected with `effect.cleanup-context`.
The cleanup action is inside the inner `Audit` handler; that boundary would be
removed by the outer `Ask` discard. An outer `Audit` handler exists, and the
subsequent `perform` ensures its effect is required, but it cannot silently
replace the removed interpreter needed by the cleanup action:

```ash
effect Ask {
    ask : Unit -> Int
}

effect Audit {
    mark : Unit -> Unit
}

main : Unit -> Int
main () = handle {
    let result = handle {
        handle {
            let action : Unit -> Unit ! {Audit} = fn(ignored) {
                perform Audit.mark ()
            }
            cleanup action {
                let value = perform Ask.ask ()
                value + 1000
            }
        } with Audit {
            mark ignored => resume ()
        }
    } with Ask {
        ask ignored => {
            let finished = discard
            7
        }
    }
    let marker = perform Audit.mark ()
    result
} with Audit {
    mark ignored => resume ()
}
```

For a cleanup action, the row `{Audit}` cannot say which lexical interpreter
is required or whether it survives a cut. The current rule checks actual
transitive action requirements and the interpreter at the action's closing
position; a missing or removed necessary interpreter remains a rejection.
See [cleanup admission](../../../spec/static-semantics.md#scoped-cleanup-actions).

### A closure's dependency is not visible in its ordinary arrow

This complete program is rejected with `type.resource-escape`:

```ash
import @builtin.generic_cell as Cell

main : Unit -> (Unit -> Int)
main () = resource Cell.Cell<R,Int> c = 41 {
    let value : Unit -> Int = fn(ignored) {
        let held = c
        7
    }
    value
}
```

Replacing `let held = c` with `let held = 41` is admitted and observes a
function of the same ordinary arrow type. The rejected closure retains access
to the scoped cell; the other does not. The arrow and its effect row alone do
not establish that the closure's stored dependencies survive the boundary.
An independent cell snapshot can escape; a closure retaining live access
cannot. [Generic cell admission](../../../spec/static-semantics.md#generic-cell-foundation)
states the full rules.

Together these examples require any proposed extension of the context account
to carry at least: actual activation and dependency facts for values crossing
a scope; the particular owned capture and pending completion phases; the
cleanup action's effects and transitive interpreter requirements; and the
ordered surviving context at each close position. Normal return, capture,
resume and discard compose those facts differently. Naming such facts does not
prove a general certificate producer, preservation theorem or source-to-Core
correspondence. The existing [cleanup rules study](../effects-resources/first-slice-close-rules.md)
and [resource rules study](../effects-resources/first-slice-resource-rules.md)
retain their own detailed gaps.

## Verification and remaining boundary

At checkout `23cd78480942`, the single-file examples above and the two-file
module example were checked with the current `ash` interpreter. The two
negative source programs produced their stated reason codes. The focused
Rust tests `open_row_union_requires_an_existing_lacks_fact` and
`generic_local_discard_closes_owned_clauses_when_type_parameters_coincide`
passed. These observations do not prove a universal theorem.

The Lean selection proof, the two focused Rust tests and the observed programs
are separate evidence with the boundaries above. The six questions have
concrete derivations, counterexamples and identified premises. The complete
logical correspondence is not established: a complete dynamic-frame formation
and plugging theorem, a full source/Core simulation, general modal and control
translations, a compositional residual producer, and resource/cleanup
preservation all remain open. Current checks and the independent validation
boundary remain in force.

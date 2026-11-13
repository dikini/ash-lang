# Effects and Resources: Syntax Sugar and DX Follow-up

- Status: exploring; separate from base implementation
- Related: [DN-0063](../DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [CP-0032](../../proposals/CP-0032-row-indexed-handler-contexts.md),
  [TASK-0066](../../tasks/TASK-0066-effects-resources-syntax-and-dx.md),
  [DN-0062](../DN-0062-hygienic-surface-macros.md).

> On 2026-11-05 the user separated syntax sugar and DX from the common
> effects/resource foundation. This former companion retains candidate
> source/target examples and expansion requirements. It is not a second base
> design, accepted source transition or implementation authorization.

The ordinary-arrow CPS examples below retain an earlier bounded composition
alternative. The later [subject-indexed witness exploration](../effects-logic/interface-witness-examples.md)
separates proposition facts from callable methods and uses an explicit
compiler-controlled continuation capability. Ordinary interface method types
alone establish neither effect identity, handler selection nor captured-control
authority. The examples here do not supply that later mapping or prove its
contracts. CP-0032 remains proposed; neither exploration changes current Ash.

## Purpose and scope

The base [CP-0032](../../proposals/CP-0032-row-indexed-handler-contexts.md) follows
the shared DN-0063 design and must work through explicit Ash interfaces,
functions and continuations. This follow-up can provide convenient surface
forms over its demonstrated contracts. It cannot add missing ownership,
continuation, resource or completion guarantees by expanding syntax.

Keep effect declarations, `perform`, `handle`, `resume` and `discard` as
candidate sugar. Resource notation such as `let mut` must use the same base
operations and lexical service contracts. Authors may instead write the
ordinary form directly. No worker/`Comp` API or context-dependent second form
of an ordinary function is introduced.

The base's ordinary diagnostics and provenance remain required independently.
This follow-up owns explanations in terms of the sugar: expansion roles,
source-oriented contract messages, causal spans and equivalent manual forms.
Base implementation and acceptance do not depend on completing that DX.

## Current behavior and intended change

Current [effect rules](../../../spec/static-semantics.md#effects) and
[execution](../../../spec/dynamic-semantics.md#effect-handlers-and-completion)
remain normative. The library foundation's explicit lexical service selection
does not itself change source nearest-handler selection or structural control
rules. A later source proposal must specify the mapping and deliberate losses.
The earlier installation-time handler-clause context is still a candidate for
that source transition, not a semantic change delivered by the base.

The earlier effects delivery acknowledged a one-shot checking gap. Neither
this follow-up nor ordinary function types resolve that gap, establish
nonescape, or cause disposal when a continuation is ignored. The base owns
the general scope, dependency and completion contracts and identifies any
retained restriction before they can be used by sugar.

### Effect declaration change

The previous companion proposed requiring nonempty, used effect parameters.
That source restriction and its migration remain candidates for the separate
source proposal. They are not needed merely to author a CPS interface, are not
base acceptance criteria, and must be justified against the chosen expansion.
Parameterless effects below illustrate current Ash, not an accepted future
formation rule. General interface requirements written in explicit Ash remain
the base mechanism; their future effect-declaration spelling belongs here.

## A worked example

This current Ash program evaluates to `111 : Int`:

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

The request supplies `5`. The clause resumes with `10`; the remaining body
adds `1` and returns `11` to the clause. The clause then adds `100`.

The following separate Ash program manually writes the corresponding interface
call and continuation. It also evaluates to `111 : Int`:

```ash
interface Ask<A, B> {
    ask : (A, A -> B) -> B
}

resume_control<A, B, E : EffectRow> : (A -> B ! {| E}, A) -> B ! {| E}
resume_control (k, value) = k(value)

perform_control<P, Q, R, E : EffectRow> : ((P, Q -> R ! {| E}) -> R ! {| E}, P, Q -> R ! {| E}) -> R ! {| E}
perform_control (operation, argument, k) = operation(argument, k)

discard_control<A, B, E : EffectRow, F : EffectRow> : (A -> B ! {| E}, Unit -> Unit ! {| F}) -> Unit ! {| F}
discard_control (k, complete) = complete(())

impl Ask<Int, Int> {
    ask (input, k) = {
        let result = resume_control(k, input * 2)
        result + 100
    }
}

main : Unit -> Int
main () = {
    let k : Int -> Int = fn(value) {
        value + 1
    }
    perform_control(ask, 5, k)
}
```

Here `k` is the rest of the handled body. `perform_control` applies the
selected interface method, and `resume_control` calls `k`. The implementation
can use the returned `Int` before returning its own result. The example
manually constructs `k` and uses a global implementation; it does not itself
elaborate an arbitrary request or install a local handler.
Its two-input `perform_control` and method show only resume composition. The
base design must establish the complete scope and completion contract; this
example does not select compiler-only request-owner evidence.

`discard_control` is included to show the proposed generic call shape. Its
`complete` argument is explicitly supplied; the program does not exercise
it. Current Ash does not establish that an arbitrary function passed as
`complete` corresponds to `k`, nor does that library definition by itself
invoke the existing structural discard operation.

### A request inside a separately checked function

The source function `get` performs `Ask`, adds one to the response, and
returns to its caller. Its caller doubles the result inside the handler:

```ash
effect Ask {
    ask : Int -> Int
}

get : Int -> Int ! {Ask}
get input = {
    let value = perform Ask.ask input
    value + 1
}

main : Unit -> Int
main () = handle ({
    let result = get 5
    result * 2
}) with Ask {
    ask input => resume (input * 2)
}
```

The following interface program illustrates explicit continuation composition
using current Ash:

```ash
interface Ask<A, B> {
    ask : (A, A -> B) -> B
}

perform_control<P, Q, R, E : EffectRow> : ((P, Q -> R ! {| E}) -> R ! {| E}, P, Q -> R ! {| E}) -> R ! {| E}
perform_control (operation, argument, k) = operation(argument, k)

impl Ask<Int, Int> {
    ask (input, k) = k(input * 2)
}

get<R> : (Int, Int -> R) -> R where Ask<Int, R>
get (input, after) = {
    let k : Int -> R = fn(value) {
        after(value + 1)
    }
    perform_control(ask, input, k)
}

main : Unit -> Int
main () = {
    let after : Int -> Int = fn(result) {
        result * 2
    }
    get(5, after)
}
```

Both programs evaluate to `22 : Int`. The manually written `get` receives
`after`, its caller's remaining computation, and requires `Ask<Int, R>`
evidence. Its `k` first adds one, then calls `after`. It passes that
composed function to the operation. The implementation supplies `10` to
`k`, which computes `(10 + 1) * 2`.

The caller supplies its established continuation and interface evidence; it
does not reopen or recheck `get`. The answer type `R` and the evidence
requirement cross this manually written boundary. The example uses an empty
outward row and one handler. This ordinary composition is the baseline for the
revision; it does not require a computation wrapper or a separate `bind`.
The general source-to-Core boundary still needs to state which ordinary
contracts each use must establish.

### One implementation and two handler values

An effectful function can be called with different installed handlers for the
same effect. This current Ash program evaluates to `13 : Int`:

```ash
effect Ask {
    ask : Int -> Int
}

get : Int -> Int ! {Ask}
get value = {
    let answer = perform Ask.ask value
    answer + 1
}

main : Unit -> Int
main () = handle ({
    let outer = get 0
    let inner = handle (get 0) with Ask {
        ask value => resume (value + 10)
    }
    outer + inner
}) with Ask {
    ask value => resume (value + 1)
}
```

The following manually elaborated interface program also evaluates to
`13 : Int`. Both handler values use the same implementation:

```ash
newtype AskHandler = AskHandler(Int)

interface Ask<H, R> {
    ask : (H, Int, Int -> R) -> R
}

impl<R> Ask<AskHandler, R> {
    ask (AskHandler(amount), value, k) = k(value + amount)
}

get<H, R> : (H, Int, Int -> R) -> R where Ask<H, R>
get (handler, value, after) = {
    let k : Int -> R = fn(answer) {
        after(answer + 1)
    }
    ask(handler, value, k)
}

main : Unit -> Int
main () = {
    let outer_handler = AskHandler(1)
    let inner_handler = AskHandler(10)

    let after_outer : Int -> Int = fn(outer) {
        let after_inner : Int -> Int = fn(value) {
            value
        }
        let inner = get(inner_handler, 0, after_inner)
        outer + inner
    }

    get(outer_handler, 0, after_outer)
}
```

The outer call supplies `AskHandler(1)` and the inner call supplies
`AskHandler(10)`. The same `Ask<AskHandler, R>` implementation uses the value
passed to that call. The manually written `get` adds one to the answer and
then calls the continuation supplied by its caller. This example demonstrates
handler-value passing and continuation composition. It is bounded evidence,
not a general account of effect rows and handler boundaries.

### Discard

For comparison, this current Ash handler discards its captured computation:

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
        let _ = discard
        input + 100
    }
}
```

It evaluates to `105 : Int`: `value + 1` is not run, and the clause continues
after discard. A later expansion must preserve its admitted behavior through
the base's accepted completion contract. This current observation does not
select the old owned-close bridge as the required implementation.

## Operation and handler contracts

Use the base proposal's
[ordinary operation contracts](../../proposals/CP-0032-row-indexed-handler-contexts.md#ordinary-operation-and-callable-contracts)
and [completion rules](../../proposals/CP-0032-row-indexed-handler-contexts.md#completion-and-usage)
as the only foundation. The examples above establish bounded composition;
they omit the general lifetime/completion premises still to be settled there.
Do not treat their reduced signatures as proof of the complete resource model.

The former compiler-only owner/close and private Store bridges are no longer
mandatory steps of this sugar package. The base transition must account for
their real consumers and decide any compatibility bridge separately. Surface
expansion may use only the resulting agreed operations and contracts; it may
not grant otherwise unavailable authority.

## Elaboration

After the base contracts are accepted, specify actual source-to-ordinary
expansions for declarations, calls, handlers and resource conveniences.
Show the complete target signature and body, explicit service selection,
continuation boundaries, construction and completion calls. Include opaque
callbacks, returned/stored functions and nesting; classify incompatible
contracts through ordinary checking rather than inventing preservation layers.

### Syntax-directed expansion

Use a conservative boundary suitable for future hygienic, syntax-case-style
macros. Expansion eligibility and rewriting depend on the specified input
syntax and lexical syntax bindings. They do not depend on inferred types,
typechecking failures, callee implementations or future callers. Ordinary
checking establishes the expanded code's type, row and interface contracts;
it does not select a different expansion to make a failing call fit.

Each expansion rule must state its input and output categories, the declaration
or expression region it receives, and its treatment of calls and nested
functions within that region. Recursive rewriting of that input is permitted.
Calling another function does not itself authorize rewriting that function or
the caller; any such request must follow a specified syntax or syntax-binding
rule. An opaque function parameter supplies no such syntactic classification
from its eventual argument.

Each function has one resulting form and one published callable contract,
whether preserved or transformed. Different call sites do not select direct
and CPS versions of the same function. Calls that do not satisfy that one
contract reject through ordinary checking.

The concrete expansion boundary syntax, including whether a marker requests
or excludes conversion, remains open. Idempotency does not prohibit such
syntax: the chosen rules must leave their ordinary output outside further
conversion. No `core` spelling or new function annotation is selected here.
The future macro facility itself remains exploratory in
[DN-0062](../DN-0062-hygienic-surface-macros.md); this boundary does not require
implementing macros first or settle the remaining control and completion rules.

### Idempotent expansion

Let `expand` be the mechanical effect-sugar transformation. It accepts ordinary
target code as well as code containing the admitted surface forms. Its output
must be a fixed point:

```text
expand(expand(program)) = expand(program)
expand(ordinary_target_code) = ordinary_target_code
```

The second application leaves the expanded program's declarations, function
parameters, calls, type schemes, evidence and causal origins unchanged. It must
not add another continuation parameter, repeat signature expansion or row
defaults, generate another interface or wrapper, or freshen existing binders.
Preserving only the evaluation result is insufficient; the program structure
and its retained identities and diagnostic provenance must remain unchanged.

Expansion acts on the specified sugar forms. An ordinary function arrow,
interface method or call is not itself a trigger for another continuation
conversion. Ordinary target terms have the same fixed-point behavior whether
written by the user or produced by the compiler. Generated names and source
locations are not tests for whether a term needs expansion; source provenance
is retained for diagnostics without making target code eligible for expansion
again.

An author can perform the first expansion manually. A CPS function written
directly with ordinary parameters, interface calls and continuations is already
target code, even if it has never passed through the compiler's expansion.
It must remain unchanged on its first compiler expansion under the chosen
syntax rules. For example, an ordinary helper whose body passes its explicit
`after` parameter to an operation method keeps that same parameter and call;
expansion must not add an `after2` or wrap its result.
This follows from the forms used, not from recognizing a CPS programming style
or proving equivalence to a particular generated program. Author-written and
compiler-generated continuations use the same ordinary checking rules.

An API that rejects its own expanded output does not meet this requirement.
In an admitted mixture of ordinary code and new sugar, apply the specified
expansion to the sugar and preserve unrelated ordinary subterms. The result
must again be a fixed point. This specifies the transformation's behavior,
not a new required AST or phase-marker representation.

Required checks compare one expansion with two, preserve already expanded and
author-written ordinary helpers, and exercise nested declarations, functions,
methods and imported expanded code with source origins intact. Ordinary Core
validation remains required at its existing boundaries; expansion idempotency
does not waive those checks.

Include paired cases written with effect sugar and manually expanded CPS.
The manual case must be preserved on its first expansion using the same syntax
rules, without relying on compiler-generation metadata; the sugar case must
reach a fixed point with the same ordinary contracts. Preserve each case's own
binder identities and origins; the two separately authored programs need not
share those identities.

### Source diagnostics

Preserve causal origins for generated signatures, calls, continuations,
service values and interface requirements through imports and transforms.
Explain errors using the originating sugar and its declared contract. Do not
reopen an opaque body or add a second effects/resource checker for DX.

For a `Unit`-reply operation, `resume 7` should identify `7` and that reply
contract. A `Bool` clause result under an `Int` boundary should identify the
clause result and boundary contract. A missing service should identify the
call where the requirement must be discharged; forwarding it in a declared
contract is not an error. Equivalent manual target code receives ordinary
diagnostics, without invented effect-source origins.

Malformed sugar, target contract errors and internal invalid generated Core
are different failures. Preserve their structured reasons; an internal
compiler inconsistency is not an ordinary source type error.

## Remaining work

- Complete and accept the shared explicit foundation in CP-0032; demonstrate
  real resources and control using its ordinary contracts before designing
  syntax around them.
- Select syntax-directed input regions and call/nesting rules. Neither a
  function-level opt-in nor `core` opt-out spelling is selected yet.
- State the source semantic delta, including handler selection/context,
  declaration formation, compatibility and all intended rejections, in a
  separate change proposal before implementation of that transition.
- Establish structural idempotency, unchanged manual CPS, ordinary checking
  and source-friendly diagnostics using the same positive/negative corpus.
- Compare compiler-owned expansion with future hygienic macros without
  making macro implementation a base dependency.

[CP-0033](../../proposals/CP-0033-hygienic-expression-syntax.md) accepts an
unimplemented expression-only macro slice. It does not promise declaration
or whole-function CPS macros. Any required extension needs its own contract.
[TASK-0066](../../tasks/TASK-0066-effects-resources-syntax-and-dx.md) records the
deferred planning, independent of TASK-0065's base acceptance.

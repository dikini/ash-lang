# DN-0070: Interface-backed effects and handlers

- ID: `DN-0070`
- Status: accepted
- Related: [DN-0063](DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [effect syntax and DX](effects-resources/effect-interface-elaboration-proposal.md),
  [DN-0062](DN-0062-hygienic-surface-macros.md),
  [DN-0067](DN-0067-operand-first-expression-macros.md)

CP-0042 implements the bounded source declarations, requests, `handle`
expression, compiler lowering, and standard-library handlers in this note.
The [static rules](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers)
and [elaboration rules](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)
describe the implemented language.

## Question

How can a source declaration connect an exact computation-row entry to an
ordinary interface, so a handler can supply its impl and a caller can write
an effectful expression without spelling out the continuations?

## Context

Current Ash tracks exact effect instances in computation rows. Each instance
contains a defining `EffectId` and its complete arguments. The effect
registry `PHI` supplies declaration facts. Foreign symbols introduce entries
through their declarations, and the resolver supplies compiler-owned entries
such as the machine arithmetic failure effect.
[Row formation](../../spec/static-semantics.md#computation-types-and-effect-rows)
and [foreign identities](../../spec/name-resolution.md#source-foreign-library-identities)
describe these paths.

An ordinary interface declares methods, and an impl supplies their bodies.
Before CP-0042, source code passed explicit handlers and continuations
through ordinary calls and declared effect-row entries separately.
[Interfaces](../../spec/static-semantics.md#interfaces-and-constrained-schemes)
and the [source grammar](../../spec/syntax.md#grammar) define the boundary.

## Constraints and library ownership

- Keep the effect identity, the selected impl, and the installed handler
  value distinct. Check interface evidence using the ordinary rules.
- Preserve strict evaluation order. A resumable operation can call its
  continuation with a reply. An abortive operation returns the handler's
  answer and skips the rest of the handled body.
- Keep the macros syntax-directed. Use resolved rows and types in the
  compiler to check a boundary and lower calls.
- Keep the library responsibilities separate. **`std.Effects`** owns the general
  `with … using …` macros for blocks and expressions.
  **`std.Exception`** owns the `IException` interface, the `Exception` effect,
  `Outcome`, the exception runners, and the `try` and `catch` macros. The
  exception macros use the general handler form from `std.Effects`.
  **`std.Choice`** owns the `Choice` effect, the `IChoice` interface, and
  the finite alternatives collection. **`std.Search`** supplies depth-first,
  breadth-first, and A* handlers for `Choice`. They use the ordinary handler
  form from `std.Effects`.

### Shipping and syntax selection

Ship `effects.ash`, `exception.ash`, `choice.ash`, and `search.ash` as
ordinary sources under a configurable `std` root. The first slice uses
the existing `--root std=path` configuration. Each client module explicitly
selects the syntax it writes.

```ash
import @std.effects (syntax with_block, syntax with_expression)
import @std.exception (Exception, Outcome, impl IException, syntax try, syntax catch)
```

`with_block` and `with_expression` select the two positions for `with`.
`syntax try` selects the prefix form with its catch clauses. `syntax catch`
selects the bare and explicit short forms. Ordinary exports such as
`Outcome` use ordinary name imports. The `impl IException` selector
admits the standard callback implementation into the client's evidence
scope.

In its own definition context, `std.Exception` selects the general forms
from `std.Effects`. A client that writes only exception syntax can
select it from `std.Exception`. Literal `with` invocations introduced by
the exception macros use their definition-site selections.
[Module roots](../../spec/name-resolution.md)
and [syntax hygiene](../../spec/syntax-expansion.md#names-and-hygiene)
describe the existing mechanisms.

## Accepted design

### Declare the correspondence

An abstract effect declaration names an existing interface and partitions
its arguments between the row and the handler installation.

```ash
pub effect Exception<E> handler<H, A> uses IException<H, E, A>
effect Memory<Ref, T> handler<H, A> uses IMemory<H, Ref, T, A>
effect InputFailure handler<H, A> uses IException<H, InputError, A>
```

Keep the existing shared namespace for nominal types, interfaces, and
effects in the first slice. The examples use distinct names for an effect
and its backing interface. Revisit the namespace if a use case needs the
same spelling for both.

Each declaration introduces its own `EffectId`. The record in `PHI` carries
the resolved interface identity and the mapping to its argument positions.
`EffectId` identifies a declaration. A row member is that identity with its
row arguments. `EffectRow` remains the kind of a tail parameter.
Resolve the name after `uses` as an interface and check arity and kinds
against the interface's parameters. Its arguments can use the row and handler
binders or already resolved types.
The interface supplies the operation methods and their types.
`Exception<ArithmeticError>` has the row argument `ArithmeticError`.
`InputFailure` has no row arguments and fixes the interface payload argument
to `InputError` in the declaration.

Use ordinary module visibility and `pub effect` for an exported declaration.
The checked module summary retains the operation identities, backing
interface identity, checked argument mapping, and operation shapes.
Imports, aliases, and re-exports preserve those identities. A public effect
must expose a backing interface and argument types that importers can name.
For this slice `H` and `A` are distinct `Type` binders. The declaration
must determine which interface positions supply them. Operation signatures
must have one of the shapes below after applying the `uses` mapping. Leave
method-local type parameters out of these operation signatures in this slice.

The installation supplies `H`, the type of the handler value, and `A`, the
answer type used by the operations. The compiler forms the resulting
interface application and selects ordinary impl evidence. A runner can
return a value of type `A` or interpret it to produce a different outward
result, as `run_memory` does for a state action.

### Resolve operation requests

Require the effect qualifier at a direct request site in the first slice.
Resolve the exact effect instance first. Then resolve the operation to its
`MethodId` in the interface named by `uses`. The typed request retains the
pair of the effect instance and the method identity.

For example, suppose `ConversionFailure` uses
`IException<H, ArithmeticError, A>`. These requests use the same method
and payload:

```ash
perform ConversionFailure.raise (Unrepresentable)
perform Exception<ArithmeticError>.raise (Unrepresentable)
```

Use contextual `perform` followed by the complete effect reference, a dot,
the method name, and one parenthesized payload expression. A tuple expression
is one payload. The prefix makes the operation namespace unambiguous at the
request site. It is a compiler form.

The first request adds `ConversionFailure` to the row. The second adds
`Exception<ArithmeticError>`. At a handler boundary, the exact row entry
selects the installed handler and ordinary evidence selects its impl.
An unqualified method call retains its ordinary interface meaning.

For an ordinary call, resolve its latent row and look up each handler by its
exact effect instance. For example, `read_divisor ()` requires `InputFailure`
and `nonzero divisor` requires `Exception<ArithmeticError>`. These keys
select different handler arguments even though both declarations use the
same interface. Lowered signatures need a stable mapping from exact effect
keys to argument slots across module boundaries. The ordering of entries in
a written row carries no meaning.

### Classify operations by method shape

In the first slice, the checked interface method shape distinguishes an
abortive request from a resumable one. Read `H` and `A` from the resolved
`uses` mapping. For the empty outward rows used in these examples, the two
shapes are:

| Operation | Method type |
| --- | --- |
| Abortive | `(H, P) -> A` |
| Resumable | `(H, P, Q -> A) -> A` |

`P` is the payload. For a resumable operation, `Q` is the reply and
`Q -> A` is the continuation supplied by the compiler. A tuple payload,
such as `(Ref, T)` for `IMemory.write`, occupies one position. The two
shapes distinguish the presence of a continuation after that payload.

The source type of a resumable request is `Q`. An abortive request checks
at the expected source result type or introduces a fresh `Type` variable
under ordinary inference. It supplies only the payload at the source site.
Its lowering returns the method's answer directly. A resumable request
gives the method a way to continue with a reply. The shape
classifies the request without reading the method body. Rules about how
often a continuation may be called belong to the usage contract.

### Runner contract for one effect

The ordinary function type declares the runner's contract. After supplying
setup arguments, the expression after `using` has the following shape in
the empty-outward-row case:

```text
((H, T -> A) -> A) -> B
```

The runner receives the lowered body. It supplies the handler value `H`
and the return continuation `T -> A`, where `T` is the successful value of
the source body and `A` is the operations' answer type. The runner returns
the whole handler expression's result `B`. The effect named by `with`
provides the exact row key and the interface mapping. The runner's type
supplies `H` and `A` for ordinary impl selection.

For `using run_memory (Store 0)` around a body returning `Int`, the
contract has `H = Store`, `T = Int`, `A = Store -> Int`, and `B = Int`.
The runner runs the state action to produce the outward `Int`.

### Runner contract for forwarding

The exception macros select a continuation-taking runner explicitly. After
setup arguments, its ordinary signature has this shape:

```text
(B -> A) -> ((H, T -> A) -> A) -> A
```

`B` is the handler expression's source result, and `A` is the answer of
the surrounding lowered computation. The compiler supplies `B -> A` as
the first argument. It is the identity when the expression directly
returns its result. Otherwise it runs the surrounding continuation,
such as the match generated for an explicit catch. The runner keeps its
normal finishing work in the callbacks that invoke this argument. A
forwarded operation uses its surrounding handler instead and can bypass
those callbacks. For a group, the body argument still ends with the
return callback and keeps the same handler-slot rules.

General `with … using …` keeps the ordinary runner contract above.
`std.Exception` uses `run_exception_to` with the explicit continuation
form. Its signature states the contract across module boundaries.

### Runner contract for a group

The ordinary runner signature gives the number of handler slots. The
lowered body's outer tuple ends with the return continuation `T -> A`.
Each preceding field is one handler slot, including a field whose type
is itself a tuple.

| Installation | Runner type |
| --- | --- |
| Share a handler across the group | `((H, T -> A) -> A) -> B` |
| Supply one handler per effect in a pair | `((H1, H2, T -> A) -> A) -> B` |

A single slot supplies the same value to all listed effects. The compiler
checks the corresponding interface application separately for each effect.
For example, `ConversionFailure` and `Exception<ArithmeticError>` can share
one callback of type `ArithmeticError -> Outcome<Int, ArithmeticError>`.

With one slot per effect, pair the slots with the effects in the explicit
`with` list in order. In `with (InputFailure, Exception<ArithmeticError>)`,
`H1` handles input failures and `H2` handles arithmetic failures. Calls
still look up their handlers by exact effect instance. The written row
order remains immaterial.

Both installations share one return continuation and answer type `A`.
The runner may give separate slots the same value when their types
and the value's usage permissions allow it.

### General handler forms in std.Effects

Both forms install a runner. The block can contain a sequence of operations,
and the short form covers one expression.

```ash
with Memory<Slot, Int> using run_memory (Store 0) {
    let slot = perform Memory<Slot, Int>.allocate (40)
    let () = perform Memory<Slot, Int>.write ((slot, 42))
    perform Memory<Slot, Int>.read (slot)
}
```

```ash
(perform Memory<Slot, Int>.read (
    perform Memory<Slot, Int>.allocate (42)
)) with Memory<Slot, Int> using run_memory (Store 0)
```

The `with` macro emits a compiler-recognized handler form with the effect
reference, runner expression and body as separate syntax children. The
block and short example emit the following token forms, respectively. A
library can give operations shorter names with ordinary row-annotated
functions that contain the qualified requests. A call such as
`read_slot (allocate_slot 42) with Memory<Slot, Int> using run_memory (Store 0)`
then uses those functions' rows.

```ash
handle (Memory<Slot, Int>) using (run_memory (Store 0)) {
    let slot = perform Memory<Slot, Int>.allocate (40)
    let () = perform Memory<Slot, Int>.write ((slot, 42))
    perform Memory<Slot, Int>.read (slot)
}

handle (Memory<Slot, Int>) using (run_memory (Store 0)) {
    perform Memory<Slot, Int>.read (perform Memory<Slot, Int>.allocate (42))
}
```

The macro leaves calls intact. The compiler checks the effect and runner,
discharges the exact handled row entry and lowers the body. One installation
supplies all `IMemory` methods. A use selects a method within that interface
and supplies the continuation for its reply type.

### Compiler handler form

`handle` is a contextual compiler expression and the common expansion
target of the library macros. It has a selector, a parenthesized runner
expression, and a braced body. An exact selector is a parenthesized,
nonempty list of effect references. An optional `matching` clause supplies
operation predicates. It may also stand alone to infer the selected keys
from the checked body row. The `continuation` marker in `using continuation`
selects the continuation-taking runner contract. The unmarked form selects
the original runner contract.

```ash
handle (Memory<Slot, Int>) using (runner) { body }
handle matching (IException.raise) using continuation (run_exception_to) { body }
handle (InputFailure, Exception<ArithmeticError>)
    matching (IException.raise : InputError, IException.raise : ArithmeticError)
    using continuation (runner) { body }
```

Each predicate names a resolved interface method and optionally a payload
type. A predicate matches a row entry when its `uses` mapping names that
interface and operation, and the substituted payload type equals the
annotation if present. Use these rules for assigning handler slots:

- With an exact list alone, preserve its order. One slot handles the whole
  list, and an equal number of slots pairs with its entries in list order.
- With predicates alone, each predicate selects exactly one known body
  entry. Pass the corresponding handler slots in predicate order.
- With both, restrict matching to the exact list. One predicate may cover
  the entire list with a shared handler slot if every entry matches it.
  Otherwise each predicate must select one entry and together they must
  cover the list exactly once. Use predicate order for the slots in this
  case, so reversing the effect list still routes the typed clauses to the
  same instances.

Reject a duplicate exact key, a missing known entry, an ambiguous match,
two predicates selecting the same entry, and a slot count that disagrees
with the selector. Only interface-backed effects are eligible. Nested
boundaries select the innermost installed exact key when their ordinary
lowered contracts compose. The selected handler scope covers the body.
The runner expression and its callbacks retain their surrounding scope.

#### Memory lowering in current Ash

This one-slot example gives the `Store` value only state. The impl defines
the operations directly. The operation answer is a state action
`Store -> R`; `run_memory` supplies the return continuation and uses the
initial store to run that action.

```ash
interface IMemory<H, Ref, T, A> {
    allocate : (H, T, Ref -> A) -> A
    read : (H, Ref, T -> A) -> A
    write : (H, (Ref, T), Unit -> A) -> A
}

type Store = Store(Int)
type Slot = Slot

impl IMemory<Store, Slot, Int, Store -> R> {
    allocate (_, value, next) = fn(_) {
        next Slot (Store value)
    }
    read (_, Slot, next) = fn(Store(value)) {
        next value (Store value)
    }
    write (_, (Slot, value), next) = fn(_) {
        next () (Store value)
    }
}

finish<R> : R -> Store -> R
finish value _ = value

run_memory<R> : Store -> ((Store, R -> Store -> R) -> Store -> R) -> R
run_memory initial body = body (initial, finish) initial

short_memory : Unit -> Int
short_memory () = {
    let body : (Store, Int -> Store -> Int) -> Store -> Int = fn(handler, done) {
        let after_allocate : Slot -> (Store -> Int) = fn(slot) {
            read (handler, slot, done)
        }
        allocate (handler, 42, after_allocate)
    }
    run_memory (Store 0) body
}

block_memory : Unit -> Int
block_memory () = {
    let body : (Store, Int -> Store -> Int) -> Store -> Int = fn(handler, done) {
        let after_allocate : Slot -> (Store -> Int) = fn(slot) {
            let after_write : Unit -> (Store -> Int) = fn(()) {
                read (handler, slot, done)
            }
            write (handler, (slot, 42), after_write)
        }
        allocate (handler, 40, after_allocate)
    }
    run_memory (Store 0) body
}
```

The caller supplies the initial store once. The runner passes it as the
handler value along with `finish`, then uses it to start the state action.
Both examples return `42`.

### Exception forms in std.Exception

`try` and `catch` handle the abortive `raise` operation of an effect
declared against the resolved `IException` interface.

```ash
pub interface IException<H, E, A> {
    raise : (H, E) -> A
}

pub type Outcome<T, E> = Ok(T)
    | Err(E)
```

`std.Exception` exports one generic impl for handler values that are
ordinary callbacks:

```ash
pub impl IException<E -> A, E, A> {
    raise (on_error, problem) = on_error problem
}
```

The same impl covers each error type `E` and each chosen answer type
`A`. A custom handler type can supply its own impl under the ordinary
rules. A specialization of the callback head overlaps the generic impl
when both are visible.

A prefix `try` can name the exact effect. Its catch block receives the
payload and returns an ordinary error value for the runner to wrap.
Here is the proposed source for `nonzero`:

```ash
nonzero : Int -> Int ! {Exception<ArithmeticError>}
nonzero divisor = match divisor == 0 {
    true => perform Exception<ArithmeticError>.raise (ZeroDivisor)
    false => divisor
}
```

```ash
try Exception<ArithmeticError> {
    nonzero divisor + 2
} catch problem {
    arithmetic_error problem
}
```

The macro emits a general handler for the raw `Outcome`, then matches on
that `Outcome` in the surrounding scope. The catch clause is an ordinary
branch of that match:

```ash
{
    let raw = with Exception<ArithmeticError> matching (IException.raise)
        using continuation run_exception_to {
        nonzero divisor + 2
    }
    match raw {
        Ok(value) => Ok value
        Err(problem) => Err (arithmetic_error problem)
    }
}
```

The general macro preserves the `match` and emits this compiler form:

```ash
{
    let raw = handle (Exception<ArithmeticError>) matching (IException.raise)
        using continuation (run_exception_to) {
        nonzero divisor + 2
    }
    match raw {
        Ok(value) => Ok value
        Err(problem) => Err (arithmetic_error problem)
    }
}
```

The short forms apply to the whole expression on the left. Bare `catch`
preserves the error. In the explicit form, the expression on the right
supplies an error-mapping function.

```ash
nonzero divisor + 2 catch
nonzero divisor + 2 catch arithmetic_error
```

The bare form emits a general handler with inferred selection. The explicit
form uses the same handler as the scrutinee of an ordinary match and
evaluates its mapper in the failure arm:

```ash
with matching (IException.raise) using continuation run_exception_to {
    nonzero divisor + 2
}

{
    let raw = with matching (IException.raise)
        using continuation run_exception_to {
        nonzero divisor + 2
    }
    match raw {
        Ok(value) => Ok value
        Err(problem) => Err (arithmetic_error problem)
    }
}
```

The same predicates pass through `with` to `handle`. In this example the
compiler selects `Exception<ArithmeticError>` from `nonzero`'s checked
signature. With an omitted effect name, a `catch problem : ArithmeticError`
annotation filters the known candidates by the payload of `raise`. A catch
block or mapper checks against the selected payload. An ambiguous short
form can use prefix `try` with an explicit selector or payload annotation.
Mapper type inference does not participate in selection in this proposal.

### Bare catch in an open row

Select from the known entries of the checked body row. An unresolved
tail supplies no candidates. Omitted effect names still require a unique
eligible instance among those entries.

For example, bare `catch` handles `Exception<ArithmeticError>` in
`{Exception<ArithmeticError> | R}` and leaves `{| R}`. The known instance
already has a lacks fact in `R`. Other exception instances that later
appear through substitution into `R` stay in the outward row. A row
with only an unresolved tail establishes no instance to handle.
[Exact row removal](../../spec/static-semantics.md#computation-types-and-effect-rows)
gives the underlying rule.

### Effects from a catch block

The exception handler installed by `try` covers its body. Each catch
block runs in the surrounding handler scope. The outward row includes
the body row after removal of the handled instances, together with the
effects of the catch blocks. A raise in a catch block contributes its
own exact instance to that row.

For example, a `try` body with `{Exception<ArithmeticError>}` and a
catch block that calls `recover : ArithmeticError -> Int ! {InputFailure}`
yields `Outcome<Int, Int> ! {InputFailure}` if the body returns `Int`.
The macro's failure branch wraps a normal return from `recover` in `Err`.
A raise from `recover` reaches the surrounding handler before that wrapper
is built. The raw runner's `Err` callback is pure. This keeps the ordinary
`IException` callback impl valid even when the user's error mapping has
effects.

### Several catches on one try

A `try` can list several exact effects. A single catch block can serve
entries with the same payload type. Several catch blocks can accept
different payloads and return values of a common error type.

For example, a `ConversionFailure` declaration could fix its payload to
`ArithmeticError`. This `try` handles both effects with a single callback:

```ash
try (ConversionFailure, Exception<ArithmeticError>) {
    nonzero (check_range n) + 2
} catch problem : ArithmeticError {
    problem
}
```

With different payload types, each catch can tag its error for the public
result. A small input type lets the example exercise all three paths:

```ash
type InputError = NoInput
type Input = MissingDivisor
    | Divisor(Int)

read_divisor : Input -> Int ! {InputFailure}
read_divisor input = match input {
    MissingDivisor => perform InputFailure.raise (NoInput)
    Divisor(value) => value
}

type CalculationError = InputProblem(InputError)
    | ArithmeticProblem(ArithmeticError)

calculate : Input -> Outcome<Int, CalculationError>
calculate input = try (InputFailure, Exception<ArithmeticError>) {
    nonzero (read_divisor input) + 2
} catch problem : InputError {
    InputProblem problem
} catch problem : ArithmeticError {
    ArithmeticProblem problem
}
```

The two clauses share one public `Outcome`. The compiler matches each
clause to its exact instance and discharges both entries from the body row.
Use payload annotations for each of several clauses. Consecutive short
catches describe nested boundaries with nested `Outcome` types, subject to
the lowering limits below.

For the tagged example, the macro emits the following general form. The
runner adapters tag raw error payloads using `Outcome` as a private sum.
For more clauses, nest that sum on the right in clause order. The ordinary
match invokes the corresponding catch block outside the installation.
One shared catch uses the payload directly and needs no tag.

```ash
{
    let raw = with (InputFailure, Exception<ArithmeticError>)
        matching (IException.raise : InputError, IException.raise : ArithmeticError)
        using continuation (fn(finish) {
            fn(body) {
                run_exception_to finish (fn(fail, next) {
                    let on_input = fn(problem) {
                        let input_error : InputError = problem
                        fail (Ok input_error)
                    }
                    let on_arithmetic = fn(problem) {
                        let arithmetic_error : ArithmeticError = problem
                        fail (Err arithmetic_error)
                    }
                    body (on_input, on_arithmetic, next)
                })
            }
        }) {
        nonzero (read_divisor input) + 2
    }
    match raw {
        Ok(value) => Ok value
        Err(Ok(problem)) => Err (InputProblem problem)
        Err(Err(problem)) => Err (ArithmeticProblem problem)
    }
}
```

The general macro emits `handle` with the same parenthesized effect list,
predicates, runner, and protected body. It leaves the surrounding match
intact. Both the tagged and shared cases use the same `run_exception_to`.

#### Exception lowering in current Ash

The runner wraps the successful value or raw error and passes the result
to the outer continuation. The compiler supplies that continuation and the
lowered body. `run_exception` below specializes the same contract for a
local result. It is used in the equivalent local lowerings that follow.

```ash
run_exception_to<T, E, A> : (Outcome<T, E> -> A) -> (
    (E -> A, T -> A) -> A
) -> A
run_exception_to finish body = {
    let on_error : E -> A = fn(problem) {
        finish (Err problem)
    }
    let on_success : T -> A = fn(value) {
        finish (Ok value)
    }
    body (on_error, on_success)
}

run_exception<T, E> : (
    (E -> Outcome<T, E>, T -> Outcome<T, E>) -> Outcome<T, E>
) -> Outcome<T, E>
run_exception body = run_exception_to (fn(result) {
    result
}) body
```

Once `nonzero` has the ordinary signature shown below, the single catch
lowers to the following body. This match has the ordinary row of its
arms. Its shape stays the same if `arithmetic_error` has a nonempty row.

```ash
let raw : Outcome<Int, ArithmeticError> = run_exception (fn(fail, next) {
    let after_nonzero = fn(value) {
        next (value + 2)
    }
    nonzero (fail, divisor, after_nonzero)
})
match raw {
    Ok(value) => Ok value
    Err(problem) => Err (arithmetic_error problem)
}
```

The tagged example uses the standard callback impl for both
`InputError` and `ArithmeticError`. Its continuation-taking entry points
are the separately lowered `read_divisor` and `nonzero`. They each take
`H`, their original argument, and their success continuation:

```ash
type ArithmeticError = ZeroDivisor
    | Unrepresentable

type InputError = NoInput
type Input = MissingDivisor
    | Divisor(Int)

read_divisor<H, A> : (H, Input, Int -> A) -> A where IException<H, InputError, A>
read_divisor (handler, input, next) = match input {
    MissingDivisor => raise (handler, NoInput)
    Divisor(value) => next value
}

nonzero<H, A> : (H, Int, Int -> A) -> A where IException<H, ArithmeticError, A>
nonzero (handler, divisor, next) = match divisor == 0 {
    true => raise (handler, ZeroDivisor)
    false => next divisor
}
```

```ash
calculate : Input -> Outcome<Int, CalculationError>
calculate input = {
    let raw : Outcome<Int, Outcome<InputError, ArithmeticError>> = {
        run_exception (fn(fail, next) {
            let on_input : (
                InputError -> Outcome<Int, Outcome<InputError, ArithmeticError>>
            ) = fn(problem) {
                fail (Ok problem)
            }
            let on_arithmetic : (
                ArithmeticError -> Outcome<Int, Outcome<InputError, ArithmeticError>>
            ) = fn(problem) {
                fail (Err problem)
            }
            let after_read = fn(divisor) {
                let after_nonzero = fn(value) {
                    next (value + 2)
                }
                nonzero (on_arithmetic, divisor, after_nonzero)
            }
            read_divisor (on_input, input, after_read)
        })
    }
    match raw {
        Ok(value) => Ok value
        Err(Ok(problem)) => Err (InputProblem problem)
        Err(Err(problem)) => Err (ArithmeticProblem problem)
    }
}
```

`read_divisor` receives `on_input`, and `nonzero` receives
`on_arithmetic`. The match exposes a single `Err` on either failure path
and a single `Ok` on success. Another clause adds an adapter and a match
arm. The runner's signature stays the same.

#### Handle arithmetic and forward input failure

This function removes only arithmetic failure. A caller can supply the
input handler without opening the function body.

```ash
calculate_forwarded : Input -> Outcome<Int, ArithmeticError> ! {InputFailure}
calculate_forwarded input = try Exception<ArithmeticError> {
    nonzero (read_divisor input) + 2
} catch problem {
    problem
}
```

The expansion emits the continuation-taking `handle` for arithmetic.
In the ordinary lowering below, `finish` represents the caller's
continuation. The catch body returns the original problem, so its
generated match is the identity on the raw `Outcome`. The input handler
remains a parameter of the lowered entry.

```ash
calculate_forwarded<A> : (
    InputError -> A,
    Input,
    Outcome<Int, ArithmeticError> -> A
) -> A
calculate_forwarded (on_input, input, finish) = {
    run_exception_to finish (fn(on_arithmetic, next) {
        let after_read : Int -> A = fn(divisor) {
            let after_nonzero : Int -> A = fn(value) {
                next (value + 2)
            }
            nonzero (on_arithmetic, divisor, after_nonzero)
        }
        read_divisor (on_input, input, after_read)
    })
}
```

Arithmetic success or failure calls `finish` with the inner `Outcome`.
Input failure calls `on_input` and skips `finish` and the rest of the
arithmetic calculation. The lowered entry uses a fixed callback shape
for the forwarded input handler and instantiates `A` at the caller.

### Collection search in std.Search

`find` takes a finite ordered collection of alternatives. Its reply is
one element of that collection. The rest of the search is the ordinary
continuation that receives that element. The standard handler treats an
empty collection as a dead end. It resumes a pending alternative if one
exists. If the whole frontier is empty, the runner returns `NoSolution`.

```ash
pub type Alternatives<C> = NoAlternatives
    | Alternative((C, Alternatives<C>))

pub interface IChoice<H, C, A> {
    find : (H, Alternatives<C>, C -> A) -> A
}

pub effect Choice<C> handler<H, A> uses IChoice<H, C, A>
```

`C` is the candidate type and is part of the exact `Choice<C>` row key.
The `std.Choice` module supplies the finite collection as ordinary data.
`std.Search` defines `SearchResult<T> = NoSolution | Solution(T)`, where
the successful result type `T` can differ from `C`. It re-exports the
`IChoice` name so clients can select its standard search implementation.

```ash
import @std.choice (Choice)
import @std.search (SearchResult, depth_first, breadth_first, a_star, impl IChoice)
import @std.effects (syntax with_block)
```

All three runners use one standard handler impl. Its answer is an opaque
step that contains a dead end, a successful result, or the alternatives
and the saved continuation. A pending job pairs one candidate with that
continuation. The runner stops at the first solution in its frontier order.
Changing the runner keeps the same `Choice<C>` entry in the body's row.

| Runner | Pending job order |
| --- | --- |
| `depth_first` | Put new alternatives at the front in collection order. |
| `breadth_first` | Put new alternatives at the back in collection order. |
| `a_star before` | Rank by increasing `g + h`, with FIFO ties. |

The continuation may be called once per explored alternative. The
ordinary type and usage checks must permit those uses and the values its
closure retains. The scheduler stores each candidate alongside the
continuation so it can pass the candidate as an ordinary argument later.

For example, a bounded search can choose a starting node and then try its
goal successors. An empty `goal_successors` collection backtracks to a
different starting node. The same body can run under any of the three
strategies. This example uses the proposed source forms:

```ash
with Choice<Node> using a_star before {
    let node = perform Choice<Node>.find (candidates)
    match is_goal node {
        true => result node
        false => {
            let goal = perform Choice<Node>.find (goal_successors node)
            result goal
        }
    }
}
```

For A* tree search, a candidate carries the state and its path cost `g`.
The caller supplies a pure comparator `before : (C, C) -> Bool` that
orders pending candidates by increasing `g + h`, where `h` estimates the
remaining cost. The body tests for a goal when a pending candidate is
resumed. A sampling oracle can supply each finite batch of alternatives
to the same `find` call. The runner explores candidate paths independently.
Graph deduplication and reopening depend on the search's state identity
and cost policy.

#### Ordinary Ash runner contract

The step representation and interface implementation use existing Ash.
In `search.ash`, import the collection and `find` method and re-export
the interface:

```ash
import choice (Alternatives, Alternative, NoAlternatives, find)
pub import choice (IChoice)

pub type SearchResult<T> = NoSolution
    | Solution(T)

pub opaque type SearchHandler = SearchHandler

pub opaque type SearchStep<C, T> = DeadEnd
    | Found(T)
    | Branch((Alternatives<C>, C -> SearchStep<C, T>))

pub impl IChoice<SearchHandler, C, SearchStep<C, T>> {
    find (_, choices, next) = Branch((choices, next))
}

pub depth_first<C, T> : (
    (SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>
) -> SearchResult<T>

pub breadth_first<C, T> : (
    (SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>
) -> SearchResult<T>

pub a_star<C, T> : ((C, C) -> Bool) -> (
    (SearchHandler, T -> SearchStep<C, T>) -> SearchStep<C, T>
) -> SearchResult<T>
```

Each runner supplies `SearchHandler` and `Found` to the lowered body.
On `Branch`, schedule its candidates with their saved continuation and
resume the next job. On `Found`, return `Solution`. On `DeadEnd`, try the
next pending job or return `NoSolution` if none remains. This is library
code. The proposed compiler handles `Choice` through the same effect
declaration, request, and handler forms as other effects.

### Checking the handler boundary

1. Check the body against its source result type `T` and retain its
   synthesized row. Read requirements on calls from their checked arrow
   types, including imported arrows. Row selection and ordinary type
   inference may share type variables, such as the `T` supplied by an
   expected runner type. Selection must resolve to exact checked keys.
2. Resolve the selector and check the runner contract. Take `H` for each
   slot and `A` from the ordinary runner signature. Instantiate each
   selected effect's `uses` mapping and select evidence for that complete
   interface application using ordinary coherence and visibility rules.
3. Remove the selected keys from the body row using exact removal.
   Preserve the remainder, including an open tail. Check runner setup,
   its call, and any surrounding match arms through ordinary expression
   rules. For `using continuation`, check the outer continuation in its
   surrounding handler scope. Each arrow keeps the latent row its
   implementation requires. Check the effects of each callback through
   its ordinary callable type at invocation.
4. Lower the boundary and check the generated ordinary terms and
   their actual captures, evidence, support, permissions, and phase
   contracts. Admit code generation when the lowering below applies.
   The lowered expression must have the source result type and account
   for its residual requirements. An unrepresentable continuation or
   incompatible runner produces a source diagnostic.

For example, a handled body with `{Exception<ArithmeticError>}` and a
surrounding catch with `{InputFailure}` yields `{InputFailure}`. A catch
can also raise `Exception<ArithmeticError>` again. It then contributes
that key to the outward row, where it refers to the surrounding scope.
The same row union, lacks, and call checking rules apply throughout.
The runner signature has no mandatory shared row parameter.

### Parser and matcher changes

Reuse grouped and repeated captures from declaration syntax for imported
expression macros. Add optional groups and type captures. The prefix
`try` matcher takes an optional effect selector, a braced body, and one
or more catch clauses with optional payload annotations. The prefix
`with` matcher takes an effect selector, a runner, and a braced body.
The `using` separator distinguishes that form from the existing local
evidence declaration.

Extend operand-first matching with one fixed low-precedence suffix tier.
Pass the complete left expression as a protected capture. The `catch`
suffix takes an optional mapper. The `with` suffix takes an effect
selector and a runner after `using`. Repeated suffixes group left to
right. For example, `a + b catch f catch g` groups as
`((a + b) catch f) catch g`.

Add one compiler-recognized `handle` expression as the expansion
target. The exception macros emit general handler syntax, and the
general handler macros emit `handle`. The macro API carries protected
syntax fragments. Row checking, handler selection, and continuation
lowering belong to the compiler.
[Macro matching and expansion](../../spec/syntax-expansion.md#matching-and-expansion)
describes the current boundary.

Give the prefix macro separate captures for the selector, `using`
expression, and body. Use balanced groups for exact lists and predicates.
The library may use a syntax transformer to build the repeated adapters
and match arms from the catch clauses in order. It sees only captured
syntax. The general macro passes `matching` and the `continuation` marker
through without resolving the predicates or the runner contract.
The expression parser recognizes `handle` and `perform` in source and in
expanded fragments. Reserve the keywords in these forms contextually.
Report malformed clause structure at the macro call. Report selection and
evidence errors at the effect reference, predicate, or originating catch
clause. Report capture or phase failures at the source expression that
caused the generated continuation to retain the value.

### Lowering and call boundaries

Evaluate the runner expression once in the surrounding scope. For the
ordinary runner, call it with a generated function whose parameters are
the handler slots and return continuation. For `using continuation`,
first apply the runner to the continuation of the `handle` expression
in the surrounding scope, then supply that generated function. Its
normal result goes to the return continuation supplied by the runner.
Within the body:

- Lower an abortive request to `method (handler, payload)` with selected
  evidence. Evaluate its payload first. The method's answer is the
  current boundary answer. The rest of the body is skipped.
- Lower a resumable request to `method (handler, payload, next)`. The
  continuation takes the reply and runs the remainder of the body up to
  the selected boundary. Its invocation is an ordinary call. Method
  work after that invocation keeps its ordinary meaning.
- Lower a call requiring interface-backed effects to the callee's
  published entry point. Supply the handler argument for each exact key,
  the original argument, ordinary evidence, and a continuation for the
  call's result. Preserve left-to-right evaluation of the function and
  argument. For calls that need only existing direct-style requirements,
  use ordinary application and pass the result on normally.

Sequencing supplies a continuation for the remainder of a block after
each effectful initializer. A match evaluates its scrutinee first and
executes only the chosen lowered branch. For strict operands, evaluate
left to right, binding each result before continuing. Lower each lambda's
latent body separately from its creation. Use the existing function,
capture, and invocation rules for the resulting arrow and environment.

For example, the lowered representation of a source arrow with one
known interface-backed requirement uses an ordinary
`(H, Argument, Result -> A) -> A` entry point in the pure remainder
case. Several required keys supply several `H` parameters and one
continuation. Use one answer type per lowered entry in this slice.
Retain existing direct-style requirements on the ordinary arrows where
their invocations occur. Admit the translation only when the resulting
types and row contracts check, including the types of resumed calls.

The checked module summary publishes the source scheme and exact latent
row, the lowered callable scheme including evidence requirements, and
the effect key for each handler slot. The producer assigns slots once
in the published entry. The importer instantiates those keys along with
the scheme and supplies each slot by key. The caller's row order has no
effect on slot order. Each supported callable has one lowered entry
and the importer uses it with the body opaque.

A definition can fix the lowered handler and answer types in its source
signature. Use `using` with an exact-key-to-handler-type list, followed
by `answering` and the common answer type:

```ash
pub search : Route -> Route ! {Choice<Route>}
    using (Choice<Route> : SearchHandler) answering SearchStep<Route, Route>
```

Check the fixed types in the defining module and retain the resulting
entry in its published summary. The effect row still lists the source
requirement. This contract fixes types, while each invocation supplies
the installed handler value. It gives the generated recursive callback
the concrete arrow type whose captures current Ash admits.

### Keys that become equal after substitution

Two published slots can resolve to the same exact effect instance. For
example, `Exception<E>` and `Exception<F>` both become
`Exception<ArithmeticError>` when `E` and `F` are `ArithmeticError`.
The row has one entry under ordinary equality. The callable keeps both
slots and the compiler supplies the same installed handler to each.
Identical complete interface applications use the same ordinary coherent
evidence and method implementations. Effect keys still include the
defining `EffectId`, so distinct effects can share an interface and types
while resolving to separate handlers.

The compiler checks the generated arguments for each slot. Passing one
handler value into two slots of a single call counts as two uses on that
path. The ordinary usage rules permit both uses for an unrestricted
value and reject duplication of an affine or linear value. Slot types,
capture, and evidence follow their existing checks. Macros still emit
syntax only and carry no multiplicity rules.
[Value usage](../../spec/static-semantics.md#value-usage-permissions)
defines the ordinary rules.

### Open rows and published slots

Keep ordinary `EffectRow` polymorphism. The producer fixes every custom
handler slot from known entries when it publishes the callable. Row
substitution still follows the ordinary rules. If an instantiation would
introduce an interface-backed requirement through a tail and need an
additional handler slot in an opaque callable, reject that use in the
first slice. This applies to callback arrows in the published signature
as well as to the outer arrow. Existing direct-style requirements keep
their ordinary row-polymorphic calls.

For example, in current Ash a helper can publish:

```ash
run<R : EffectRow> : (Unit -> Int ! {| R}) -> Int ! {| R}
run action = action ()
```

In the proposed slice, using this opaque helper with `R` instantiated
to a custom `InputFailure` would require a handler argument in the call
to `action`. The published layout has no slot for that argument. Bare
`catch` still selects from known entries and preserves the tail, as
described [above](#bare-catch-in-an-open-row).

### Fixed first-class calls

In the first slice, each formed function value has fixed handler types
`H` and a fixed answer type `A` for all its invocations. Use the checked
expected contract to instantiate the lowered scheme and select evidence
when forming the value. Passing or storing the value preserves that
instantiation and its argument layout. Separate occurrences of a named
function may choose different types and be passed as separate values.
The invocation supplies the handler values. Merely forming the value
within a handler scope captures no installed handler. For the `nonzero`
example, the equivalent ordinary Ash binding is:

```ash
let check : (
    ArithmeticError -> Outcome<Int, ArithmeticError>,
    Int,
    Int -> Outcome<Int, ArithmeticError>
) -> Outcome<Int, ArithmeticError> = nonzero
```

The caller can apply `check (Err, divisor, Ok)` with this fixed type.
The generated terms enter ordinary elaboration and Core validation.
There is no handler lookup in the evaluator. Explicit CPS functions and
ordinary interface calls already in the program keep their ordinary
calling convention.

### First-slice admission limits

The proposed executable slice covers direct calls across opaque module
boundaries, the fixed first-class calls above, and one or several effects
installed together with a common answer type. A continuation-taking
exception runner can forward known custom requirements to the enclosing
handler or through its own callable's published handler slots. A catch
match arm runs in the surrounding continuation with that same scope.

The checked source may describe a body with an unselected custom effect,
or an open tail whose contents a caller will determine. Ordinary row
checking still computes the remainder. The unmarked runner contract
requires any custom requirements in its body to be installed there.
For example, `run_memory` produces a state action from its body and then
runs it. An outer exception returning an `Outcome` cannot directly supply
that state action. Code generation also requires any custom handler slots
to have an established callable layout, including any slots introduced
by a row tail.

### Continuation captures and explicit arguments

Check generated continuations with the existing rules for actual
captures, evidence, retained support, multiplicity, and phases. Use
a closure when its ordinary callable type accounts for its captures.
When the callable contract carries a handler as an argument, pass it
explicitly. If the published contract admits neither form, report the
failure at the originating source expression.

For example, a continuation typed `Int -> A` can capture a handler of
type `ArithmeticError -> A` in the checked example above. With an
abstract arithmetic handler type `H`, use a contract that carries the
handler through the read and passes it to the continuation on success:

```ash
read_divisor_with<H, Env, A> : (
    H, Input, Env, (Env, Int) -> A
) -> A where IException<H, InputError, A>
read_divisor_with (handler, input, environment, next) = match input {
    MissingDivisor => raise (handler, NoInput)
    Divisor(divisor) => next (environment, divisor)
}

resume_with<H, A> : (
    (H, Int -> A), Int
) -> A where IException<H, ArithmeticError, A>
resume_with ((handler, finish), divisor) = nonzero (handler, divisor, finish)
```

The caller supplies the arithmetic handler and its finish callback as
the environment argument. The continuation receives both at invocation.
This is an explicitly chosen ordinary signature. The compiler preserves
the callable contracts declared by operations, runners, and imported
functions. The first slice uses the existing
[qualified value rules](../../spec/static-semantics.md#qualified-values-and-lexical-authority)
and the ordinary continuation contracts from
[CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md).

## Evidence and experiments

### Required separate-compilation search case

Check and publish one module containing the named recursive
`search : Route -> Route ! {Choice<Route>}`. Import it from a separate
client and run that same published entry under `std.Search.depth_first`,
`breadth_first`, and `a_star`. The route example must return `HallExit`,
`TollExit`, and `GardenExit`, at costs `5`, `20`, and `2`, respectively.
The importer uses the published callable contract to pass the installed
handler, with the body opaque.

The current-Ash baseline passes across that module boundary with the
shared `SearchHandler` and `SearchStep<Route, Route>` types. A control
that makes `H` and `A` abstract rejects the `Route -> A` continuation
that captures the generic handler. The accepted signature contract
fixes both types before publishing the recursive function. The existing
capture rules apply to the generated continuation.

### Ordinary Ash evidence

- The explicit memory lowerings return `42`. The block exercises the same
  installed value through allocation, write, and read.
- The explicit exception lowerings give `Ok(7)`,
  `Err(InputProblem(NoInput))`, and
  `Err(ArithmeticProblem(ZeroDivisor))` for the three tested paths.
  The single-error failure match gives `Err(10)` for a zero divisor.
- A single imported callback impl handles both `InputError -> Bool`
  and `ArithmeticError -> Int` under ordinary evidence selection.
- Passing an instantiated `nonzero` as an ordinary function value to a
  separate caller gives `Ok(5)` or `Err(ZeroDivisor)` with fixed `H` and
  `A`.
- An imported ordinary runner accepting an explicit finish callback
  composes nested input and arithmetic handlers. Its normal and
  arithmetic failure paths run the inner finish work, yielding
  `Ok(Ok(7), 100)` and `Ok(Err(ZeroDivisor), 100)`. An input failure
  calls the outer callback directly and returns `Err(NoInput)`.
  A direct runner with `body () + 100` runs the suffix after any
  ordinary integer return. This follows the existing
  [application rules](../../spec/dynamic-semantics.md#application).
- The ordinary `calculate_forwarded` lowering gives `Ok(Ok(7))`,
  `Ok(Err(ZeroDivisor))`, and `Err(NoInput)` under an outer input runner.
- A disposable ordinary-Ash `@std.choice` module ran one imported search
  body with all three policies. Depth-first found the deeper goal at
  cost `5`. Breadth-first found the earlier shallow goal at cost `20`.
  A* ordering by `g + h` found the goal at cost `2`. The runs checked `NoSolution`
  for an empty collection and a `Bool` result from `Int` candidates.
  The [DFS](../../tests/fixtures/amb/depth_first.ash) and
  [BFS](../../tests/fixtures/amb/breadth_first.ash) fixtures independently
  exercise replay in current Ash.
- Splitting that prototype into `@std.choice` and `@std.search` preserves
  the route search results. Under the same import split, an oracle that
  samples moves in `[0, 1]` gives path costs `12`, `20`, and `4` under
  DFS, BFS, and A*. Omitting the `impl IChoice` selection from
  `@std.search` rejects the clients through ordinary evidence checking.
- In current Ash, passing the same unrestricted callback to two
  arguments succeeds. Passing the same affine or linear callback twice
  fails the ordinary value-usage check. These checks exercise the
  generated argument shape in isolation.
- A current-Ash attempt to capture an arbitrary arithmetic handler type
  `HA` inside a continuation typed `Int -> A` fails the capture check.
  The version that passes the handler through `read_divisor_with`
  gives `Ok(5)`, `Err(ArithmeticProblem(ZeroDivisor))`, and
  `Err(InputProblem(NoInput))` for the three paths.
- A frontend experiment should compare direct typed lowering with these
  explicit programs. Check left-to-right evaluation, abortive skipping,
  repeated or omitted resumption under the ordinary callable rules,
  exact removal, and unrelated effects remaining in the row. Test
  both selector orders, shared and separate handler slots, payload
  ambiguity, opaque imports, fixed first-class calls, and ordinary
  rejection of invalid captures. Check two slots that become the same
  key with an unrestricted handler and with a duplicate restricted
  handler argument. Check that a source handler cannot
  discharge an existing sealed primitive or native requirement.

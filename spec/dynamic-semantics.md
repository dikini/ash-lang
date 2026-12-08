# Dynamic Semantics

Ash evaluation is defined by one small-step relation over configurations
`CONFIG(heap, environment, control, continuation)`. Sequential execution is
deterministic relative to fixed admitted native bindings and external-call
outcomes.
The heap is
fresh for one evaluation and maps numeric locations to tuples, completed
constructors, uninitialized slots for recursive data, or
aliases. Ordinary persistent values use implementation-managed backing, with
fallible preparation and initialization before publication. Tuple elements and constructor payloads are runtime values. The environment maps resolved term
identities to runtime values. Effect execution also retains lexical type/row
instantiation in the environment, separately from term bindings. This metadata
is not a source value. The continuation records the remaining strict
work, including ordered operands, native binding boundaries and pending
recursive construction. Primitive calls return to that same continuation; no
operation captures or transfers a caller remainder.

Runtime values include arbitrary-precision integers, machine scalars, Booleans,
unit, immutable byte sequences, validated UTF-8 strings, lexical functions,
canonical builtin functions, internal lexical polymorphic functions,
payload-constructor functions, opaque data-pointer Address values, and heap
locations. A function template is code metadata. Evaluating an ordinary
Function expression retains its actual lexical captures. Recursive bindings
retain validated templates,
data identities and their definition snapshot; callable lookup may materialize
the certified reachable capture projection without entering a member body.
Both dialects use managed environment storage for actual captures. A closed
code-only callable needs no captured-value owner. A location is an internal handle, not source-level identity
or observable mutation.

Pure Core type abstractions and applications erase without extending the
environment or allocating heap cells. Effect execution retains lexical
polymorphic functions and their validated instantiation so exact operation
identities remain meaningful across generic calls. No type or kind becomes a
source-inspectable value, and type/row instantiation alone allocates no ordinary
heap cell.
Validated newtype conversions and ordinary local newtype scopes are erased
static operations rather than values. Entering a constructorless lexical Scope
opens a fresh activation from the evaluator's shared fresh counter. Lexical
Scope/type instantiation is held in immutable environment snapshots. Re-entry
therefore creates a distinct activation even if C reuses an address; closures
retain the snapshot under which they were materialized. No source Scope value
or additional heap allocation is introduced by the identity alone.

The qualified judgment accounts for actual free value and selected-evidence
captures, including required backing. Its usable-root relation does not require
erasing inaccessible physical host copies or inert unrestricted names. A
consuming call transfers captured fields into the body while retaining its
active storage backing. Static qualified judgments establish live support and completion order
before execution; storing or entering a closure does not itself run its latent
phase transition. These normal-return rules establish no cleanup guarantee for
exception, cancellation, abort or suspension.

## Initial configuration

Syntax expansion and any checked transformer execution finish before this
runtime configuration is formed. Their bounded compile-time host and output
transfer are specified by [syntax expansion](syntax-expansion.md#transformer-execution).
The resulting runtime expression needs no syntax-service interpreter.

Elaboration produces one validated linked Core expression containing dependency-
ordered recursive global groups and the generated application of local main to
unit, with exact required native interpretation. Ordinary values use managed
construction. The final outer expression has an empty row; the inner main
application retains its row. Evaluation starts with that expression as control,
a fresh empty heap and environment, and an empty continuation:

```sequent
E-Program-Start :=
  elaborate(modules, entry) = linked_program
  validate(linked_program) = success
  supplied native bindings are admitted against the original symbols of linked_program
  ===>
  INITIAL(modules, entry) = CONFIG(empty_heap, empty_environment, linked_program, empty_continuation)
```

`linked_program` includes the generated root around the dependency-ordered groups
and `main ()` described in
[Elaboration](elaboration.md). The second premise is the compiler's independent
whole-program validation before evaluation. For a generated executable, that
proof precedes packaging; startup reconstructs the verified representation
without repeating validation. Neither premise performs module loading at
runtime. The ordinary recursive-binding and application rules enter the linked
groups and call `main`. Imports have no initialization step, and modules are
not runtime values.

Native-binding admission checks separately supplied entries against the original
symbol facts of validated Core before Ash execution; a generated host sets up its
compiler-established bridge associations. Neither checks
that every possible native request has a binding; the empty supplied table
satisfies this association check. When a native boundary is selected, invocation
requires the entry for that exact original symbol. A missing selected entry is
a terminal runtime failure after operand evaluation and boundary selection,
before the callback is called. Admission performs no implicit native compilation
or linking.

## Contract erasure and observations

The executable program erases law proofs, preconditions, postconditions,
and explicit assumptions. The ordinary evaluation rules govern the
resulting calls and returns. Static admission establishes the caller's
precondition and the definition's normal-return obligations before
execution. An evaluation that fails or diverges produces no normal
contract result.

## Managed construction

Ordinary tuple and nominal records, callable and evidence environments, Bytes,
String and persistent integer digits use implementation-managed storage. Each
producer pays its bounded work, checks size and reserves its actual persistent
backing before initialization and publication. Reserving a temporary capacity
while retaining the result in another unchecked allocation does not satisfy
this contract. Construction invokes no Ash allocator or handler and exposes no
release capability.

Operands evaluate once in their existing order. A published record contains
complete initialized fields or captures. Refusal during preparation publishes no
result. Work or storage exhaustion is a structured terminal runtime failure,
not a resumable allocation effect or source outcome. Completed operands and
external effects are not rolled back. Existing paid temporary integer arithmetic
remains distinct from persistent result backing; these rules do not promise
recovery from every host-library or global-allocator failure.

Function creation retains the actual certified free value and evidence binders,
with the frozen lexical instantiation needed by their code. Recursive capture
retains reachable members and external dependencies without executing a member
body or forcing unfinished guarded data. Lookup and generic instantiation do
not replay completed initialization or freshen retained lexical Scope identity.
Pending recursive progress and ordinary captured control retain their existing
completion and guardedness rules.

The canonical `@builtin.integer.split_base256` evaluates its function and strict
argument once before builtin entry. For `n < 0`, it constructs `Negative`. For
`n >= 0`, it returns `Parts((q, r))` for the unique mathematical integers
`n = 256*q + r`, `q >= 0` and `0 <= r < 256`; zero yields `(0, 0)`, and positive
`n` has `q < n`. There is no native-word cutoff. Work and size checks precede
proportional traversal and result preparation. Any needed quotient backing,
the ordered pair and the constructor are initialized in that order in managed
storage; the byte-valued remainder is immediate. Input storage is unchanged.

The common tuple and constructor rules' `allocate` operation denotes this
managed reservation, initialization and publication discipline in either
dialect. Immediate values need no backing record. Actual field and capture
support remains checked; managed backing creates no lexical Scope or native
ownership authority. In particular, a raw Address or nominal wrapper alone
proves neither native validity, fresh disjoint backing nor initialized access.

Supported evaluation and observation ownership retains backing as long as it is
needed to observe the result. Returning from evaluation does not release that
backing. This introduces no source finalizer or API for invoking extracted Rust
closure values. Source allocation selection and the public provider API are
not admitted. Managed construction introduces no allocation-service Core or
private-image records.

## Type instantiation and erasure

In Pure execution, entering either explicit Core type operation takes one step
to its retained term. Validation has already checked parameter scope, argument
arity, kinds,
and substitution, so evaluation does not inspect the parameters or arguments.

```sequent
family type-erasure-steps:
  E-Type-Abstraction :=
    execution uses Pure Core
    ===>
    CONFIG(heap, environment, TypeAbstraction(parameters, body), continuation) -> CONFIG(heap, environment, body, continuation)

  E-Type-Application :=
    execution uses Pure Core
    ===>
    CONFIG(heap, environment, TypeApplication(function, arguments), continuation) -> CONFIG(heap, environment, function, continuation)

  E-Newtype-Conversion :=
    ===>
    CONFIG(heap, environment, NewtypeConversion(owner, direction, child), continuation) -> CONFIG(heap, environment, child, continuation)

  E-Local-Nominal-Scope :=
    owner is an ordinary local newtype, not a lexical Scope marker
    ===>
    CONFIG(heap, environment, LocalNominalScope(owner, body), continuation) -> CONFIG(heap, environment, body, continuation)
```

The unchanged heap and environment make erasure observable only as progress in
the machine. No source program can inspect a type parameter or type argument.
In Pure execution, method-local type arguments erase through `E-Type-Application`.
`E-Newtype-Conversion` also leaves the continuation unchanged. Independent
Core validation has already authenticated the owner, direction, child and
result types, representation substitution, and provenance, so evaluation does
not inspect conversion metadata or consult a registry.

For an ordinary local newtype, `E-Local-Nominal-Scope` likewise enters its body
directly with the same heap, environment and continuation. That owner creates
no runtime identity, environment entry, frame or registry state. A Scope marker
instead enters the body with the fresh frozen activation substitution described
above; it is not governed by this erasure rule. A
closure whose exposed computation is identity-free may retain ordinary erased
representation values and execute its lexical code after this step's body
returns; no runtime scope authority needs to survive with it.

Effect execution instead retains a type abstraction as a lexical polymorphic
function. Independent Core validation admits ordinary function materialization,
inert constructor values or variables, transparent type operations, and
authenticated generated evidence adapters
inside that abstraction, as described in [Elaboration](elaboration.md#explicit-rank-1-operations).
Retaining these forms does not delay a source effect or source function body.

Evaluating an admitted abstraction that directly materializes a function creates
its generic record once, with actual term captures and lexical metadata but its
generalized parameters unbound. Authenticated deferred captures are retained
without eagerly executing evidence adapter spines. Transparent aliases/variables
and constructors forward without copying.

A type application evaluates its function, saves caller instantiation, substitutes
ordinary type and complete row arguments under that caller context, and binds
them simultaneously in an immutable view of the retained definition context.
Trace and dimension arguments normalize after substitution. The runtime
type-work ledger pays before materializing the substituted forms, including
the expanded trace atoms and dimension exponents. Indexed values use the
ordinary representation of their nominal data type.
Direct-callable instantiation does not recreate the record, enter a source
function body or mutate sibling views. A later call uses that lexical type/term
context while fresh construction uses managed storage. Recursive lookup retains
the original generic callable's actual captures and definition snapshot. Parameterized ordinary constructors retain their
existing constructor behavior; their type application needs no effect context.

The same lexical context travels with ordinary callables and native binding
boundaries. Primitive lookup compares exact instances after instantiating each side under
its own context. This is neither type inference from argument values nor a
machine-global mutable substitution. Types nested inside effect arguments,
including higher-kinded applications and function effect rows, participate in
the same validated substitution. Pure execution keeps the erasure rules above.

These Effect-only steps make retention and instantiation explicit.
`POLYMORPHIC` retains the stored generic callable, not a type value.
`prepare_generic` follows the admitted body shape. It materializes a direct
generic function or a capture-bearing deferred record once through the
managed path, retaining pending progress, actual certified captures and definition
metadata with generalized parameters unbound. Forwarding an existing callable
reuses its record; code-only constructors need no callable record. An
authenticated deferred body remains unevaluated at creation. In
`POLYMORPHIC(parameters, stored, definition_environment)`, `stored` distinguishes
a direct callable from an authenticated deferred body, and the retained
environment includes its captured term values. `direct_callable(stored)` selects
the first case; `authenticated_deferred_body(stored)` yields the second case's
retained body. `instantiate_view` changes only immutable lexical instantiation
metadata. Instantiating a deferred body instead evaluates its ordinary term
computation under the bound capture environment; any genuinely new Function
result materializes there in the existing prerequisite order.
`arguments` contains the ordered ordinary type and complete row arguments.
`instantiate_arguments` uses the saved caller context, and `bind_parameters`
extends the definition context simultaneously without changing term bindings.
`constructor_value` recognizes an ordinary payload-constructor function or
nullary constructor value; these need no retained effect instantiation.

```sequent
family effect-type-steps:
  E-Effect-Type-Abstraction :=
    execution uses Effect Core
    ===>
    CONFIG(heap, environment, TypeAbstraction(parameters, body), continuation) -> CONFIG(heap, environment, prepare_generic(parameters, body, environment), continuation)

  E-Effect-Type-Application :=
    execution uses Effect Core
    ===>
    CONFIG(heap, environment, TypeApplication(function, arguments), continuation) -> CONFIG(heap, environment, function, TYPE-ARGUMENTS(arguments, instantiation(environment)) :: continuation)

  E-Effect-Type-Instantiate :=
    direct_callable(stored)
    instantiated = instantiate_arguments(arguments, caller_instantiation)
    body_environment = bind_parameters(definition_environment, parameters, instantiated)
    ===>
    CONFIG(heap, environment_value, POLYMORPHIC(parameters, stored, definition_environment), TYPE-ARGUMENTS(arguments, caller_instantiation) :: continuation) -> CONFIG(heap, environment_value, instantiate_view(stored, body_environment), continuation)

  E-Effect-Deferred-Instantiate :=
    authenticated_deferred_body(stored) = body
    instantiated = instantiate_arguments(arguments, caller_instantiation)
    body_environment = bind_parameters(definition_environment, parameters, instantiated)
    ===>
    CONFIG(heap, environment_value, POLYMORPHIC(parameters, stored, definition_environment), TYPE-ARGUMENTS(arguments, caller_instantiation) :: continuation) -> CONFIG(heap, body_environment, body, continuation)

  E-Effect-Constructor-Instantiate :=
    constructor_value(value)
    ===>
    CONFIG(heap, environment_value, value, TYPE-ARGUMENTS(arguments, caller_instantiation) :: continuation) -> CONFIG(heap, environment_value, value, continuation)
```

## Generated interface evidence

Module checking selects and lowers interface evidence before publishing each
completed module. Linking preserves those selections and checks new entry and
route connections; the assembled Core receives independent validation before
evaluation. Determination metadata erases before Core synthesis. Complete interface
applications may survive through transforms and independent validation only in
inert static authentication relationships. Their ordered arguments have
already been substituted into authenticated method types, and the evaluator
does not inspect those relationships or make them control or state.
An abstract evidence method becomes an ordinary function parameter. A
polymorphic occurrence type-applies that parameter to its retained method-local
arguments; an entered Core application uses the type-instantiation behavior
above. A monomorphic concrete evidence method becomes a binder occurrence for
the implementation method in its defining module's recursive group. A polymorphic
concrete or exact-current method retains a generated adapter over the
implementation method's complete type application. Pure execution erases these
operations; Effect execution preserves their validated arguments in lexical
instantiation, including authenticated forwarding without executing the retained
adapter spine. In either ordinary dialect, recursive callable lookup may
materialize the certified capture projection from its template and retained
definition snapshot. It does not execute the member body, replay initialized
data or freshen retained Scope identity.

A supplied lexical method uses ordinary nonrecursive binding, function closure,
and binder lookup. Its closure captures the preceding ordinary values required
by its body. A checked closure may retain that method after the evidence block
returns; a new occurrence outside the block cannot acquire its static evidence.
The lexical source identity and selection scope create no runtime value,
registry, scope frame, revocation check, or transition family.

The validated Core program may retain method authentication records and method
schemes as static authority. A retained Core type application records its complete
method arguments; Effect execution preserves their validated instantiation in
lexical metadata, including when an authenticated adapter forwards an existing
callable without entering that application node.
The evaluator does not inspect method authentication records or method schemes.
It does not turn an interface identity, selection record, implementation authorization route, method scheme,
or method argument into a runtime value, term binding, heap cell, interface
lookup, or interface-specific transition. Effect type applications retain
instantiation as described above; this does not turn method authentication or
selection into runtime authority.

For a generic implementation method, lowering uses the recorded head
substitution to form an ordinary Core type application. When evaluation enters
that Core node, Pure execution erases it while Effect execution preserves its
validated arguments in lexical instantiation. The recorded selection route
itself does not reach the evaluator. The existing strict application transitions
then evaluate and apply
every recursively generated prerequisite method in declaration order. The
result is the lexical method closure that accepts the source value argument. At
a constrained-global call, the same transitions apply its evidence functions
before the surrounding source arguments because elaboration nested the
applications in that order. Abstract prerequisite evidence uses ordinary
environment lookup; concrete prerequisite evidence uses ordinary recursive
function lookup. A genuinely new Function result from a prerequisite term
application materializes at that ordered creation site.

There is no runtime interface value, dictionary, interface or implementation
registry, implementation lookup, interface dispatch, registration step, or
interface-specific failure mode. Polymorphic method evidence uses the dialect's
ordinary function values and applications. It adds no interface-specific value,
environment-entry class, frame kind, lookup class, transition class, failure
reason, or runtime interface state. Evidence construction uses the dialect's
ordinary type operations, local and recursive binding, binder lookup and closure
materialization,
and the strict application transitions below. It adds no interface-specific
Core node or evaluation rule.
Improvement is a static inference operation and does not become a lookup,
transition, proof witness, effect handler, or existential package.

The executable test
`generic_prerequisite_evidence_has_a_bounded_unspecialized_evaluation_trace`
checks this program:

```ash
type Wrap<A> = Wrap(A)

interface Read<A> {
    read : A -> Int
}

impl Read<Int> {
    read value = value
}

impl Read<Wrap<A>> where Read<A> {
    read (Wrap(value)) = read value
}

main : Unit -> Int
main () = read(Wrap(42))
```

Ordinary application enters the selected method and its evidence before the
source `Wrap(42)` argument. This example returns `42`; module setup and actual
capture projection add ordinary managed construction around that ordering.

## Bindings

A binding evaluates its initializer before matching the resulting value and
extending the environment for its body. Its pattern binders are not in scope in
the initializer. Static irrefutability makes match failure unreachable.

```sequent
family binding-steps:
  E-Let-Enter :=
    ===>
    CONFIG(heap, environment, let pattern = initializer; body, continuation) -> CONFIG(heap, environment, initializer, LET(pattern, body, environment) :: continuation)

  E-Let-Continue :=
    match(heap, value, pattern) = bindings
    environment' = extend(environment, bindings)
    ===>
    CONFIG(heap, environment_value, value, LET(pattern, body, environment) :: continuation) -> CONFIG(heap, environment', body, continuation)
```

`E-Let-Enter` saves the lexical environment that precedes the binding.
`E-Let-Continue` uses that environment plus the pattern bindings. Semicolons
separate semantic fields; Ash source does not contain semicolons.

## Recursive bindings

Entering an ordinary recursive group in either dialect prepares its code and
recursive identities, reserves uninitialized data slots, and retains the
definition snapshot before any initializer runs. Function templates and data
locations enter recursive scope together. Constructor-guarded data initializers
evaluate in source order. Completing a data member stores an alias from its
slot to the initializer's constructed location. Data lookup returns that slot
without forcing it. Callable lookup may materialize its certified reachable
capture projection from the retained templates and snapshot; it does not enter
a member body or replay initialization.

```sequent
family recursive-binding-steps:
  E-Let-Rec-Allocate :=
    managed preparation of recursive code, environment and pending storage succeeds
    allocate_uninitialized(heap, data_members) = heap_1, data_bindings, pending
    environment_1 = extend_recursive(environment, function_templates, data_bindings)
    ===>
    CONFIG(heap, environment, let rec members; body, continuation) -> CONFIG(heap_1, environment_1, initialize(pending, body), continuation)

  E-Let-Rec-Initialize :=
    ===>
    CONFIG(heap, recursive_environment, initialize((initializer, member_location) :: rest, body), continuation) -> CONFIG(heap, recursive_environment, initializer, INITIALIZE_MEMBER(member_location, rest, body, recursive_environment) :: continuation)

  E-Let-Rec-Store :=
    heap_1 = store_alias(heap, member_location, value_location)
    ===>
    CONFIG(heap, environment_value, value_location, INITIALIZE_MEMBER(member_location, rest, body, recursive_environment) :: continuation) -> CONFIG(heap_1, recursive_environment, initialize(rest, body), continuation)

  E-Let-Rec-Body :=
    ===>
    CONFIG(heap, recursive_environment, initialize(empty, body), continuation) -> CONFIG(heap, recursive_environment, body, continuation)
```

In these rules, function templates and data locations enter scope before
data initialization.
`data_bindings` maps every data member's binder identity to its preallocated
location. `pending` separately pairs each guarded data initializer with that
member's location in source order. `E-Let-Rec-Initialize` enters only the first
initializer and saves the remaining pairs, group body, and recursive
environment in a continuation.
When that initializer returns its constructed location, `E-Let-Rec-Store`
stores the alias and resumes the remaining initialization control. Repeating
these two one-step rules makes every intermediate heap and control state, and
therefore source order, explicit. A function-only group has an empty `pending`
sequence and proceeds through `E-Let-Rec-Body`; its templates were installed by
`E-Let-Rec-Allocate`.

Retained callables preserve completed initialization and pending data state
without replay. Failure does not roll back previous effects or initialized records. The preparation and publication rules
do not create a transaction for the whole recursive group.

A polymorphic function member retains its outer TypeAbstraction and the same
definition snapshot and certified captures. Pure type operations erase as
specified above. Effect lookup can materialize a lexical polymorphic value;
its type application uses immutable instantiation metadata. Neither path
reinitializes captured data or freshens retained Scope identity, and one
instantiated view does not mutate another.

Reaching an uninitialized cell, an alias loop, or an invalid location is an
internal runtime failure. The static guardedness judgment makes those states
unreachable from accepted source. These rules provide allocation for explicit
recursive data; they do not add general laziness or source-visible mutation.

The executable test `dynamic_recursive_group_example_is_executable` exercises
mutual scope and lexical recursive closure materialization:

```ash
main : Unit -> Int
main () = {
    let rec first : Unit -> Int = fn(ignored) {
        second ()
    }
    and second : Unit -> Int = fn(ignored) {
        let saved : Unit -> Int = fn(value) {
            first value
        }
        42
    }
    first ()
}
```

## Application

Application evaluates the function before the argument. Once both are runtime
values, a lexical function matches its domain pattern, extends its captured
environment, and enters its body. Its lexical instantiation remains fixed while
fresh body construction uses managed storage. The callable's code and actual
captured state are not reinitialized. The qualified use
rule determines whether captured fields may be shared or are consumed and
transferred into this body invocation. A payload constructor initializes a
managed nominal record with the argument as payload in either dialect.

```sequent
family application-steps:
  E-Apply-Function :=
    ===>
    CONFIG(heap, environment, function argument, continuation) -> CONFIG(heap, environment, function, APPLY_FUNCTION(argument, environment) :: continuation)

  E-Apply-Argument :=
    ===>
    CONFIG(heap, environment_value, function_value, APPLY_FUNCTION(argument, environment) :: continuation) -> CONFIG(heap, environment, argument, APPLY_ARGUMENT(function_value) :: continuation)

  E-Beta :=
    function_value = closure(pattern, body, captured_environment)
    match(heap, argument_value, pattern) = bindings
    body_environment = extend(captured_environment, bindings)
    ===>
    CONFIG(heap, environment, argument_value, APPLY_ARGUMENT(function_value) :: continuation) -> CONFIG(heap, body_environment, body, continuation)

  E-Constructor-Apply :=
    function_value = constructor_function(constructor)
    heap_1, result_location = allocate(heap, constructor(constructor, argument_value))
    ===>
    CONFIG(heap, environment, argument_value, APPLY_ARGUMENT(function_value) :: continuation) -> CONFIG(heap_1, environment, result_location, continuation)
```

The continuation frames make the left-to-right order explicit. A closed,
well-typed program cannot apply an integer, Boolean, unit, tuple, or completed
constructor value.

## Tuples, constructors, and matches

Tuple elements evaluate strictly from left to right before their completed
record is published. Both dialects use managed reservation, initialization and
publication. Nullary constructors use the same managed nominal-record path.
Code-only payload-constructor values need no closure record; generated wrappers
use ordinary Function construction. Persistent Bytes/String backing, large Int
digits and actual closure captures follow the same managed discipline.
Known immediate values need no backing record.

Those allocation and tag-inspection rules apply to ordinary data constructors.
A newtype constructor and pattern have already lowered to validated wrap and
unwrap conversions. `E-Newtype-Conversion` enters their child without a heap
cell, tag comparison, copy, frame, or new failure mode.
The same erasure applies to module and local `newtype`. Capturing a local value
uses the ordinary closure environment and adds no wrapper allocation.

A match evaluates its scrutinee exactly once. Pattern matching follows aliases
only when it must inspect a tuple or constructor. It compares constructor
identities, visits tuple and payload components left to right, and returns the
pattern's binder-to-value map. Arms are tried in source order; only the first
matching arm body evaluates. Exhaustiveness makes complete failure unreachable.

```sequent
family match-steps:
  E-Match-Enter :=
    ===>
    CONFIG(heap, environment, match scrutinee { arms }, continuation) -> CONFIG(heap, environment, scrutinee, MATCH(arms, environment) :: continuation)

  E-Match-Select :=
    first_match(heap, scrutinee_value, arms) = pattern, body, bindings
    arm_environment = extend(environment, bindings)
    ===>
    CONFIG(heap, environment_value, scrutinee_value, MATCH(arms, environment) :: continuation) -> CONFIG(heap, arm_environment, body, continuation)
```

The same matching operation selects an equational clause after its declared
number of curried arguments has arrived.

## Primitive operations

The standard `+`, `*`, and `==` expansions supply one tuple to their method,
with each operand appearing once in source order. Tuple evaluation evaluates
the left operand before the right. The standard `Int` methods use the
canonical `@builtin.integer` functions. `add` and `mul` operate on mathematical
integers and cannot overflow. `equal` returns `true` exactly when both operands
denote the same integer. A backed arithmetic result uses managed construction.

## Machine scalar operations

Explicit integer construction succeeds for a representable mathematical
value. Widening that scalar yields the original mathematical value.
Floating bit construction accepts integers in the unsigned range at the
format's width and retains their bits. Bit extraction yields that unsigned
integer, including the sign bit of zero or the payload of a NaN.
A floating-point literal evaluates to its already rounded scalar bits with
an empty effect row. This evaluation raises no floating-point status flags.

Signed addition, subtraction, and multiplication return an exact
representable value or the unrepresentable alternative. Unsigned addition,
subtraction, and multiplication reduce modulo the width of the result.
Integer division truncates toward zero. Remainder equals the difference
between the dividend and the product of the quotient and divisor. Division
and remainder both select the zero-divisor alternative when the divisor
is zero, and the unrepresentable alternative when the quotient cannot
be represented. Each integer comparison yields the C `int` value one when
its relation holds and zero otherwise.

Checked I32 calls use the same integer checks and return the scalar on
success. `i32_handle` establishes a boundary before it calls its thunk.
The first failing call abandons the remaining evaluation inside the
nearest such boundary and returns its arithmetic failure alternative.
Ordinary completion returns `I32Value` with the thunk's result.

## Byte and string execution

Canonical byte/string callables evaluate the function and argument once by the
ordinary application rules. Tuple operands evaluate in source order. The value
operation then selects the following result; it does not invoke user code.

| Operation and evaluated input | Selected result |
| --- | --- |
| `Bytes.empty ()` | Empty Bytes. |
| `Bytes.length bytes` | The mathematical byte count. |
| `Bytes.equal (left, right)` | True exactly when both byte sequences are equal. |
| `Bytes.append_byte (bytes, n)` | `BytesAppended` containing the original sequence followed by byte n when `0 <= n <= 255`; otherwise `InvalidByte`. The input is unchanged. |
| `Bytes.at (bytes, i)` | `ByteAt(n)` for the unsigned byte at zero-based index i; otherwise `InvalidIndex`. Negative, unrepresentable and out-of-range indices are invalid. |
| `String.to_utf8 text` | Bytes containing exactly the text's UTF-8 encoding. |
| `String.from_utf8 bytes` | `Decoded(text)` for valid UTF-8; otherwise `InvalidUtf8`. No replacement decoding occurs. |
| `String.byte_length text` | The UTF-8 byte count. |
| `String.equal (left, right)` | True exactly when the UTF-8 sequences are equal. No normalization occurs. |

`Bytes` and `String` in this table name the canonical builtin modules, independent
of import spelling. The operation retains its evaluated inputs. Persistent
output backing and result constructors use managed preparation, initialization
and publication. Retaining an ordinary callable does not replay input
evaluation or completed construction. Immediate results need no backing record.

Complete traversal, size checks and result preparation are charged before
publication. Internal work/storage exhaustion is terminal. Native invocation, foreign memory
access and encoding conversion are not implicit in any of these operations.

## Native symbol execution

Write `a_p` for an Address value whose private data pointer is `p`, and `a_null`
for the null Address. These are metavariables for existing opaque runtime values,
not Ash constructors, literals, integers or image constants. Pointer equality
here means data-pointer equality, including null; it establishes neither
allocation identity nor validity. Address copies preserve the pointer and
create no allocation, release or resource dependency.

Let `f_null`, `f_is_null` and `f_equal` denote the canonical builtin function
values exported as `null`, `is_null` and `equal` by `@builtin.foreign`. Ordinary
application evaluates the function and its one argument before these rules use
the existing `APPLY_ARGUMENT` frame. `tuple_fields(heap, value)` follows only
ordinary heap aliases and reads an ordinary tuple cell in source order; it does
not inspect memory behind an Address. The three value rules leave the Ash heap
and continuation below the application unchanged and perform no foreign call.

```sequent
family address-value-steps:
  E-Address-Null :=
    ===>
    CONFIG(heap, environment, (), APPLY_ARGUMENT(f_null) :: continuation) -> CONFIG(heap, environment, a_null, continuation)

  E-Address-Is-Null :=
    b is true exactly when p is the null data pointer
    ===>
    CONFIG(heap, environment, a_p, APPLY_ARGUMENT(f_is_null) :: continuation) -> CONFIG(heap, environment, b, continuation)

  E-Address-Equal :=
    tuple_fields(heap, pair_value) = (a_p, a_q)
    b is true exactly when p and q are equal data pointers
    ===>
    CONFIG(heap, environment, pair_value, APPLY_ARGUMENT(f_equal) :: continuation) -> CONFIG(heap, environment, b, continuation)
```

The internal term `NativeInterpret(body, interpretations)` denotes the validated
Effect Core boundary described in [Elaboration](elaboration.md#surface-erasure).
Its entries retain exact original symbols and their effect instances.
`NATIVE(interpretations, boundary_environment)` is a lexical continuation
boundary, not a source value, host token or resource owner. Entering it preserves
the body environment; ordinary body completion removes only that boundary.

```sequent
family native-boundary-steps:
  E-Native-Enter :=
    ===>
    CONFIG(heap, environment, NativeInterpret(body, interpretations), continuation) -> CONFIG(heap, environment, body, NATIVE(interpretations, environment) :: continuation)

  E-Native-Body-Return :=
    ===>
    CONFIG(heap, environment_value, value, NATIVE(interpretations, boundary_environment) :: continuation) -> CONFIG(heap, environment_value, value, continuation)
```

A sealed primitive request evaluates its operand once before direct native or
compiler-host dispatch. Native lookup searches lexical native interpretation
boundaries for the exact operation and instance. It invokes no Source handler
and captures no continuation. Unrelated boundaries remain in place.

The request frame retains its exact instance and operation and saves the lexical
instantiation before evaluating the operand.
The following rule introduces the frame consumed by the native return rules.

```sequent
E-Primitive-Request :=
  request_instantiation = instantiation(environment)
  ===>
  CONFIG(heap, environment, Request(instance, operation, operand), continuation) -> CONFIG(heap, environment, operand, REQUEST(instance, operation, request_instantiation) :: continuation)
```

`entry` retrieves the exact original symbol for the operation from the selected
boundary, together with its handled effect instance. That instance is compared
under the boundary's saved lexical instantiation, while the request uses its own
saved instantiation. `linked_binding(symbol)` retrieves the generated host's typed bridge callback,
not a C callback argument or an Ash function pointer. It is associated
with that same original symbol; equal display names or operation coordinates
alone do not authenticate a replacement binding.

`marshal(heap, domain, operand_value) = arguments, keepalive` is metanotation
for the supported source-to-C mapping, not a source operation or a new memory
interface. For whole Unit and `()`, the argument vector and `keepalive` are empty.
For an admitted Address-like slot and its opaque pointer value `a_p`, they are
`[p]` and empty. Foreign-abstract slots use only their authenticated native
erasure; this supplies no Ash representation conversion. For eligible whole
Bytes and `bytes`, they are `[backing(bytes)]` and `[bytes]`. An admitted
scalar slot passes its value in the corresponding C scalar type. For a flat
tuple of admitted slots, `tuple_fields` supplies its fields and these
argument vectors and retained Bytes values concatenate in source order.
Symbols with Scope parameters or a nonempty phase contract cannot marshal
Bytes or machine scalar slots. `backing(bytes)` denotes its
existing readonly backing pointer; retaining that Bytes value keeps this backing alive.
No length, terminator, encoding conversion, copying or mutable view is added.
Empty Bytes promises no readable byte, and its pointer does not encode emptiness.
Unsupported source domains have already been rejected statically.

The callback-outcome premise describes one synchronous external invocation, not
a pure query or a retryable test. Its Bytes `keepalive` values remain retained
from marshaling through callback return and result conversion. An Address reply
preserves its pointer, including null; a C void reply becomes `()` without
reading a C result. A fixed C pointer-pair reply becomes an ordinary Ash pair of
the two declared Address-like slots in source order. All fallible work needed
to accept and publish that owned reply, including actual managed tuple fields
and its heap cell, is completed before the synchronous invocation. Normal
publication afterward is infallible. The result-erasure premises
below consult the exact admitted symbol signature and formal Scope map.
`publish_prepared_pair` denotes the existing tuple initialization/publication
steps using that prepared storage; it adds no source operation or Core form.
An admitted scalar reply returns the value with its declared Ash scalar
identity. Its integer representation or floating encoding is preserved as
transported by the C ABI. A scalar reply uses no managed pair storage.
A `Bytes` reply returns a fixed two-word C slice `{ const uint8_t *ptr; size_t len; }`
in SysV integer return registers (`rax`/`rdx`). If `len == 0`, the bridge returns
an empty managed `Bytes` without dereferencing `ptr` and the evaluator charges 1
work unit. If `ptr == NULL` and `len > 0`, the runtime terminates with a
foreign-binding failure. Otherwise, the bridge checks the bounded copy capacity
(1 GiB), reserves packed-byte storage, and copies `len` bytes synchronously
before returning; Ash does not take ownership of or free `ptr`, and the
evaluator charges runtime work proportional to `len + 1`.
These rules consume only the request frame and return to the same continuation,
including every crossed and selected boundary. They create no clause owner, captured continuation, resume or discard capability.

```sequent
family native-request-steps:
  E-Native-Address-Return :=
    requested = instantiate(instance, request_instantiation)
    continuation = prefix ++ NATIVE(interpretations, boundary_environment) :: outer
    no boundary in prefix accepts requested
    entry(interpretations, operation) = symbol, handled
    instantiate(handled, instantiation(boundary_environment)) = requested
    linked_binding(symbol) = callback
    marshal(heap, domain(symbol), operand_value) = arguments, keepalive
    result_erasure(symbol) = data pointer
    callback(arguments) returns data pointer p while keepalive is retained
    ===>
    CONFIG(heap, environment_value, operand_value, REQUEST(instance, operation, request_instantiation) :: continuation) -> CONFIG(heap, environment_value, a_p, continuation)

  E-Native-Scalar-Return :=
    requested = instantiate(instance, request_instantiation)
    continuation = prefix ++ NATIVE(interpretations, boundary_environment) :: outer
    no boundary in prefix accepts requested
    entry(interpretations, operation) = symbol, handled
    instantiate(handled, instantiation(boundary_environment)) = requested
    linked_binding(symbol) = callback
    marshal(heap, domain(symbol), operand_value) = arguments, keepalive
    result_erasure(symbol) = machine scalar k
    callback(arguments) returns scalar s of kind k while keepalive is retained
    frame = REQUEST(instance, operation, request_instantiation)
    before = CONFIG(heap, env, operand_value, frame :: continuation)
    ===>
    before -> CONFIG(heap, env, s, continuation)

  E-Native-Pair-Return :=
    requested = instantiate(instance, request_instantiation)
    continuation = prefix ++ NATIVE(interpretations, boundary_environment) :: outer
    no boundary in prefix accepts requested
    entry(interpretations, operation) = symbol, handled
    instantiate(handled, instantiation(boundary_environment)) = requested
    linked_binding(symbol) = callback
    marshal(heap, domain(symbol), operand_value) = arguments, keepalive
    result_erasure(symbol) = fixed pair of data pointers
    all work and reply storage prepared before callback invocation
    callback(arguments) returns (p, q) while keepalive is retained
    publish_prepared_pair(heap, reply_storage, a_p, a_q) = heap_1, pair_value
    ===>
    CONFIG(heap, environment_value, operand_value, REQUEST(instance, operation, request_instantiation) :: continuation) -> CONFIG(heap_1, environment_value, pair_value, continuation)

  E-Native-Bytes-Return :=
    requested = instantiate(instance, request_instantiation)
    continuation = prefix ++ NATIVE(interpretations, boundary_environment) :: outer
    no boundary in prefix accepts requested
    entry(interpretations, operation) = symbol, handled
    instantiate(handled, instantiation(boundary_environment)) = requested
    linked_binding(symbol) = callback
    marshal(heap, domain(symbol), operand_value) = arguments, keepalive
    result_type(symbol) = Bytes
    callback(arguments) returns slice (ptr, len) while keepalive is retained
    len <= 1 GiB and (len = 0 or ptr != NULL)
    copy_managed_bytes(heap, ptr, len) = heap_1, bytes_value
    charge_work(len + 1) succeeds
    ===>
    CONFIG(heap, environment_value, operand_value, REQUEST(instance, operation, request_instantiation) :: continuation) -> CONFIG(heap_1, environment_value, bytes_value, continuation)

  E-Native-Void-Return :=
    requested = instantiate(instance, request_instantiation)
    continuation = prefix ++ NATIVE(interpretations, boundary_environment) :: outer
    no boundary in prefix accepts requested
    entry(interpretations, operation) = symbol, handled
    instantiate(handled, instantiation(boundary_environment)) = requested
    linked_binding(symbol) = callback
    marshal(heap, domain(symbol), operand_value) = arguments, keepalive
    result_type(symbol) = Unit
    callback(arguments) returns C void while keepalive is retained
    ===>
    CONFIG(heap, environment_value, operand_value, REQUEST(instance, operation, request_instantiation) :: continuation) -> CONFIG(heap, environment_value, (), continuation)
```

These transitions apply under the declaration's assumed native signature and
readonly backing contract. The compiler does not verify foreign correctness or
termination. For fixed bindings and a fixed external outcome sequence, each
returning invocation determines one result and one continuation step. A callback
that does not return supplies no return step; the rules promise no progress of
foreign code. External effects are not represented by an additional Ash heap or
foreign-world object, and Unit-returning calls may still have external effects.

Internal work/storage, binding or callback-interface failures are terminal
runtime failures, not source error constructors or alternative successful
transitions. Failure after an invocation does not retry it or undo its external
effects. Bindings express ordinary error results and explicit release calls in Ash; an
Address result alone triggers no release. Native code must not mutate or free
managed Bytes. Retained or returned backing pointers require the binding module
to keep the original Bytes alive for every later native use; producing `a_p`
does not capture or infer this relation.

No arbitrary memory read/write, Address-to-Bytes/String conversion,
out-pointer storage or compiler-managed foreign lifecycle is supplied.
Explicit ordinary consuming calls govern resource completion.

## Observation

Successful evaluation retains managed backing through result observation and
required completion. Supported evaluation/observation ownership retains that
backing through aliases and releases it when its last owner is dropped.
Returning from evaluation does not release backing needed for later observation.
This is not a source release capability or finalizer. The result value remains
paired with its heap. The observation pairs that value with the closed result
type established for `main`. Observation renders tuples and constructors
structurally. A constructor with a tuple
payload renders its components as constructor fields. A location already on
the active rendering path renders as `<cycle>`. Removing a location from the
active path after its subtree means shared acyclic data renders in full at each
occurrence. Function values render as `<function>`. Address values render as `<address>`
without disclosing or dereferencing the pointer.

A completed `newtype` value renders exactly as its representation value because
no wrapper or constructor tag reaches the heap. The observation's separately
retained closed result type still renders the nominal newtype spelling and its
applied type arguments. Nested ordinary data in a representation keeps its
ordinary structural rendering and allocation. Observation performs no runtime
nominal-registry lookup and adds no special newtype value case.

Evaluation reports uninitialized access, alias loops, invalid locations, an
impossible complete-pattern failure, malformed effect control, and runtime
capacity exhaustion as structured internal runtime failures. They are not
source-language error outcomes.

The executable test `dynamic_cyclic_data_observation_is_finite` checks guarded
allocation and active-path rendering:

```ash
type Stream =
    Next(Int, Stream)

main : Unit -> Stream
main () = {
    let rec ones : Stream = Next(1, ones)
    ones
}
```

## Derived multi-step notation

The relation `configuration ->* configuration'` is the reflexive transitive
closure of the configuration step `->`. It is useful for derivations but does
not form a second normative evaluation relation.

```sequent
family derived-multi-step:
  E-Multi-Refl :=
    ===>
    configuration ->* configuration

  E-Multi-Step :=
    configuration_1 -> configuration_2
    configuration_2 ->* configuration_3
    ===>
    configuration_1 ->* configuration_3
```

`E-Multi-Refl` permits zero steps. `E-Multi-Step` prefixes one normative step to
a derived sequence.

## Representative derivations

The following matrix connects each derivation to its executable specification
test. Every case first enters its module's recursive global group and applies
`main` through `E-Let-Rec-Allocate`, `E-Let-Rec-Body`, and `E-Beta`. The matrix
lists the principal rules after that common entry prefix. The prose derivations omit grouping erased by elaboration and use renamed
binders where needed to show distinct lexical identities. In the traces below,
`E-Add-Values`, `E-Add-Right`, and `E-Multiply-Values` abbreviate the prelude
integer addition and multiplication steps described in
[Primitive operations](#primitive-operations).

| Case | Executable test | Principal rule sequence |
| --- | --- | --- |
| `V-003` | `dynamic_binding_derivation_example_v003_is_executable` | `E-Let-Enter`, `E-Let-Continue`, `E-Add-Values` |
| `V-001` | `dynamic_primitive_derivation_example_v001_is_executable` | `E-Add-Right`, `E-Multiply-Values`, `E-Add-Values` |
| `V-002` | `dynamic_application_derivation_example_v002_is_executable` | `E-Beta`, `E-Add-Values` |
| `V-004` | `dynamic_capture_derivation_example_v004_is_executable` | `E-Let-Enter`, `E-Let-Continue`, `E-Beta`, `E-Add-Values` |
| `V-008` | `dynamic_nested_application_derivation_example_v008_is_executable` | Strict application frames, two `E-Beta` steps, and integer primitives |

### Binding and shadowing: V-003

```ash
main : Unit -> Int
main () = {
    let value = 1
    let value = value + 1
    value
}
```

Elaboration gives the two `value` binders distinct identities. The first
`E-Let-Continue` extends the environment for the second initializer.
`E-Add-Values` produces `2`, and the second continuation extends the result
environment with that integer value. Thus `main ()` evaluates to `2`.

### Primitive precedence: V-001

```ash
main : Unit -> Int
main () = 1 + 2 * 3
```

Precedence produces `1 + (2 * 3)`. Because the left addition operand is already
a value, `E-Add-Right` carries the `E-Multiply-Values` step to obtain `1 + 6`.
`E-Add-Values` then produces `7`.

### Application: V-002

```ash
increment : Int -> Int
increment value = value + 1

main : Unit -> Int
main () = increment 41
```

The module's `increment` and `main` globals elaborate as one two-member
recursive binding. `E-Let-Rec-Allocate` installs both function templates
without allocating a data slot. The empty initialization sequence enters the
generated entry application through `E-Let-Rec-Body`. The common entry
`E-Beta` enters the body of `main`; looking up `increment` then materializes its
closure. A second `E-Beta` extends that closure's captured environment with the
integer value `41`, and `E-Add-Values` produces `42`.

### Lexical capture: V-004

```ash
main : Unit -> Int
main () = {
    let offset = 40
    let add_offset : Int -> Int = fn(value) {
        value + offset
    }
    add_offset 2
}
```

The first `E-Let-Continue` binds the integer value `40` directly. The function
captures that lexical environment, and the second binding stores the closure
value directly. `E-Beta` extends the captured environment with the integer
value `2`; `E-Add-Values` then produces `42`. This is lexical rather than
dynamic scope.

### Nested application: V-008

```ash
increment : Int -> Int
increment value = value + 1

fn double(value : Int) -> Int {
    value * 2
}

main : Unit -> Int
main () = double (increment 20)
```

The three globals elaborate as one recursive group. Allocation installs the
`increment`, `double`, and `main` function templates in the recursive
environment; it allocates no data slots. After the common entry `E-Beta` enters
the body of `main`, strict application frames evaluate `increment 20` before
applying `double`: `E-Beta` enters `20 + 1`, then `E-Add-Values` produces `21`.
The outer `E-Beta` enters `21 * 2`, and `E-Multiply-Values` produces `42`.

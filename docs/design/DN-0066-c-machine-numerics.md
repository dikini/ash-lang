# DN-0066: C machine numerics

- ID: `DN-0066`
- Status: accepted
- Related: [DN-0023](DN-0023-interfaces-and-implementations.md),
  [DN-0037](DN-0037-ash-authored-foreign-library-interfaces.md),
  [DN-0040](DN-0040-floating-point-semantics-and-representation.md),
  [DN-0042](DN-0042-native-interaction-and-efficient-data.md),
  [DN-0045](DN-0045-native-compilation-and-interactive-execution.md),
  [DN-0057](DN-0057-checked-ffi-module-boundaries.md),
  [DN-0067](DN-0067-operand-first-expression-macros.md)

The accepted Linux slice admits the canonical machine scalars, explicit
conversions, same-type checked integer arithmetic, and fixed-prototype scalar
C calls. The mapping and `libm` bindings use ordinary Ash modules. The
compiler checks the exact scalar types at foreign slots. The retained slice
also includes contextual `F32` and `F64` literals and explicitly selected
division with per-operation floating-point status. See the
[machine scalar specification](../../spec/static-semantics.md#machine-scalars),
[Linux math bindings](../../libraries/README.md#floating-point-status-on-linux-x86-64),
and [machine numerics tests](../../tests/machine_numerics.rs).

## Question

How should Ash support mathematical integers, C machine numerics, and future
numeric types side by side? Each type needs an account of its arithmetic,
comparisons, and exceptional cases. The first consumer of the C types is the
system math library (`libm` on Linux). Existing Ash numerics, including
arbitrary-precision `Int`, keep their types, literals, and operations.

## Boundary before machine scalars

Ash already checks foreign declarations against a named ABI profile and links
admitted signatures through generated hosts. The current profile is
`x86_64-unknown-linux-gnu`. Its admitted foreign slots cover pointers and
associated forms, with `Unit` for a void result. Numeric arguments and results
are explicitly excluded. Each symbol carries its own effect requirement.
[Static semantics](../../spec/static-semantics.md#source-foreign-declarations).

The standard prelude's `Int` operations `+` and `*` return mathematical
integers, and its `==` compares two `Int` operands and returns `Bool`.
[Static semantics](../../spec/static-semantics.md#primitive-operations),
[dynamic semantics](../../spec/dynamic-semantics.md#primitive-operations).

## Candidate direction

Define Ash's machine scalar types, their behaviour in the evaluator, and
the Ash library mappings for C parameter and result types on each target ABI.
Design the named arithmetic and comparison interfaces before choosing their
operator notation. Use the target C implementation as the reference for the
results and observable exceptions of the C-compatible implementations.
The baseline has no implicit casts, including C's integer promotions and
usual arithmetic conversions.

The future LLVM sketches test whether those source and library choices can
support efficient native code. The first design and implementation scope
covers Ash syntax, libraries, the evaluator, and the existing foreign-call
path.

## Machine scalar types

| Ash type | Future LLVM type | Width |
| --- | --- | --- |
| `I8`, `U8` | `i8` | 8 bits |
| `I16`, `U16` | `i16` | 16 bits |
| `I32`, `U32` | `i32` | 32 bits |
| `I64`, `U64` | `i64` | 64 bits |
| `F32` | `float` | IEEE 754 binary32 |
| `F64` | `double` | IEEE 754 binary64 |
| `ISize`, `USize` | `iN` | Target default data-pointer width |

LLVM integer types carry a width. Ash retains signedness when choosing
instructions such as `sdiv` or `udiv`. `ISize` and `USize` use the default
data-pointer width of the selected target profile. A future LLVM backend
would check that width against its data layout. Both types would lower to
`i64` on the two x86-64 profiles here. Admit ordinary integral pointer
layouts first. When pointer representation and address widths differ, the
meaning of pointer-sized integers needs a separate decision.
[LLVM types and data layout](https://llvm.org/docs/LangRef.html#data-layout).

## Integer widths and C type names

Use the target's `<stdint.h>` for the C counterparts of the fixed-width
integer types. Its `intN_t` and `uintN_t` typedefs specify width and no
padding bits. The target C implementation selects their underlying types.
[WG14 N3220, §7.22.1.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

| Bits | C signed type on GNU/Linux x86-64 | C unsigned type | Ash scalar |
| --- | --- | --- | --- |
| 8 | `signed char` | `unsigned char` | `I8`, `U8` |
| 16 | `short` | `unsigned short` | `I16`, `U16` |
| 32 | `int` | `unsigned int` | `I32`, `U32` |
| 64 | `long` | `unsigned long` | `I64`, `U64` |
| 64 | `long long` | `unsigned long long` | `I64`, `U64` |

On the initial `x86_64-unknown-linux-gnu` profile, glibc's `int32_t` is `int`
and `int64_t` is `long`, with the corresponding unsigned typedefs. Both
`long` and `long long` have 64-bit representations on this profile. They
are distinct C types, and `long long` has higher conversion rank. On Windows
x64, `long` is 32 bits.
[System V AMD64 ABI, §3.1–3.2](https://gitlab.com/x86-psABIs/x86-64-ABI/-/tree/master),
[glibc integer definitions](https://codebrowser.dev/glibc/glibc/posix/bits/types.h.html),
[WG14 N3220, §6.3.1.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf),
[Microsoft x64 ABI](https://learn.microsoft.com/en-us/cpp/build/x64-software-conventions).

Plain `char` also needs its own C identity, with signedness supplied by the
profile. Resolve `size_t`, `ptrdiff_t`, and the pointer-sized typedefs
`intptr_t` and `uintptr_t`, where available, from the target's headers.
Map them to `ISize` or `USize` when the target's representation matches.
`int_leastN_t`, `int_fastN_t`, and C23 `_BitInt(N)` have their own rules.
[WG14 N3220, §6.2.5, §7.21, and §7.22.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

Map C `float` to `F32` and `double` to `F64` on the initial profile. C
`long double` uses the x87 extended format and a distinct calling convention
on this profile. The first `libm` exercise needs `float` and `double`, plus
an integer fixture to check scalar integer argument and return handling.
[System V AMD64 ABI, §3.1–3.2](https://gitlab.com/x86-psABIs/x86-64-ABI/-/tree/master).

## Platform mapping library

Provide a common Ash library API for C scalar types, with a mapping module for
each supported ABI profile. A binding would import the module for its declared
`foreign library` profile. A qualified name such as `C.Long` would describe
the C type in the prototype, with the library supplying its equivalent Ash
value type. The library can start with one explicitly imported module for
`x86_64-unknown-linux-gnu`. Windows x64 illustrates a future mapping.

| C declaration | GNU/Linux x86-64 value type | Windows x64 value type |
| --- | --- | --- |
| `long` | `I64` | `I32` |
| `unsigned long` | `U64` | `U32` |
| `int64_t` | `I64` | `I64` |
| `uint64_t` | `U64` | `U64` |

The width and value range of `I64` stay the same across profiles. For a
prototype written with `int64_t`, the library uses the target's `<stdint.h>`
to establish which C type that typedef denotes. For a prototype written with
`long`, the library uses the target's C implementation and ABI to establish
the representation and how it is passed. Use the declaring headers for other
typedefs, including `<stddef.h>` for `size_t` and `ptrdiff_t`.
[WG14 N3220, §7.21 and §7.22](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf),
[System V AMD64 ABI](https://gitlab.com/x86-psABIs/x86-64-ABI/-/tree/master),
[Microsoft x64 ABI](https://learn.microsoft.com/en-us/cpp/build/x64-software-conventions).

The mapping aliases each C type's representation to an Ash scalar. It also
records the exact C type. On Linux, `long` and `long long` both lower to
`i64` through `I64` and retain distinct identities in foreign prototypes.
The compiler and native bridge use the mapping to check slots and pass
arguments and results under the declared profile. A mapping for a different
profile or a missing scalar entry should be diagnosed when checking the
declaration. The sketches below retain nominal C types in Ash. A transparent
alias would make `C.Long` and `C.LongLong` the same Ash value type on Linux.
That design would record the exact C type on the foreign slot instead.

Keep mappings in Ash library source and check them with the target C compiler
and headers. Check width and signedness as well as C type compatibility
where the entry asserts a typedef's identity. This lets the library serve
bindings for a target even when Ash itself is running on a different host.

### Identity mappings at the C boundary

Prefer an identity mapping for every admitted scalar pair. Once the target
profile and exact C type match, passing a value to C or returning it to Ash
preserves the value and its representation wherever the ABI preserves that
representation. The bridge moves the scalar according to the C calling
convention, including any argument or result extension required by the ABI.
The value needs no narrowing, rounding, or Ash wrapper in transit. Static
types such as `C.Long` still control which values a slot admits.

Record the actual ABI and format for each pair. A floating-point mapping
should preserve signed zero and the encodings the target ABI transports,
including NaN payloads where supported. Document any limits separately,
such as padding in an extended floating format or an ABI that changes an
encoding in transit. Ash can omit a direct mapping until it can state what
the bridge preserves.

### Example mapping modules

The supported GNU/Linux mapping is
[libraries/cabi/linux-x64/scalar.ash](../../libraries/cabi/linux-x64/scalar.ash).
It aliases canonical scalars whose C type identities already match the GNU
headers. `Long` aliases `I64`, and `LongLong` aliases the distinct
`CLongLong`. A client explicitly configures the `cabi` root and uses the
literal `"x86_64-unknown-linux-gnu"` profile. The Windows sketch describes
a future backend and mapping.

These sketches use a proposed `foreign scalars` declaration. Each `scalar`
entry introduces a distinct Ash type, names its representation, and records
the exact C type under the module's ABI profile. The syntax is illustrative.

GNU/Linux x86-64, `cabi/linux-x64/scalar.ash`:

```ash
pub foreign scalars {
    profile "x86_64-unknown-linux-gnu"
    scalar Long : I64 { c_type "long" }
    scalar ULong : U64 { c_type "unsigned long" }
    scalar LongLong : I64 { c_type "long long" }
    scalar ULongLong : U64 { c_type "unsigned long long" }
    scalar Float : F32 { c_type "float" }
    scalar Double : F64 { c_type "double" }
}
```

Windows x64, `cabi/windows-x64/scalar.ash`:

```ash
pub foreign scalars {
    profile "x86_64-pc-windows-msvc"
    scalar Long : I32 { c_type "long" }
    scalar ULong : U32 { c_type "unsigned long" }
    scalar LongLong : I64 { c_type "long long" }
    scalar ULongLong : U64 { c_type "unsigned long long" }
    scalar Float : F32 { c_type "float" }
    scalar Double : F64 { c_type "double" }
}
```

On Linux, `C.Long` and `C.LongLong` both use `I64` storage. A foreign slot
declared as `C.Long` requires a `C.Long` argument. Supplying `C.LongLong`
fails type checking even there. The bridge uses the C type recorded by the
selected entry, so the declaration for `long` keeps that prototype on both
platforms.

### One binding for C `long`

Both builds use the same C function:

```c
long echo_long(long value) {
    return value;
}
```

In this sketch, the Ash build selects the `@cabi` module root from the target.
Each root contains a `scalar.ash` that exports `Long` for the C type `long`.
The same Ash source is used for both builds:

```ash
import @cabi.scalar as C

pub foreign library Echo {
    profile target
    symbol EchoLong : C.Long -> C.Long { name "echo_long" }
}
```

| Build target | Directory used for `@cabi` | Representation of `C.Long` |
| --- | --- | --- |
| `x86_64-unknown-linux-gnu` | `cabi/linux-x64` | `I64` |
| `x86_64-pc-windows-msvc` | `cabi/windows-x64` | `I32` |

The proposed `profile target` resolves to the build target and requires the
selected mapping to declare that same profile. Resolution happens before
the foreign signature is checked. `EchoLong` resolves to a C `long` argument
and result in both builds. The bridge passes a 64-bit signed value on Linux
and a 32-bit signed value on Windows. For example, `3,000,000,000` fits the
Linux `C.Long` range and falls outside the Windows `C.Long` range. A build
that selected the Linux mapping for a Windows target would reject the profile
mismatch while checking the binding.

Ash already has [configured named module roots](../../spec/name-resolution.md).
Selecting a root by target, writing `profile target`, and using numeric
foreign slots are proposals in this example. The current
[foreign declaration syntax](../../spec/syntax.md) takes a quoted profile.

## Explicit conversions

The baseline requires an explicit conversion to change a value's numeric
type, even when both types have the same representation. A foreign call
marshals a value of its declared type. For arithmetic that C would perform
after converting its operands, the caller supplies operands of the resulting
type explicitly. For example, C adds two `unsigned short` values as `int` on
the initial profile. In Ash, prepare two mapped `int` values and call `add`
on that pair. This note uses `C.SignedInt` as a working name for the mapped C
type. Whether each `cabi` library supplies explicit C-style cast functions
remains a separate decision.
[WG14 N3220, §6.3](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

## Named numeric interfaces

Start with same-type operands for `add`, `sub`, `mul`, `div`, and `rem`.
One type parameter `A` names both operands and the successful scalar result.
For these C operations the common operand type, after C's conversions,
determines the scalar result. Ash takes operands already of that type.
Each operation has one implementation per admitted type.
[WG14 N3220, §6.3.1.8 and §6.5.6–7](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

With eight fixed-width integer types, supporting every ordered operand pair
gives 64 cases per operation. Enumerating them takes 64 implementations even
with one result per pair. Same-type operations need eight if all eight types
support them. For the five standard C signed and unsigned pairs from
`signed char` through `long long`, the full set would have 100 cases.

The first C arithmetic API on the initial profile can start with six
implementations per operation. `int`, `long`, `long long`, and their three
unsigned counterparts are the standard pairs that keep their type under
C's integer promotions. `char` and `short` variants still have ABI mappings.
A caller can explicitly convert their values to the type C would use for
arithmetic. Exact-width typedef aliases do not add a C type, while `long`
and `long long` count separately even when they share a representation.
[WG14 N3220, §6.2.5 and §6.3.1.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

### Arithmetic result and failure

Each operation returns `A` on success, so callers can pass its result
directly to the next operation. Returning `ArithmeticResult<A>` from each
call would require handling a result between the calls. A candidate is to
express checked arithmetic failure in the method's effect row:

```ash
type ArithmeticError = ZeroDivisor
    | Unrepresentable
    | InvalidShift

interface Add<A> {
    add : (A, A) -> A ! {ArithmeticFailure<A>}
}

interface Div<A> {
    div : (A, A) -> A ! {ArithmeticFailure<A>}
}
```

For five values of type `A`, `add(add(add(a, b), c), add(d, e))` has value
type `A`. The calls contribute the same failure requirement to the enclosing
computation. A caller could handle failure for the whole computation and
choose a value-or-error result at that boundary.

`ArithmeticFailure<A>` is a proposed compile-time requirement. The runtime
code checks the operands, performs the operation on success, and reports an
`ArithmeticError` through an explicit encoding on failure. For example, an
encoding can pass success and failure continuations. If an inner addition
takes the failure path, the code can send the error to the enclosing caller
without invoking the success continuation that runs the remaining additions.
Recovery would require code that explicitly supplies a replacement value.
The choice of encoding and the handling API remain open.

The signatures above use a fixed row for each interface. An addition
implementation that is total, such as C unsigned addition, needs no
arithmetic failure check. A single interface with a fixed failure row would
still advertise that requirement for unsigned calls. Supporting a row that
varies by implementation needs further design. Current Ash admits effect
rows on method arrows and does not admit `EffectRow` parameters on interfaces.
[Static semantics](../../spec/static-semantics.md#computation-types-and-effect-rows).

`Sub`, `Mul`, and `Rem` use the same operand and successful result shapes.
`rem` covers C integer `%`. Floating-point remainder functions such as
`fmod` belong to the C math library binding. Unary operations such as `neg`
and complement take one value. Shift interfaces need a separate choice for
the count type. The shifted value determines their successful result type.

For admitted operands, compare the successful scalar result with the target
C operation on the same types. C unsigned arithmetic wraps at the result
width. Signed arithmetic with a representable result is exact. Integer
division truncates toward zero, with the remainder defined using that
quotient. Use the target's documented behaviour for implementation-defined
cases admitted by an implementation. [WG14 N3220, §6.2.5 and §6.5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

Check the divisor and quotient representability before executing integer
`div` or `rem`. For inputs that C leaves undefined, the effect candidate
reports the error before executing the operation. The same mechanism can
report signed overflow or invalid shift counts. Computational bottom
concerns evaluation that produces no value, so its treatment is a separate
decision.

Floating-point arithmetic can produce a scalar and raise a C status flag
in the same operation. Keep both in the contract for an exception-aware
implementation. For example, under an IEC 60559 profile with traps disabled,
dividing a positive finite number by positive zero can return positive
infinity and raise the divide-by-zero flag. Record rounding, evaluation
precision, and observable flags for the selected C profile.
[WG14 N3220, Annex F](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

### Worked `I32` example

Consider `div(add(a, b), c)` with three `I32` values. The effectful
signatures above describe the desired direct call form. The following
library sketch uses ordinary Ash functions to make the control explicit.
The example uses `ArithmeticError` from above. Its proposed `@builtin.i32`
module supplies `I32` and two checked primitives:

- `checked_add : (I32, I32) -> Checked` yields `Value(sum)` or
  `Unrepresentable` if the sum overflows.
- `checked_div : (I32, I32) -> Checked` yields `ZeroDivisor` for a zero
  divisor and `Unrepresentable` for `I32`'s minimum value divided by `-1`.
  On other inputs it yields `Value(quotient)` with truncation toward zero.

The library adapts the private primitive result to a choice between two
functions. `A` is the successful scalar type. `R` is the result type of the
enclosing computation, chosen by its caller.

```ash
import @builtin.i32 as Prim

interface Add<A> {
    add_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

interface Div<A> {
    div_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

dispatch<R> : (Prim.Checked, Prim.I32 -> R, ArithmeticError -> R) -> R
dispatch (Prim.Value(value), next, fail) = next(value)
dispatch (Prim.ZeroDivisor, next, fail) = fail(ZeroDivisor)
dispatch (Prim.Unrepresentable, next, fail) = fail(Unrepresentable)

impl Add<Prim.I32> {
    add_then (a, b, next, fail) = dispatch (Prim.checked_add(a, b), next, fail)
}

impl Div<Prim.I32> {
    div_then (a, b, next, fail) = dispatch (Prim.checked_div(a, b), next, fail)
}

type ArithmeticResult<A> = ArithmeticValue(A)
    | ArithmeticFailure(ArithmeticError)

pub checked_arithmetic<A> : (
    (
        A -> ArithmeticResult<A>,
        ArithmeticError -> ArithmeticResult<A>
    ) -> ArithmeticResult<A>
) -> ArithmeticResult<A>
checked_arithmetic run = {
    let finish = fn(value) {
        ArithmeticValue(value)
    }
    let fail = fn(problem) {
        ArithmeticFailure(problem)
    }
    run(finish, fail)
}

divide_sum : (Prim.I32, Prim.I32, Prim.I32) -> ArithmeticResult<Prim.I32>
divide_sum (a, b, c) = checked_arithmetic (fn((finish, fail)) {
    let divide = fn(sum) {
        div_then (sum, c, finish, fail)
    }
    add_then (a, b, divide, fail)
})
```

If addition succeeds, `divide` receives the `I32` sum. If it fails, `fail`
returns the boundary result and `divide` is skipped. Division reuses the
same `fail` function. The boundary constructs one `ArithmeticResult<I32>`.

| Inputs `(a, b, c)` | Boundary result |
| --- | --- |
| `(8, 7, 3)` | `ArithmeticValue(5)` |
| `(8, 7, 0)` | `ArithmeticFailure(ZeroDivisor)` |
| `(2147483647, 1, 0)` | `ArithmeticFailure(Unrepresentable)` from addition |
| `(-2147483648, 0, -1)` | `ArithmeticFailure(Unrepresentable)` from division |

The private `Checked` match and continuation calls are costs to measure in
the evaluator.

### Checked notation for raw `I32` operands

The proposed notation accepts raw `I32` values and hands each successful
scalar directly to the next continuation. The notation supplies both
continuations at the boundary:

```ash
import arithmetic (syntax checked)

summarize : (I32, I32, I32, I32, I32) -> ArithmeticResult<I32>
summarize (a, b, c, d, e) = checked (a + b + (c + d) / e)
```

With this grouping, addition computes `a + b` first. On success the
continuation computes `c + d`, divides by `e`, then adds the two
intermediate results. An expansion into ordinary library calls looks like
this:

```ash
summarize : (Prim.I32, Prim.I32, Prim.I32, Prim.I32, Prim.I32) -> ArithmeticResult<Prim.I32>
summarize (a, b, c, d, e) = checked_arithmetic (fn((finish, fail)) {
    let after_left : Prim.I32 -> ArithmeticResult<Prim.I32> = fn(left) {
        let after_numerator = fn(numerator) {
            let after_division = fn(right) {
                add_then(left, right, finish, fail)
            }
            div_then(numerator, e, after_division, fail)
        }
        add_then(c, d, after_numerator, fail)
    }
    add_then(a, b, after_left, fail)
})
```

Each checked operation receives the same failure continuation. If
`a + b` overflows, the right-hand part of the expression is skipped.
If both inner additions succeed and `e` is zero, division reports
`ZeroDivisor`. Overflow in the final addition goes to the same boundary.
With `(8, 7, 8, 7, 3)` the boundary returns `ArithmeticValue(20)`.

A library could export the notation as a procedural syntax declaration:

```ash
pub syntax checked $body:expr => using lower_arithmetic
```

The transformer reads the arithmetic grouping and emits scoped, hygienic
calls to the library's `add_then` and `div_then` methods. The checker then
selects the implementations using the operand types. The `I32` example
includes a generated continuation annotation that fixes the type of the
final addition. The transformation can evaluate each operand expression
once, when its place in the chain is reached. Its scalar goes straight to
the current continuation.

The exact source form needs `/` in the expression grammar at
multiplicative precedence. Current Ash accepts `+` and `*` at these levels.
The existing expression syntax API exposes the captured fragment for a
library transformer. The expansion and the `checked_arithmetic` runner
use ordinary functions and the existing continuation methods.
[Expression grammar](../../spec/syntax.md),
[compiler syntax interface](../../spec/syntax-expansion.md#canonical-syntax-interface).

### Direct calls under one arithmetic boundary

A separate API could handle scalar-returning calls inside a thunk. This
variant of `checked_arithmetic` uses Ash's existing function and application
syntax with a different signature. It needs compiler support to handle the
arithmetic requirement and connect the selected scalar methods to their
continuation entries:

```ash
checked_arithmetic<A> : (Unit -> A ! {ArithmeticFailure<A>}) -> ArithmeticResult<A>

divide_sum : (I32, I32, I32) -> ArithmeticResult<I32>
divide_sum (a, b, c) = {
    checked_arithmetic (fn(_) {
        div(add(a, b), c)
    })
}
```

The thunk lets the boundary establish the failure path before evaluating the
body. The boundary handles `ArithmeticFailure<I32>` and produces either
`ArithmeticValue` or `ArithmeticFailure`. This signature illustrates a closed
row for the body. A version that accepts other effects must preserve their
requirements on the enclosing computation.

For the visible thunk in this example, elaboration can generate the
explicit continuation code above:

1. Resolve `add` and `div` using ordinary interface selection. Use the
   continuation methods attached to the selected `Add<I32>` and `Div<I32>`
   implementations.
2. Generate one success function and one failure function at the boundary.
   Call `add_then` with the operands, a continuation for division, and the
   boundary's failure function.
3. When addition succeeds, the generated continuation passes its scalar
   result to `div_then` with the same failure function. When either check
   fails, the failure function constructs the boundary result. If addition
   fails, division is skipped. A divisor expression would also be evaluated
   in the success continuation, after addition.

One candidate is to derive the scalar method from the continuation entry in
the same implementation. Thus a selected `Add<I32>.add` uses that
implementation's `add_then`, and `Div<I32>.div` uses its `div_then`. The
declaration that expresses this relationship still needs design. An ordinary
expression macro expands before name resolution. Elaborating calls by their
selected method identity belongs after interface selection. The effect row
records the requirement. The elaborated calls and functions implement its
runtime behaviour. [Syntax expansion](../../spec/README.md),
[method elaboration](../../spec/elaboration.md).

The implemented [checked library](../../libraries/machine_checked.ash) uses
the closed `I32Failure` row and a builtin thunk boundary. Its `!!!`
template wraps an ordinary expression and calls the supplied function on
the first failure. The evaluator returns raw I32 values between successful
operations, and handles failure at the nearest boundary. The
[direct checked fixture](../../tests/fixtures/machine-numerics/direct_checked.ash)
covers separately typed calls, nested boundaries, intermediate overflow,
division by zero, and `MIN / -1`. Interface-selected checked operators
and handling alongside other admitted effects remain design questions.
[Direct checked I32 calls](../../spec/static-semantics.md#direct-checked-i32-calls).

For direct calls to the canonical checked `I32` add and multiply functions,
the evaluator can consume the two operands from validated Core without
allocating an argument tuple. It evaluates them left to right and uses the
existing checked kernel and failure boundary. Calls with a prebuilt tuple use
ordinary application. Source execution and restored hosts derive the same
metadata. The [operand fixture](../../tests/fixtures/machine-numerics/direct_checked_operands.ash)
covers both call forms, failure order, and nested handlers.

### Efficient checked execution

Start with fixed-width scalar values and typed arithmetic primitives in the
existing evaluator. Resolve the interface implementation as usual. When its
machine primitive and operand types are known, execute that primitive
directly. Preserve the exact C type in the checked signature. Types with the
same width and signedness can share the evaluator's arithmetic code.

- For C unsigned `add`, `sub`, and `mul`, use the fixed-width wrapping
  operations. Every operand pair produces a result, so these operations
  need no failure branch.
- For signed `add`, `sub`, and `mul`, use the host's checked fixed-width
  operations. On success, pass the scalar directly to the next operation.
  On overflow, take the error branch before the wrapped bits can be
  observed as a C result.
- For integer `div` and `rem`, guard a zero divisor and the signed
  `MIN / -1` case before issuing either operation. A checked shift also
  needs the C conditions on its operands. Signed left shift requires a
  nonnegative left operand and a representable result as well as a valid
  count.
  [Rust checked integer operations](https://doc.rust-lang.org/std/primitive.i32.html#method.checked_div),
  [WG14 N3220, §6.5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

C23's `ckd_add`, `ckd_sub`, and `ckd_mul` report whether the mathematical
result fits the destination. C checks division's preconditions separately.
The C++26 draft exposes the same checked operations from `<stdckdint.h>`.
C++ callers can propagate the failure in `std::expected` or raise an
exception explicitly from the checked path. Rust's `checked_*` operations
return `Option` and support propagation through `?`. These APIs give
examples of separating the machine operation from the program's recovery
policy. [WG14 N3220, §7.20](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf),
[C++ draft checked operations](https://eel.is/c++draft/numerics.c.ckdint),
[C++ expected](https://eel.is/c++draft/expected),
[Rust `checked_add`](https://doc.rust-lang.org/std/primitive.i32.html#method.checked_add).

Keep success values as scalars throughout a chain of operations in the
evaluator. The compile-time effect row records the failure requirement.
Measure the evaluator's dispatch, scalar representation, and the cost of
transferring control to the failure code.

A proven operand range can remove a redundant check. Preserve source
evaluation order and the first observable failure, including intermediate
overflow in an expression whose final mathematical result would fit.

The enclosing code decides how the run continues after a numeric error. A
batch job can report the failing item and process the next one. A caller that
needs the exact result beyond the machine range can choose a wider or
mathematical calculation explicitly. The encoder must route arithmetic
failure to that code and run any required cleanup. Signed overflow itself
supplies no C result to resume with.

For floating point, use hardware arithmetic under the selected profile's
rounding, precision, subnormal, and trap rules. Preserve observable status
flags. If the API promises aggregate sticky flags for a computation, capture
them at its boundary. Define how a foreign call that changes the environment
affects subsequent Ash operations. Measure the cost of establishing and
observing that environment separately from the arithmetic.

### Future LLVM lowering example

When the implementation and an enclosing aborting handler are known, the
success continuation can lower to a fall-through and the failure
continuation to a direct branch. Both can use ordinary LLVM blocks and SSA
values. A successful scalar can go directly to its next use. An unknown
callee or an escaping continuation can still require a runtime representation.

Lower a checked `I32` addition to `llvm.sadd.with.overflow.i32`. Its result
contains an `i32` sum and an `i1` overflow bit. In the baseline lowering,
branch on that bit before passing the sum to the next operation. For
`(a + b) + c`, use one checked add per operation and route both failure
edges to the same recovery code.
Wrapping addition uses ordinary LLVM `add`. LLVM's `nsw` and `nuw` flags
promise absence of the corresponding overflow and require proof before
they can replace a check. [LLVM `add` and overflow intrinsics](https://llvm.org/docs/LangRef.html#add-instruction).

For three `I32` parameters in the System V x86-64 calling convention, the
checked path can look like this:

```asm
add edi, esi
jo overflow
add edi, edx
jo overflow
mov eax, edi
ret
```

`add` sets the overflow flag that `jo` reads. `lea` leaves the flags
unchanged, so a `jo` after `lea` would test an earlier instruction's flag.
[Intel instruction set reference, ADD and LEA](https://www.intel.com/content/dam/www/public/us/en/documents/manuals/64-ia-32-architectures-software-developer-vol-2a-manual.pdf).

#### Combining overflow branches

For a chain of side-effect-free checked additions with an aborting handler,
consider combining overflow bits and branching once. The LLVM intrinsic
produces defined wrapped bits even on overflow. With all operands already
available, the second checked addition can run speculatively. Publish its
scalar only if both bits are clear. If both are set, report the first
operation's failure. Preserve early branches where a later step has an
observable effect, can trap, or depends on a recovered value.
[LLVM overflow intrinsics](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics).

A two-add `I32` probe on Linux and Windows x86-64 produced two conditional
branches for the baseline. The combined version used a single conditional
branch and extra instructions to materialize and combine the flags. Both
versions matched a widened reference on all signed 8-bit input triples,
including the first failing operation. These were standalone lowering
probes. When the native backend is designed, compare throughput and branch
misses on representative workloads and check both variants against Ash's
observable failure and operand evaluation order.

### Equality, comparisons, and order

Start by distinguishing the named equivalents of C's operators from the
interfaces used to order values in Ash. The following signatures are
candidates:

| Interface | Methods | Result contract |
| --- | --- | --- |
| `CEqual<A>` | `eq`, `ne` | C `int` zero or one |
| `CRelational<A>` | `lt`, `le`, `gt`, `ge` | C `int` zero or one |
| `NumericCompare<A>` | `compare` | Less, equal, greater, or unordered |
| `PartialOrder<A>` | `partial_compare` | Ordering or incomparable |
| `TotalOrder<A>` | `total_compare` | Less, equal, or greater |

The C operator methods take `(A, A)` and use `C.SignedInt` for the scalar
result. For example, a C relational operator can return zero for a NaN
operand and raise invalid. Its contract needs to account for both. Equality
predicates for ordinary Ash use can have their own `Bool` result. The
comparison and order methods take `(A, A)` and need an explicit account of
which notion of equality applies. Floating-point numeric comparison treats
signed zeros as equal and can yield unordered for NaN, including against
itself. A partial order requires reflexivity on its chosen domain. IEEE 754
`totalOrder` offers a separate order for sorting floating-point values. A
least element belongs to the chosen order if it has one.
[WG14 N3220, §6.5.9–10, §7.12.17, and Annex F](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf),
[IEEE 754-2019 revision notes, §5.10](https://grouper.ieee.org/groups/msc/ANSI_IEEE-Std-754-2019/background/).

### Operator notation and precedence

After the named API, design how a notation declaration refers to a method and how
imports bring the notation and implementation evidence into scope. The forms
to consider include infix (`a + b`), prefix (`-x`), postfix (`x!`), and
mixfix (`x between lo and hi`). These examples illustrate placement.

Precedence determines which operands a notation takes when forms are
combined. The design needs rules for precedence relative to function
application and other operators, and for how declarations from multiple
modules interact. Associativity, distributivity, and other laws belong in
separate design notes.

The [checked notation example](#checked-notation-for-raw-i32-operands) uses
left grouping for addition and gives division tighter precedence. It is a
scoped expansion to the library continuation methods.

## Calling the system math library

The GNU/Linux binding module is
[libm.ash](../../libraries/cabi/linux-x64/libm.ash). The native fixture
exercises it from restored Core and compares observed bit patterns with C.

Bind `sinf` as `C.Float -> C.Float`, `sin` as `C.Double -> C.Double`, and
`atan2` as `(C.Double, C.Double) -> C.Double`. These are signature sketches.
Each symbol uses the existing foreign-call mechanism and its own effect
requirement. The `atan2` tuple supplies two scalar arguments in source order.
The generated host links the platform's math library. The binding author
asserts the prototypes, as with other foreign declarations. The linked
library supplies the results and its C math error behaviour. If a binding
needs `errno` or floating-point exception flags, a C adapter can capture
them before returning to Ash.
[GNU C Library, trigonometric functions](https://ftp.gnu.org/old-gnu/Manuals/glibc-2.2.3/html_node/libc_379.html),
[WG14 N3220, §7.12](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf).

The Linux x86-64 [status adapter](../../libraries/cabi/linux-x64/float_status.ash)
returns a scalar and the five status flags for each supported operation.
It covers both widths for the four basic operations, sine, and arctangent.
The [C adapter](../../libraries/cabi/linux-x64/float_status.c) captures
the flags with traps masked and restores the previous environment and
`errno`. The linked test exercises exceptional values, signed zero, a
nondefault rounding mode, and preservation of pre-existing flags.
A scoped interface for reading and clearing sticky flags across several
calls remains open.

The first slice needs fixed-prototype calls with scalar arguments and one
scalar result. Header macros, variadic argument promotions, structs by value,
numeric arrays, and portable serialisation can be studied with their own
consumers.

## Evidence for a broader proposal

- Run `sinf`, `sin`, and `atan2` through the normal Ash compile and linked-host
  path. Compare results with a C caller using the same library and floating-
  point environment. Include signed zero and a case that distinguishes the
  precisions. Use a C fixture with mixed integer and floating-point arguments
  and an integer return to exercise both ABI argument classes in one call.
- Check the exact-width typedef mappings and verify that `long` and
  `long long` remain distinct even on the profile where their widths match.
- Compile a C fixture with the target headers that takes and returns `long`
  and `int64_t` in separate functions. Pass matching values through the
  mapped Ash declarations on each supported profile. Check rejection of a
  mapping from the wrong profile and of an unsupported C type.
- Check identity round trips using integer boundary values and supported
  floating-point representations, including signed zero. Check the named
  methods against C fixtures on defined inputs. Include result types,
  comparison flags, and observed floating-point status. Exercise Ash's
  error outcomes separately for inputs outside C's defined domain.
- Check that a mixed pair fails operation selection and that callers can
  pass a same-type pair after explicit conversion.
- Check the value type and effect row of nested same-type calls. Exercise
  the runtime encoding in a separate test. An inner failure must reach the
  chosen handler, and an aborting handler must skip the dependent calls.
- Compare the direct boundary's elaboration with the worked continuation
  code. Check a successful sum and division, failure at either operation,
  and selection of the correct method when another function is named `add`.
- Check the scoped arithmetic notation against its explicit expansion.
  Include division by zero and overflow at an inner or final addition.
- Compare checked operation chains against equivalent C on defined inputs.
  Exercise boundary values, zero divisors, the minimum signed integer
  divided by `-1`, and intermediate overflow. Measure successful and
  failing chains separately, including evaluator dispatch, allocations,
  and any floating-point environment overhead.
- Check that exact scalar types survive module imports, elaboration,
  independent Core validation, marshalling, and result observation. Exercise
  rejection of unsupported profiles, invalid scalar slots, and mismatched
  argument types, including `C.LongLong` at a `C.Long` slot. Re-run existing
  `Int` programs as a regression check.

## Experimental findings

The numerics prototype exercised signed `I32` addition and division
through the existing evaluator and a linked C fixture on GNU/Linux x86-64.
The operand-first source form used the separate macro prototype described
in [DN-0067](DN-0067-operand-first-expression-macros.md).

### One checked boundary

```ash
let result : Result<I32, EvaluationError> =
    a + b + (c + d) / e !!! on_error
```

The checked transformer reads the parser's grouping and emits the same
continuation calls as `add (add a b) (div (add c d) e)`. The named
macro, operand-first call form, and operator form produced identical
results and types for six symbolic inputs. Successful steps pass an
`I32` to the next continuation. The boundary constructs `Ok(value)`
on completion and `Err(on_error(problem))` on the first failure.

### Fixed-width values across the C ABI

The experiment progressed from C values behind addresses to a by-value
ABI with an `Int` wrapper, then to an opaque `I32` type with inline
`i32` evaluator payloads. The final bridge passes the payload directly
as C `int32_t`. The checked C functions return status and value in a
two-field struct of `int32_t` values. Scalar echo calls exercised one
`int32_t` argument and return.

The final prototype checks the range at explicit construction.
`i32_from_int 2147483648` returned `I32OutOfRange`. The conversion
probe recorded just the C echo for the in-range input, `2147483647`.
An evaluator test also verified that successful construction produces
an inline `I32` value.

The by-value and address-backed fixtures agreed on all seven cases.
In the table, `a` is an add call and `d` is a divide call. The trace
counts a call that reports an arithmetic error.

| Inputs `(a, b, c, d, e)` | Observed result | Trace |
| --- | --- | --- |
| `(8, 7, 8, 7, 3)` | `20` | `aada` |
| `(MAX, 1, -1, 0, 1)` | Intermediate overflow, final result fits | `a` |
| `(MAX, 1, 0, 0, 0)` | Intermediate overflow before the zero divisor | `a` |
| `(0, 0, MIN, 0, -1)` | Division overflow | `aad` |
| `(0, 0, 1, 0, 0)` | Division by zero | `aad` |
| `(MAX, 0, 1, 0, 1)` | Overflow in the final addition | `aada` |
| `(0, 0, -7, 0, 3)` | `-2`, with division rounding toward zero | `aada` |

The trace of one add in the two intermediate overflow cases shows that
the right operand was skipped. The `MIN / -1` case reached division
and skipped the final add. The detailed fixture and reproduction steps
are retained in the `codex/checked-suffix-prototype` worktree.

### Library operators and evaluator storage

The `codex/int-notation-prototype` experiment used explicit imports and
same-type operands. It tested which parts of numeric operations can
move into an ordinary Ash module and measured the cost of that split.

#### What the library can own

The library defines the `Add`, `Mul`, and `Equal` interfaces, the
notation for `+`, `*`, and `==`, and the implementations for `Int`.
For `Int`, arithmetic returns `Int` and equality returns `Bool`.
Generic calls and a caller-owned type with its own implementations
both exercised the same notation. The `Int` methods forward to named
functions in `@builtin.integer`.

#### What the compiler and evaluator own

The compiler still owns the primitive `Int` type and literals. It
resolves interface evidence and validates Core. The evaluator owns
value representation, storage, and the primitive arithmetic kernels.

For a statically resolved method that simply forwards to an integer
primitive, the prototype's execution plan uses the existing primitive
transition with left-to-right operand evaluation. This removes the
operator call and its operand tuple. Custom method bodies, calls
through unknown function values, and restored executable images
continue to use ordinary calls.

#### What the measurements showed

- Ordinary library calls made map/fold about 34% slower and roughly
  doubled the time for `400!`. After call lowering, trimming unused
  operator captures removed over 99% of the remaining extra evaluator
  work on both workloads. Skipping the two unused binding groups
  removed the last 53 extra work units in each case.
- The checked 32-bit kernel gave modest gains on map/fold and `12!`.
  Changing only the payload width gave overlapping timing ranges.
  Packing the actual tuple fields reduced map/fold's out-of-line tuple
  backing by 54%. The benchmark used an evaluator mode over checked
  `Int` Core.
- Packing scalar bindings and pending left operands reduced storage in
  those paths. Restoring 96-byte generic slots with both forms of
  packing active saved 89,744 live heap and tuple backing bytes on
  map/fold compared with the 112-byte build. Compact binding records
  grew from 40 to 48 bytes to carry the binding count. Map/fold medians
  were slightly lower, with overlapping sample ranges. Both builds
  measured 55 µs for `12!`.

#### Open library and evaluator questions

- How should the standard library make the notation and implementations
  available while preserving the behaviour and diagnostics of existing
  `Int` programs?
- Which ordering and checked-failure contracts should complement the
  fixed scalar API? The effect-row design for checked operations remains
  open.
- Which parts of the execution plan should carry over to restored
  executable images, and how do the costs change on broader workloads?

The general macro design, C ABI experiment, and future LLVM sketch
address separate questions.
[DN-0067](DN-0067-operand-first-expression-macros.md),
[C ABI experiment](#fixed-width-values-across-the-c-abi),
[future LLVM sketch](#future-llvm-lowering-example).

## Open questions

- Which traits should expose floating-point arithmetic, numeric equality,
  and total or partial comparison? The shipped integer slice provides
  named C comparisons and checked continuation methods.

- How should a build associate the mapping root with its target, and what
  syntax should a binding use for a target-derived profile?
- Should `cabi` libraries expose explicit casts, and how should those casts
  report range or precision loss?
- How should ordinary calls and arithmetic account for changes to the C
  floating-point environment? A binding that changes rounding can test the
  proposed rule at the return boundary.
- What does the successful path cost in the evaluator, including
  continuation dispatch, checks, and allocation? The call traces establish
  operation order and early exit. Ash's LLVM lowering and its performance
  need separate evidence.

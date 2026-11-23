# DN-0068: Standard library prelude

- ID: `DN-0068`
- Status: accepted
- Related: [DN-0062](DN-0062-hygienic-surface-macros.md),
  [AD-0005](../decisions/AD-0005-parser-architecture.md)

The accepted scope covers the three standard infix operators, their `Int`
implementations, canonical loading, module-local opt-out, and binding hygiene.
The [specification](../../spec/name-resolution.md#standard-library-prelude)
defines the language rules. The accepted CP-0035 transition is preserved in Git.

## Question

Can a small standard-library module supply the default syntax and
implementations for `+`, `*`, and `==`, while each module can see where those
defaults came from and choose its own imports?

## Context before the change

Ash loaded the dependencies named by each module's imports. A
targeted import selects ordinary names, implementation evidence, or syntax
through separate selectors. The compiler checks syntax dependencies before
parsing the importing module's body. `+`, `*`, and `==` were built-in expression
forms over `Int`, with `==` returning `Bool`.
[Module paths](../../spec/name-resolution.md#module-paths-and-identity),
[imports](../../spec/name-resolution.md#imports-and-namespaces),
[syntax imports](../../spec/syntax-expansion.md#definitions-and-imports),
[primitive operations](../../spec/static-semantics.md#primitive-operations).

The experiment in [DN-0066](DN-0066-c-machine-numerics.md#library-operators-and-evaluator-storage)
used explicitly selected infix macros to expand to ordinary `Add`, `Mul`, and
`Equal` method calls. Generic and caller-defined implementations worked in
the tested cases. The `Int` implementations used compiler-owned callables over
the existing mathematical integer operations. The prototype in
[DN-0067](DN-0067-operand-first-expression-macros.md#selection-and-grouping)
exercised source-written grouping and import selection.
The product implementation exercises infix binding in templates, quotations,
and declaration output.

## Constraints

- Preserve the meaning of `Int` literals, mathematical integer results,
  left-to-right operand evaluation, and the current grouping of all three
  operators in programs using the standard selections.
- Use canonical dependency and declaration identities. The dependency graph
  must stay acyclic, and macro expansion must respect the chosen syntax
  environment and ordinary evidence selection.
- Keep the prelude passive. Its selections make code and evidence available
  during compilation. They grant no effects or runtime service authority.
- Limit the first slice to the three operators and their standard `Int`
  implementations. General operator declaration policy belongs in DN-0067.

## Accepted design

### Private selections at header discovery

The toolchain ships `@ash.prelude` at the reserved `ash` root. Configurable
roots such as `std` remain available. Header discovery adds a private direct
import unless the module starts with `no prelude`. Implicit and explicit
selectors reach the same source and defining identities. The edge participates
in graph checking and provenance. Each module reads its own header.

The prelude source defines syntax, the numeric interfaces and their three
`Int` implementations in one module. Explicit selectors expose the interface
and method names. The implicit selectors admit only the syntax and the three
implementations.

| Syntax | Method shape | Standard grouping |
| --- | --- | --- |
| `a + b` | `Add<A>` with `(A, A) -> A` | Below `*`, left-associative |
| `a * b` | `Mul<A>` with `(A, A) -> A` | Below application, left-associative |
| `a == b` | `Equal<A>` with `(A, A) -> Bool` | Below `+`, non-associative |

Each standard syntax declaration expands to a call to its defining method
with one occurrence of each operand in source order. Type checking uses
the ordinary implementation environment. A constrained generic function or a
module with a coherent implementation for its own type could use the same
notation. The standard `Int` implementations forward to authenticated
integer callables. The compiler owns the `Int` type, literals,
and arithmetic kernels.

### Interaction with explicit imports

Merge the prelude selections with explicit selectors before body parsing.
Explicit imports of unrelated syntax, names, and implementations compose
through their ordinary channels. A qualified import still supplies qualified
names alone. The implicit selections stay private to their module. An explicit
public re-export must satisfy the existing rules for the selected category.

An explicit selector that repeats an implicit syntax selection of the same
identity and spelling would activate it once, retaining the explicit location
for diagnostics. Implementation routes to the same `ImplId` would deduplicate
under the current coherence rules. Existing rules would still govern duplicate
written imports. Distinct syntax identities claiming the same symbol would
fail at header checking, even when the symbol is unused. The diagnostic would
identify the explicit import and the prelude selection and point to the module
opt-out. Distinct overlapping implementations would go through the ordinary
coherence check. The prelude would add no priority to evidence selection.
[Implementation coherence](../../spec/static-semantics.md#implementations).

### Opting out

A module can opt out using `no prelude` on a logical line before imports and
select individual defaults.

```ash
no prelude
import @ash.prelude (syntax addition, impl Add)

main : Unit -> Int
main () = 2 + 3
```

This module explicitly enables `+` and selects `Add<Int>`. Its own source has
no bindings for `*` or `==` unless it selects them too. An unselected operator in expression position reports missing syntax.
The corresponding named operations remain usable through explicit imports.
A module that wants a different `+` can select that syntax and explicitly add
any other standard operators it wants. The opt-out applies to this module's
implicit selections only. An imported module keeps the choices made in its own
header, and an importing module makes its own choice in turn.

The prelude opts out in its own header and calls `@builtin.integer` by name.
Compiler-owned intrinsic modules keep their existing loading boundary.

### Macro hygiene

Carry a checked syntax binding and parsed grouping for each selected infix
invocation, using the same context rules Ash already applies to named syntax.

- An operator written in an ordinary source expression uses the source
  module's effective syntax imports, including its prelude selections.
- An operator inside a spliced caller expression keeps its binding and grouping.
- A literal operator in a template or quotation uses that template or quote's
  definition context, including its prelude choice and explicit imports.

A caller-written quotation keeps its caller context. An operator occurrence
introduced by a macro needs compiler-issued context or a retained checked
binding. A protected expression fragment preserves a caller's existing invocation. The
existing `make_token` operation issues infix punctuation in the transformer's
definition context. Spelling and diagnostic origin carry no binding authority.
[Names and hygiene](../../spec/syntax-expansion.md#names-and-hygiene),
[quotation](../../spec/syntax-expansion.md#quotation-and-template-escapes).

The operator's binding selects a syntax declaration. The generated method
reference retains the numeric interface's method identity. Implementation
evidence still comes from the caller's ordinary module and lexical scopes.
For example, a macro defined with the prelude can emit a literal `+` into a
caller that opted out. The `+` still expands with the definition's binding.
For two `Int` operands the caller needs suitable `Add<Int>` evidence, which it
can import explicitly. A different caller binding for `+` cannot redirect the
literal occurrence. A spliced caller expression using that different binding
keeps it.

## Alternatives considered

- **Explicit imports only.** Ship a standard module that callers select with
  existing import channels once infix syntax is supported. This is useful for
  migration and experimentation. It leaves default operator syntax in the
  compiler or requires each source module to select it explicitly.
- **Compiler-owned default operators.** Keep primitive syntax and make the
  named interface API available through ordinary imports or a prelude. This
  preserves the existing primitive path. The default spellings and library
  operator declarations would then have separate typing and expansion rules.

## Evidence and experiments

The `Int` experiment supports the library split under explicit selection. It
reports a different diagnostic for `true + 1` and interpreter performance
close to the primitive path only after lowering forwarding calls and trimming
their captures. Restored images use the ordinary call path. Before switching
the default, compare the following against the primitive path.

- Run the same `Int` programs with implicit selections and with equivalent
  explicit selections. Compare grouping, values, result types, wide arithmetic,
  equality-chain rejection, operand order with observable effects, and
  diagnostics for invalid operands. Include constrained generic and
  caller-defined implementations.
- Check a graph with a prelude-enabled entry, an opted-out dependency, and a
  dependency using the defaults. Check all-explicit restoration, partial
  restoration, a missing operator, repeating the same selection, and a conflict
  between different bindings in either import order. Confirm that bootstrap
  loads and checks the prelude once without a dependency cycle.
- Use a macro definition and caller that bind the same symbol differently.
  Compare a literal template occurrence with a spliced caller occurrence in
  the same expansion. Repeat through the supported quotation path. Check that
  an opted-out caller can use an emitted standard operation with explicit
  evidence and receives an evidence error without it. Check that a local term
  named `add` cannot capture the generated method reference.
- Compare source execution and restored executables on the same workloads.
  Include evaluator work, allocation, and compiler work to derive any execution
  metadata. A value round trip establishes image correctness for the test case.
  Performance requires its own comparison on the restored path.

### Implementation measurements

Compared release builds of the primitive baseline at `931aaebd`, the prelude
with ordinary calls, and the prelude with checked integer call lowering. Each
variant used the same inputs under `benchmarks/pure/` in source execution and
in a native executable built by its matching compiler. All results matched.
Evaluator work and retained heap counts matched between the two execution
routes for each variant.

| Workload | Primitive work / heap cells | Ordinary call work / heap cells | Lowered call work / heap cells |
| --- | ---: | ---: | ---: |
| Factorial 400 | 261,264 / 787 | 291,882 / 1,988 | 271,466 / 787 |
| Map and fold | 54,725 / 3,205 | 97,051 / 6,006 | 60,235 / 3,205 |
| Fibonacci 22 | 1,821,573 / 57,313 | 6,761,927 / 293,328 | 2,853,352 / 57,313 |

The Fibonacci result warranted a fast path for proven integer forwarding
calls. Lowering restored the primitive baseline's heap and tuple counts on all
three workloads. It still increased evaluator work over the baseline. It added
118, 268, and 156 units of independent Core work respectively over ordinary
calls. The source checking and final elaboration costs were identical between
the prelude variants. The measurements count evaluator work and retained cells.
A native fixture with operand markers confirmed that the lowered addition
evaluates each operand once, left to right.

## Compatibility and remaining scope

The standard selections preserve grouping, left-to-right evaluation, and
mathematical `Int` results. Repeated equality retains `parse.repeated-equality`.
Invalid operands use the ordinary argument and implementation diagnostics.
The source migration retires compiler-owned default operator syntax. An
opted-out module needs explicit syntax for any operator it uses.

[DN-0067](DN-0067-operand-first-expression-macros.md#open-questions) records
open questions about punctuation and precedence declarations.
[DN-0066](DN-0066-c-machine-numerics.md#open-questions) records open questions
about machine arithmetic and interoperability.

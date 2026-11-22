# CP-0035: Standard library prelude

- ID: `CP-0035`
- Status: accepted
- Related: [DN-0068](../design/DN-0068-standard-library-prelude.md),
  [TASK-0070](../tasks/TASK-0070-standard-library-prelude.md)

## Current behavior

Every source module uses built-in `Int` syntax for `+`, `*`, and `==`.
Written syntax imports currently supply named expression syntax.

## Proposed behavior

Ship `@ash.prelude` as a passive, canonical Ash source module. Reserve `ash`
for toolchain modules. Discover a private direct dependency and implicitly
select `syntax addition`, `syntax multiplication`, `syntax equality`,
`impl Add`, `impl Mul`, and `impl Equal` in every source module with defaults
enabled. Explicit selectors use the same defining identities. The implicit
selection admits the three standard `Int` implementations without bringing
interface or method names into the ordinary source namespace.

A `no prelude` directive before all imports disables the implicit selection for
the containing module. The shipped source uses that directive. Compiler-owned
intrinsic modules retain their existing loading boundary.

Add `pub syntax infix (name) $left:expr symbol $right:expr => { ... }` for
`+`, `*`, and `==`. Each spelling has its current precedence and associativity.
A syntax selector activates the defining spelling. The parser retains two
protected expression captures. Literal template and quotation operators use
their issuing context. Captured expressions retain their grouping and bindings.
The standard templates reference the canonical methods. Evidence selection uses
the ordinary caller scope. Canonical integer functions reuse the existing
mathematical integer kernels.

## Semantic delta

The three operators resolve through selected syntax and ordinary interface
constraints. Programs can use the standard syntax at constrained generic or
caller-defined types. An unselected operator receives a syntax error. An invalid
operand receives an ordinary method or evidence diagnostic. Equality chains
retain `parse.repeated-equality`.

## Affected specification areas

- [Syntax](../../spec/syntax.md), including header and infix grammar.
- [Syntax expansion](../../spec/syntax-expansion.md), including selection and hygiene.
- [Name resolution](../../spec/name-resolution.md), including the canonical root and private selections.
- [Static semantics](../../spec/static-semantics.md), including operator evidence.
- [Elaboration](../../spec/elaboration.md) and [dynamic semantics](../../spec/dynamic-semantics.md),
  including the authenticated integer callables.

## Resulting specification truth

Each module chooses its own effective syntax and evidence. Standard selections
preserve the grouping, operand order, result types, and mathematical results of
the three operations on `Int`. The defining module owns syntax and methods.
Ordinary module and lexical rules select implementation evidence.

## Interactions

An explicit selector repeating an implicit syntax identity activates it once
with the written location. Duplicate written syntax imports still fail. Distinct
bindings for one symbol conflict during header checking. Ordinary coherence
deduplicates identical implementations and rejects overlaps. Qualified imports
supply qualified names. Public implementation re-exports require written
selectors. Syntax re-exports follow existing defining-module rules.

## Non-goals

General punctuation, configurable fixity, a procedural API for binding new
operator tokens, and additional numeric operations remain future designs.

## Required evidence

Check implicit, explicit, partial, missing, duplicate, and conflicting selections,
module-local opt-out, canonical graph identity, ordinary evidence, and hygienic
expansion through templates and quotations. Compare source and restored
execution against the primitive baseline for evaluator work, allocation, and
compiler work. Add an execution fast path only when the comparison warrants it.

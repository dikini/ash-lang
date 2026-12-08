# DN-0085: Standard library abstractions

- ID: `DN-0085`
- Status: exploring
- Related: [DN-0025](DN-0025-library-and-package-milestones.md),
  [DN-0068](DN-0068-standard-library-prelude.md),
  [DN-0069](DN-0069-interface-level-prerequisites.md),
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [DN-0081](DN-0081-stage-0-laws-and-contracts.md),
  [DN-0084](DN-0084-stage-0-bootstrap-qualification.md)

> This design note is informative. The specification defines current Ash.

## Question

Which algebraic and functional abstractions can the standard library supply
in current Ash, and which limitations matter when Stage-1 uses them?

## Context

Stage-1, the compiler written in Ash, is the first substantial client. Its
front end gives the library concrete uses for combining diagnostics,
sequencing dependent checks, combining independent validation results, and
traversing declarations in source order. The Stage-1 design owns the exact
compiler workload and bootstrap comparison.
[DN-0084](DN-0084-stage-0-bootstrap-qualification.md#evidence-and-experiments)

Haskell's standard libraries provide the model for relating `Semigroup` and
`Monoid`, and for relating `Functor`, `Applicative`, `Alternative`, `Monad`,
and traversal. OCaml's focused modules and Rust's concrete collection APIs
provide a reason to keep useful operations findable on `List`, `Option`, and
`Result` even when those operations also have an interface. Mathlib gives a
reference for distinguishing groups, abelian groups, semirings, and rings.
[Haskell core classes](https://downloads.haskell.org/~ghc/9.6.4/docs/libraries/base-4.18.2.0/GHC-Base.html) ·
[Haskell traversal](https://downloads.haskell.org/ghc/9.14.0.20250819/docs/libraries/base-4.22.0.0-2d1d/Data-Traversable.html) ·
[OCaml standard library](https://ocaml.org/manual/5.4/stdlib.html) ·
[Rust standard library](https://doc.rust-lang.org/stable/std/index.html) ·
[Mathlib groups](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Defs.html) ·
[Mathlib rings](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Defs.html)

## Constraints

- Build the first slice from ordinary source modules, functions, types, and
  interfaces. Keep implicit scope and distribution independent. Today
  `@ash.prelude` supplies the default selectors and `no prelude` lets a
  module choose explicit imports. A configurable default remains a companion
  design question. The first library slice can use named roots and explicit
  imports. [Module paths and prelude](../../spec/name-resolution.md#module-paths-and-identity)
- Preserve exact interface and implementation identities. A qualified import
  binds names, and an `impl` item selects evidence. Either the defining module
  or a deliberate facade can expose the relevant evidence.
  [Imports and namespaces](../../spec/name-resolution.md#imports-and-namespaces)
- State the laws and observations for each operation. Documented laws and
  executable law cases are library evidence. The first-order law work in
  DN-0081 is a separate language design, and the specified `Trace` and
  `Dimension` conversions establish equality of indices.
  [DN-0081](DN-0081-stage-0-laws-and-contracts.md#logic-and-total-operations) ·
  [Algebraic indices](../../spec/static-semantics.md#algebraic-indices)

## Candidate directions

### First interfaces and modules

Family names describe the documentation hierarchy. For example, `Data.List`
could be imported as `import @std.data.list as List`. They can use one source
distribution initially. The compiler-facing modules remain candidates for the
official `Compiler` family and can use the general library through those same
imports.

| Family | First slice | Follow-on |
| --- | --- | --- |
| `Algebra` | `Semigroup` supplies `combine`. `Monoid` adds `identity` and implies `Semigroup`. | `Group` adds `inverse`. Commutative variants strengthen the laws of the same operations. A unital `Semiring` has an additive commutative monoid and a multiplicative monoid, with distributivity and absorbing zero. A `Ring` also has additive inverses. |
| `Control` | `Functor` supplies `map`. `Applicative` adds `pure` and `lift2`. `Monad` adds `bind` and `Alternative` adds `empty` and `choose`. Both imply `Applicative`, which implies `Functor`. | Add parser-specific choice and error-accumulating validation when the front end exercises their policies. Keep direct Ash effect operations and their rows visible at the call sites that use them. |
| `Data` | Give `Option`, `List`, and fail-fast `Result` concrete operations. Use `Foldable` for `fold_right` and an ordinary constrained function for `fold_map`. | Start traversal with functions such as `List.traverse`. A generic `Traversable` interface remains a design question. |

Use ordinary constrained functions for derived operations. Keep instances
with their interface or outer nominal type owner, as the orphan rule requires.
When one representation has multiple useful structures, give them distinct
nominal wrappers or pass the operations explicitly. For example, sum and
product are different monoids over mathematical integers. For a semiring
using the standard arithmetic methods, explore implying the existing `Add`
and `Mul` interfaces. It can supply `zero` and `one` while reusing the existing
operations. [Implementations](../../spec/static-semantics.md#implementations) ·
[Prelude identities](../../spec/name-resolution.md#standard-library-prelude)

### What current Ash can express

This excerpt uses an existing implication to obtain the operation that pairs
with inversion. A concrete `Group` caller also needs visible `Monoid` and
`Semigroup` evidence.

```ash
pub interface Semigroup<A> {
    combine : (A, A) -> A
}

pub interface Monoid<A> implies Semigroup<A> {
    identity : Unit -> A
}

pub interface Group<A> implies Monoid<A> {
    inverse : A -> A
}

pub cancel<A> : A -> A where Group<A>
cancel value = combine((value, inverse(value)))
```

Higher-kinded interface parameters and method-local polymorphism let callers
instantiate `map` at different argument and result types. Ash applies nominal
type constructors from left to right. An error-first `Result<E, A>` can
therefore support `Functor<Result<E>>`, which fixes the error type and maps
over the success type. Compare that parameter order with the existing
`Exception.Outcome<T, E>` before settling a public `Result` API.
[Kinds and schemes](../../spec/static-semantics.md#kinds-monotypes-and-schemes) ·
[Polymorphic method evidence](../../spec/README.md#polymorphic-method-evidence) ·
[Existing Outcome](../../libraries/std/effects/exception.ash)

An ordinary global can choose the applicative independently at each traversal.
With the proposed `Applicative` methods and the list constructors `Nil` and
`Cons` in scope, this function uses the selected applicative to rebuild the
list.

```ash
pub traverse_list<F : Type -> Type, A, B> : (A -> F<B>, List<A>) -> F<List<B>> where Applicative<F>
traverse_list (visit, Nil) = pure(Nil)
traverse_list (visit, Cons(head, tail)) = lift2((Cons, visit(head), traverse_list((visit, tail))))
```

### Grammar limits

| Boundary | Consequence for the library |
| --- | --- |
| Interface bodies require at least one method signature. Implementations supply every declared method. The interface grammar has no method body or default. | Keep combinators such as `fold_map` as ordinary functions. The grammar rejects an empty `AbelianGroup` interface. Start with group operations and explicit law cases for commutativity. |
| A method can bind local type parameters, and a global signature can add a `where` clause. A method signature has no `where` clause of its own. | A `Traversable<T>` method cannot introduce an applicative `F` and require `Applicative<F>` there. A global `List.traverse` can express the same requirement. An interface parameter shared by the whole interface would change the abstraction being offered. |
| `implies` names interface applications in the interface parameter scope. | It can express `Monad<F> implies Applicative<F>`. It cannot state an equation such as associativity or introduce a method-local premise. |

[Interface and function grammar](../../spec/syntax.md#grammar) ·
[Interface checking](../../spec/static-semantics.md#interfaces-and-constrained-schemes)

### Semantic limits

- **Evidence is selected in scope.** An implication makes its weaker
  constraint part of the checked requirement. The importer can select the
  weaker implementation from its owner or from a facade that re-exports it.
  Selecting only `impl Group` does not automatically select `impl Monoid`
  and `impl Semigroup`. All-variable implementation keys and overlapping
  implementations are rejected. A non-ground prerequisite of a generic
  implementation must decrease under the specified key rule.
  [Imports](../../spec/name-resolution.md#imports-and-namespaces) ·
  [Implementations](../../spec/static-semantics.md#implementations)
- **Method evidence supplies callable operations.** It does not prove that
  `combine` is associative, that two selected interfaces agree on an
  operation, or that a `Monad` instance agrees with its `Applicative` instance.
  Test those properties on concrete carriers. Applying them to a compiler
  rewrite requires a separate account of the operation identities and the
  observations the rewrite preserves. [Interface checking](../../spec/static-semantics.md#interfaces-and-constrained-schemes) ·
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md#laws-and-observations)
- **Evaluation order and effects are observable.** The initial interfaces can
  use callbacks with empty effect rows. Any effectful variants need explicit
  row contracts and an evaluation order. A value-level `choose` receives
  evaluated arguments. A parser can instead compose parser functions and
  invoke the right branch according to its backtracking policy. This is a
  separate operation from the existing continuation-based `Choice` effect.
  [Evaluation order](../../spec/dynamic-semantics.md#tuples-constructors-and-matches) ·
  [Effect rows](../../spec/static-semantics.md#computation-types-and-effect-rows) ·
  [Choice and search](../../libraries/README.md#standard-continuation-libraries)

## Evidence and experiments

Disposable source modules ran against a clean build of `main` at
`2b6a97dc`. The Ash examples establish expressibility at that revision.

| Probe | Observed result |
| --- | --- |
| Integer semiring operations reused prelude `Add` and `Mul`. A parity group used its implied monoid and semigroup. | The arithmetic example returned `42`. Cancelling a parity value with its inverse returned even parity. |
| `Functor`, `Applicative`, `Alternative`, and `Monad` used `Option` instances. A separate functor instance used `Result<E>`. | Choice and bind produced `Some(42)` or `None`. Mapping over a successful result produced `Ok(42)`. |
| A global list traversal used `where Applicative<F>`. A separate `fold_map` used abstract `Foldable` and `Monoid` evidence. | Traversing two present values returned the original list shape inside `Some`. Folding parity marks returned odd parity. |
| An empty law-only interface, a default method body, and a method-local `where` clause. | All three failed with `parse.expected-form`. |
| Omitted implied evidence, an all-variable implementation key, and overlapping heads. | Rejected with `constraint.unsatisfied`, `impl.variable-head`, and `impl.overlap`, respectively. |
| A deliberately non-associative `Semigroup` over three constructors. | Both parenthesizations ran and returned different values, `Z` and `Y`. The implementation was admitted. |

For the in-memory Stage-1 front end, exercise monoidal diagnostics and
`Option` and `Result` operations on accepted and rejected source. During
module checking, compare fail-fast sequencing with accumulation of independent
errors. Retain the operation order and error order in the cases. For groups
and semirings, use representative finite carriers and test identity, inverse,
commutativity, distributivity, and absorption where applicable. These cases
can guide API choices before the project commits to how laws will be published.

## Open questions

- Which carriers need canonical instances, and where does Stage-1 need a
  second lawful interpretation of the same representation?
- Which traversal clients need to abstract over the traversed type as well as
  the applicative type?
- How should the build select the default prelude for each source group and
  record its selected names, syntax, and evidence?

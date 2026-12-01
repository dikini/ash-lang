# DN-0069: Interface-level prerequisites

- ID: `DN-0069`
- Status: accepted
- Related: [DN-0023](DN-0023-interfaces-and-implementations.md),
  [relational interface evidence](lib-ash/relational-interfaces-evidence.md),
  [CP-0041 (history)](https://github.com/dikini/ash-lang/blob/8760aa25d000a6b234b71e3aed865e5cde128cab/docs/proposals/CP-0041-interface-level-prerequisites.md)

The accepted design covers ordinary interface prerequisites, coherent
evidence, and rejection of implication cycles. [The merge at `8760aa25`](https://github.com/dikini/ash-lang/commit/8760aa25d000a6b234b71e3aed865e5cde128cab)
implemented this scope on `main` and retained the exact tree of candidate
`638113ef`. The [grammar](../../spec/syntax.md#grammar),
[static rules](../../spec/static-semantics.md#interfaces-and-constrained-schemes),
and [evidence lowering](../../spec/elaboration.md#interface-evidence-lowering)
define current Ash. The [TASK-0076 record](../tasks/README.md#retained-delivery-evidence)
links the delivery checks. The scope is ordinary interface constraints.

## Question

Can an interface declare that its implementation also supplies evidence for
one or more other interfaces? For example, can evidence for `Measure<A>`
imply `Size<A>` so a generic caller can use `size`?

## Context

An implementation can declare its own prerequisites in a `where` clause.
A generic function can list every interface it uses in its signature.
An interface declaration can instead use `where K -> V` to say that the
interface selection key `K` determines the remaining parameter `V`.
See [interfaces and constrained schemes](../../spec/static-semantics.md#interfaces-and-constrained-schemes)
and [implementations](../../spec/static-semantics.md#implementations).

## Constraints

Allow several implications alongside the existing single determination
edge. Each implication requires evidence for a different interface and uses
the declaring interface's parameters. The first slice covers only ordinary
interface constraints.

## Accepted design

Add an optional `implies` clause containing a comma-separated list of
complete applications of other interfaces. For example:

```ash
interface Size<A> {
    size : A -> Int
}

interface Label<A> {
    label : A -> String
}

interface Measure<A> implies Size<A>, Label<A> {
    measure : A -> Int
}

size_from_measure : A -> Int where Measure<A>
size_from_measure value = size value
```

For `Measure<A>`, both `Size<A>` and `Label<A>` must be satisfiable.
The generic function receives `Size<A>` evidence through its
`Measure<A>` requirement. An implementation can still use its own `where`
clause for prerequisites specific to that implementation.

The two clauses can appear together:

```ash
interface MeasureBy<K, V> where K -> V implies Size<V>, Label<K> {
    measure_by : (K, V) -> Int
}
```

The determination edge continues to select `V` from `K`. Once the complete
`MeasureBy<K, V>` application is known, the implications require `Size<V>`
and `Label<K>`. Each implied application follows the usual arity and kind
checks.

## Checking and evidence

Direct and implied requirements form a product of constraints. The product
must be jointly satisfiable under the premises in scope. A generic
declaration can use abstract evidence from its `where` clause, and
concrete use must supply the required evidence. A complete application
has one coherent witness in each evidence scope. Direct requirements and
implication paths that reach the same complete application share that
witness. Reject a product whose paths supply conflicting witnesses for
the same application. Retain the current checks for duplicate written
constraints and incompatible determinations.

Ordinary implementation visibility applies to every concrete
requirement. A private implementation can satisfy a prerequisite inside
its module. A caller requiring that application must have a visible
implementation or an abstract premise of its own.

When checking an implementation or scoped evidence declaration,
substitute its head arguments into each implied application. Establish
the applications using ordinary selection from the premises and
implementations in scope before admitting the declaration.

Generic declarations receive the implied methods through
[ordinary method evidence](../../spec/elaboration.md#interface-evidence-lowering).
Import and name visibility govern which interfaces and methods they can
name.

## Cycle rule

Reject cycles in the graph of declared implications by resolved
interface identity. For example, `A<T>` implying `B<Box<T>>` and `B<T>`
implying `A<T>` form a cycle. The arguments grow on each round, so a
check for repeated complete applications alone would miss it. An
acyclic graph lets several paths converge on the same interface.

Keep the existing rules for implementation prerequisites. While
establishing an implementation's implied evidence, withhold that
implementation as an evidence source and mark its complete application
active for recursive selection. If `A<Int>` implies `B<Int>` and the
only implementation of `B<Int>` requires `A<Int>`, that path returns
to the application whose evidence is still being established. The
checker would reject it. Independently available evidence can establish
the prerequisite.

## Evidence and experiments

- Require two implied interfaces on one declaration and reject an
  implementation missing either one.
- Accept a direct requirement and two implication paths that share one
  witness for the same complete application. Reject conflicting witnesses
  for that application. Exercise a generic prerequisite as abstract
  evidence and supply its witness at concrete use.
- Use an implied method from a separately checked module whose generic
  function declares only the source interface requirement.
- Combine an implication list with `K -> V` and check that the existing
  determination rule still fixes `V` before instantiating `Size<V>`.
- Reject a declaration cycle with growing arguments and an evidence
  cycle that crosses an implementation prerequisite.
- Check the selected evidence through elaboration and independent Core
  validation.

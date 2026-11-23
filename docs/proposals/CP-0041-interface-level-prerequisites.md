# CP-0041: Interface-level prerequisites

- ID: `CP-0041`
- Status: accepted
- Related: [DN-0069](../design/DN-0069-interface-level-prerequisites.md),
  [TASK-0076](../tasks/TASK-0076-interface-level-prerequisites.md)

This transition becomes current Ash when its implementation and
specification integrate into `main`.

## Current behavior

Interface headers can carry one total determination edge. An
implementation or global signature can require another interface.
Evidence for an interface application supplies its declared methods.

## Proposed behavior

An interface header may end with `implies` followed by a nonempty,
comma-separated list of complete applications of other interfaces.
Each application uses the declaring interface's parameters and follows
the ordinary arity, kind, visibility, and identity rules. The optional
determination edge precedes the implication list.

```ash
interface MeasureBy<K, V> where K -> V implies Size<V>, Label<K> {
    measure_by : (K, V) -> Int
}
```

Instantiate implications once the source application is complete.
Check the resulting product of direct and implied requirements under
the available premises. Concrete uses supply evidence for the entire
product. Paths to the same complete application in an evidence scope
share one coherent witness. A product with conflicting witnesses is
rejected.

Ordinary visibility applies whenever a concrete witness is selected. A
private implementation is available in its defining module. A caller
must satisfy the same prerequisite with evidence available in its scope.

An implementation or scoped evidence declaration must establish all
implied requirements before supplying its evidence. Ordinary evidence
selection may use the implementation's declared prerequisites. Generic
declarations receive one ordinary method evidence input per method of
each distinct application in the product.

Reject cycles among declared implications by canonical interface
identity, including cycles that change type arguments. While proving
an implementation's implied requirements, withhold the implementation
being established and mark its complete application active for
recursive selection. Existing implementation prerequisites keep their
ordinary admissibility and cycle checks.

## Semantic delta and specification

Evidence for `Measure<A>` can establish `Size<A>` when the declaring
interface implies it. A generic function with only `Measure<A>` may
call a visible `Size<A>` method. A standalone implementation
prerequisite keeps its existing scope.

Update the [grammar](../../spec/syntax.md#grammar),
[interface and evidence rules](../../spec/static-semantics.md#interfaces-and-constrained-schemes),
and [evidence lowering](../../spec/elaboration.md#interface-evidence-lowering)
for the declaration, checking, publication, and validated use of
implied evidence.

## Scope

The slice adds ordinary interface constraints beside the existing
single determination edge. It leaves general propositions, effect
requirements, and additional determination edges to separate designs.

## Required evidence

- Run a generic caller using an implied method across a module boundary.
  Cover multiple implications and composition with determination and
  ordinary implementation prerequisites.
- Reject missing or conflicting witnesses and accept a direct and
  implied path that share one witness, including a converging chain.
- Reject implication cycles by interface identity and circular evidence
  that combines an implication with an implementation prerequisite.
- Check malformed applications, preserve existing interface behavior,
  and exercise independent Core validation of the actual evidence path.

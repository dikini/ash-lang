# Continuation multiplicity and logical witnesses

This is an exploratory companion to [DN-0064](../DN-0064-logical-account-of-ash-effects.md)
and the [credibility assessment](credibility-assessment.md). It records a
requirement on the logical account and examines where a generic witness
mechanism could matter. It is not an Ash language change, a checker or runtime
proposal, or a proof that such a mechanism is sufficient.

## Design requirement and current evidence

The account must support a spectrum of continuation usage, including multiple
resumptions for backtracking. Current Ash's one-shot continuation capability
is a first implementation choice, not a restriction on that intended account.
The existing analysis remains evidence for current Ash: the
[specification](../../../spec/static-semantics.md#effects) requires every
normally completing clause path to consume its capability once by `resume` or
checked `discard`, and the
[execution rule](../../../spec/dynamic-semantics.md#effect-handlers-and-completion)
moves the captured segment and consumes the owner on resume. It does not
implement a reusable source continuation.

The positive credibility verdict in the earlier assessment is therefore about
the **one-shot fragment**. The evidence does not yet establish that its
owner-state rules or preservation proofs cover the requested spectrum.
Nevertheless, the separation between a computation's effect requirements and
its delimited continuation is a plausible starting point for investigating
that spectrum. A logical account whose primitive control rule requires every
continuation to be consumed at its first resumption would be too narrow.

## A discriminating example

This complete program describes the desired shape of a two-branch choice, but
is **not admitted by current Ash**. It is written in current-looking syntax
only to make the desired behavior concrete; it does not propose surface
syntax or alter current semantics.

```ash
effect Choose {
    pick : Unit -> Bool
}

main : Unit -> Int
main () = handle {
    match perform Choose.pick () {
        true => 1
        false => 2
    }
} with Choose {
    pick ignored => {
        let left = resume true
        let right = resume false
        left + right
    }
}
```

The checked current interpreter rejects the second resumption with
`effect.resume-already-consumed`. Under a candidate **sequential reusable**
resumption interpretation, the same captured remainder would be entered with
`true` and then `false`, returning `1` and `2` to the clause, which returns
`3`. This is an explanatory model result, not a claim about current Ash.

This `RRF` comparison uses the earlier resource-free model's completion
convention. It does not specify how a retained template is settled and
closed. The [subject-indexed interface examples](interface-witness-examples.md)
make that obligation explicit: each replay re-establishes the residual
contract, and the two-replay body closes the retained template before clause
finish, giving `RRDF` and result `21` for a remainder returning `10` or `11`.
Neither convention is implemented by current Ash.

The work after the request is executed for each resumption. Work before the
request is not automatically replayed. If a branch performs another effect,
that effect may occur on each invocation. A row that contains its instance
still says only that the effect is permitted; it is not a count of requests,
a record of their order, or evidence that repeated execution is safe.

Multiple resumptions do not by themselves specify rollback. A model might route
state through an outer handler shared by the branches, copy or restore a
branch-local state, or use another explicitly described interpretation. These
produce observably different behavior. Research on combining state and
nondeterminism makes that distinction explicit; see [From High to Low:
Simulating Nondeterminism and State with State](https://arxiv.org/abs/2312.02054).

## What can be shared across multiplicities

For a captured context `K`, request reply type `Q`, handler answer `A` and
outward requirement bound `eta`, retain the judgmental relationship

```text
K accepts a Q reply and produces an A answer with requirements bounded by eta
```

The delimiter, saved lexical instantiation and intervening handlers remain
part of `K`'s control meaning. In the deep-handling reading, each permitted
entry into `K` reinstalls the captured handler and crossed boundaries. Direct
work in the clause stays outside the captured handler until such an entry.
Those are control and typing relationships that can be studied independently
of a particular number of uses.

The **admissible use** and **completion** of `K` need additional premises. A
use policy may allow no resumptions, exactly one, at most one, a fixed finite
number, or an arbitrary finite number on a normally completing run. These are
examples of policies, not an exhaustive policy algebra. The first two facts
are separate: a policy on the number of `resume` calls does not by itself
specify how an abandoned capture is closed, whether a capture can escape, or
whether two resumptions may run concurrently. Current Ash's rule is best
stated as exactly one *completion action* on each normally completing path,
either `resume` or permitted `discard`; it is not exactly one resumption.

A total-program assumption can require a particular run and each resumption
under consideration to finish. It does not supply a fixed bound on the number
of uses in all admissible runs, or make effectful replay interchangeable with
rolling back state.

The [guarded-use derivation](guarded-use-derivation.md) develops this contract
for both one-shot and repeated use, including policy refinement and the
limits of current interface evidence. The
[multi-shot structural witness derivation](multishot-structural-witnesses.md)
works through witnessed contraction, guarded close and a bounded replay proof.

## Where witnesses could help

The current [proposition-fact direction](../DN-0059-compositional-contracts-and-evidence.md#subject-indexed-proposition-facts)
treats a simple witness as `P(subject) = true` for an identified static subject.
Facts carry no methods or runtime payload; the compiler owns the contracts
consumed by its rules. Their validation and registration remain open. This
refines the earlier witness sketches without changing their conditional
logical results. At the level of this investigation, one can express the
intended shape without selecting Ash syntax or a source representation for
continuations:

```text
captured context K has reply Q, answer A and effect bound eta
K satisfies the required continuation-use and environment conditions
---------------------------------------------------------------
a handler clause may use K according to the admitted policy
```

This is a schematic proof obligation, not an Ash typing rule. Evidence could
be represented or supplied in several places, and these are different facts:

1. **A handler or operation policy `P`** bounds permitted use traces. A
   separate compiler analysis derives a demand bound `U` from the body's
   actual possible uses and checks `U subset-of P`. Permission for many uses
   neither requires two resumptions nor proves that a body respects the
   policy. At most once includes zero; required completion or discard is a
   separate obligation.
2. **Captured-context evidence** can establish that the particular saved
   control and its dependencies may support that demand. It must account for
   the actual delimiter, pending control, owned obligations and relevant
   environment—not merely the operation signature or the effect row. The
   earlier conservative guarded contract requires support for every trace in
   `P`, even when `U` is narrower; a demand-based alternative would need its
   own stated contract. Policy restrictions do not assert contradictory
   physical facts about this support.
3. **Value- or type-level evidence** may contribute facts about values stored
   in that context. For example, an eventual `Duplicable<T>` witness might be
   a premise of a replay judgment. The ordinary type `T` alone need not
   describe all actual closure captures, scoped resource dependencies or
   pending completion obligations. A type fact reaches a value only under a
   defined propagation rule, and a fact about a static value parameter must
   hold for all runtime instances admitted for that subject.

These are separate mechanisms that must work together: the handler's intended
usage, evidence that the captured context supports it, and the operational
rules that resume or close control. A common judgment could connect them while
preserving their distinct meanings. The following is a *schematic* guarded
rule. `P` is a permission policy, `U` bounds the clause's actual use traces,
`D` describes the relevant context dependencies, and `w` is evidence; none is
proposed as Ash syntax or a new source type. `uses` represents the separate
analysis that produces `U`.

```sequent
Witness-Guarded-Use :=
  J; GAMMA |- K : Q => A ! eta with dependencies D
  J; GAMMA |- w witnesses support(P, D)
  J; GAMMA |- clause : A ! eta uses K with demand U
  U subset-of P
  ===>
  J; GAMMA |- clause is admissible for K under P
```

The witness premise is the point at which a future generic rule might consult
a declared or derived witness. It is not permission to assume the witness's
claim: the account must say what authenticates the evidence and how the
checker relates `D` to the actual captured control. The `uses` and inclusion
premises are also essential; a witness that a context can be replayed does not establish
that a particular clause uses it according to its declared policy. This rule
is an investigative schema, not a proposed compiler rule or a proof of
soundness.

The candidate design still has to specify how evidence for a *context* is
constructed from its frames and captured values, how it is specialized for
parametric code, and how it survives a call or module boundary. For a generic
function, one possible contract might require evidence for some type
parameters and a compositional account of the remaining control. The caller
and independent validator would still have to establish that the contract
covers the actual capture; a type-level witness by itself does not establish
that. No decision is made here that captured continuations are first-class
values or that a witness can be named for an arbitrary runtime continuation
in source code.

Genericity can avoid a separate hard-coded rule for every effect and usage
combination if the same core judgment can consume suitable evidence. It does
not by itself eliminate the distinct semantic obligations for selecting a
delimiter, reinstating control, repeating an entry, abandoning a capture, or
finishing owned scopes. Whether those obligations can share a small checker,
or what evidence is statically derivable and independently validated, remains
to be established. A declaration of a witness is meaningful only under a
stated rule for checking or trusting its claim; spelling an annotation does
not prove a semantic property.

### Context and resources

The existing cleanup examples show why these conditions cannot be inferred
from an effect row alone. A saved context may own completion obligations, and
closing it can require a particular surviving interpreter. Replaying that
context could repeat or duplicate resource use, completion, or effects unless
the chosen semantics and evidence account for them. Whether a given resource
is shared, copied, recreated, scoped to each branch, or forbids repetition is
an open semantic choice, not a property imposed here.

This issue is not confined to future linear source types. Current Ash already
has scoped resources and hidden one-shot continuation owners. Work on
[control-flow linearity](https://arxiv.org/abs/2307.09383) studies the general
interaction between multi-shot handlers and captured linear resources. Its
results motivate the distinction; they do not prove an Ash-specific rule or a
particular witness design.

## Small operation-tree comparison

For a resource-free operation tree, a deep handler can interpret a matching
request by running its clause with a metalevel resumption `k`; each use of
`k(q)` handles the original request's remainder with reply `q`. Such a
resumption can be invoked more than once in that mathematical model. The
operation-tree interpretation remains a candidate logical model, not an
implementation claim or an established equivalence with current Ash.

A bounded executable experiment is useful to separate the common deep-handler
behavior from one-shot ownership. It asks whether the same resource-free
handling equations reproduce the existing one-shot examples when a clause uses
its resumption once, and support the two-branch example when an explicitly
reusable model capability is used. The comparison must keep the current Ash
rejection visible. It must additionally distinguish a shared outside audit
handler from rollback: an event before the request occurs once; branch events
occur once per resumption in order. The experiment excludes real resource
ownership, cleanup, escaping continuations and compiler typing. Retain it only
if its results and the current Ash rejection check; it cannot establish a
multi-shot language design or soundness theorem.

[multishot_experiment.py](multishot_experiment.py) is the retained resource-free
model. At checkout `23cd78480942`, it produced `3` for the reusable two-branch
case. With an outside audit handler it produced the ordered events `prefix`,
`true`, `false` and result `3`. The same two-resumption request was rejected
by the one-shot model, and the actual Ash program above produced
`effect.resume-already-consumed`. Reproduce it after building the interpreter:

```sh
python3 docs/design/effects-logic/multishot_experiment.py
```

These checks show the distinction between the two simple control models and
one shared-interpreter trace. They do not prove the reusable model's typing,
resource safety, branch isolation or correspondence with a future Ash
implementation. The earlier [one-shot comparison](operation_tree_experiment.py)
continues to test the current fragment separately.

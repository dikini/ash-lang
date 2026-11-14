# One captured cleanup owner: witness contracts and preservation

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[captured support, replay and close](context-support-and-close.md).

This draft refines that note's clone-owned example. It is a candidate model,
not an Ash language rule, a proof about every Ash state, or a decision that
multi-shot must clone resources.

## Scope and assumptions

The selected capture contains, inner to outer, a pending frame `F`, one armed
cleanup owner `o`, and the selected handler `H`. There is one surviving outside
handler `J`. The pending frame contains a reference to `o`. The cleanup action
was evaluated before capture; on invocation it emits one audit operation and
returns `Unit`. Its required interpreter has identity `j`. The example has no
other owners, captures, effects or aliasing, and each resumed suffix and action
completes normally. Execution is sequential: a branch finishes before the next
one begins. Values and answer types are represented in the model by `Bool`
replies and `Int` answers. Owner references are the only modeled saved values.

Current Ash acquires a single cleanup invocation obligation after initialization
and preparation, and action completion transitions from armed through running
to complete. Copying a callable does not create another obligation; see
[current scoped cleanup](../../../spec/dynamic-semantics.md#scoped-cleanup-actions).
The candidate therefore assumes an owner-specific operation capable of
*creating* an independent invocation obligation. It is not derived from the
ordinary callable type or from a structural witness declaration.

## Witness contracts and composition

A continuation witness `w_k` admits an arbitrary finite sequence of sequential
replays followed by close. Its subject supplies the reply and answer interface;
it does not promise ownership safety by itself.

A cleanup-owner witness `w_o` is attached to the actual armed template owner
and the captured frame reference. In this model it guarantees that, on each
successful preparation:

- the template remains armed and retains its original owner identity;
- the branch receives a fresh, distinct owner identity and a new armed
  invocation obligation, created by the owner operation;
- every reference to the template owner within this modeled pending frame is
  rebound to the branch owner; its saved action and required interpreter are
  otherwise preserved;
- the operation leaves the template witness usable for the next branch.

The owner witness also guarantees that each such obligation can start once
and, assuming its action completes under the required interpreter, can finish
once. Preparation is pure and cannot fail **in this model**. A real owner may
need effectful, fallible acquisition; those effects, failure states and actual
resource semantics require separate contracts.

A handler witness records the identity and order of `H` and `J`. Its
compatibility with `w_o` has two separate requirements:

1. In a replay, handler selection in the restored stack `H :: [J]` finds `j`
   for the audit operation.
2. At template close, selection in the surviving stack `[J]` also finds `j`.

For this example `H` does not handle the audit effect, and `J` handles it with
identity `j`. The first requirement is not evidence for the second: if only
`H` handles audit, branch execution can select `j` but template close has no
interpreter. Conversely an intervening restored handler that handles audit
with a different identity can invalidate the first requirement even when `J`
is available for template close. A row containing the audit effect does not
identify either selected interpreter.

The combined support witness consists of `w_o`, the handler evidence, and the
proofs above, bound to the same template, saved frame, required identity and
outside context. The `w_k` use policy and combined support must agree on
sequential replay and final close. This is a concrete instance of `combine`
and `link`; it does not define those relations for arbitrary frame graphs.

## State, transitions and observation

Let a ready state be `R(n, closed, events)`. `n` is the next branch identity,
`closed` lists completed branch identities newest first, and `events` is the
instrumented cleanup trace newest first. The template has a distinct tagged
identity `template`; branch identities have the form `branch(i)`. Initially
`R(0, [], [])` owns the armed template. A typed active state carries a branch
owner, saved reference and phase. The only branches represented are owned by
the current active frame; the template is retained separately. Finished branch
identities are historical records, not live owners.

The successful transitions are:

```sequent
Prepare :=
  compatible(w_k, w_o, H, J, j)
  i = n
  ===>
  R(n, closed, events) -> Armed(i, ref=i, R(n+1, closed, events), H :: [J])

Start-Branch-Cleanup :=
  select_audit(H :: [J]) = j
  ===>
  Armed(i, ref=i, r, H :: [J]) -> Running(i, ref=i, r, H :: [J])

Finish-Branch-Cleanup :=
  audit action for branch(i) completes under j
  ===>
  Running(i, ref=i, R(n, closed, events), stack) -> R(n, i :: closed, branch(i) :: events)

Start-Template-Close :=
  select_audit([J]) = j
  ===>
  R(n, closed, events) -> Closing(R(n, closed, events), [J])

Finish-Template-Close :=
  audit action for template completes under j
  ===>
  Closing(R(n, closed, events), [J]) -> Done(n, closed, template :: events)
```

`Prepare` models acquisition, rebinding, restoration of the handler stack and
entry of the pending frame; the latter's reply produces `1` for `true` and `2`
for `false`. Starting and finishing are separate so that running cleanup cannot
be closed a second time. In this bounded model no transition captures a running
action. `Done` offers neither replay nor another close. The event tags expose
owner identity for verification; the corresponding source audit observation
forgets the tags, and is one audit event per finished action.

## Invariant and proof

For every reachable ready state `R(n, closed, events)`, require:

1. `closed` has no duplicate branch identity, and every member is less than `n`.
2. `events = map branch closed`; in particular, exactly one cleanup event has
   been recorded for each completed branch and none for the still-armed
   template.
3. The template is the sole template owner, remains armed, and no branch is
   active. The datatype of ready states records these facts. Handler evidence
   remains unchanged.

In an armed or running branch, its `owner` and `ref` are both the fresh `i`,
`i` is below the new counter and absent from `closed`, and the template
remains armed. The active state owns exactly that branch obligation; an armed
state can start, and a running state can finish. A closing state owns the
running template obligation and admits no branch. A done state has exactly one
template event and no live owner. These structural claims are relative to the
model's state types, not a claim about a concrete heap.

**One replay.** From the ready invariant, `n` is absent from `closed`, because
each closed identity is strictly less than `n`. `Prepare` allocates `n`,
advances the counter, and sets both the owner and its saved reference to `n`;
the distinct template tag prevents collision with the template. Compatibility
selects `j` on the restored stack. After start and successful finish, prepending
`n` preserves distinctness and the strict bound. Prepending `branch(n)` to the
event list restores the event-map equality. The same witness remains applicable
because the template, interpreter context and required identity were not
changed. Thus the resulting ready state satisfies the invariant.

**Template close.** In a ready state there is no active branch. Compatibility
selects `j` in `[J]`; start transfers the template from armed to running and
finish records its one cleanup event. The `Done` state has no operation that can
reuse or close the template. No branch owner is closed again, and `J` is not
owned or closed by this capture.

**Finite repetition.** Induction over a finite reply list starts from the
initial ready invariant and applies one-replay preservation at each element.
For `n` replies it produces `n` distinct completed branch owners, in creation
order when the history is read oldest first, and one branch audit event per
owner. Closing the remaining template adds exactly one more event, so the
source audit trace has length `n + 1`. Each answer follows the stated reply
mapping. This conditional progress result assumes preparation and each action
succeed and terminate; it is not a totality result for Ash code.

## Bounded proof experiment

Question: do the stated local transitions preserve fresh owner identities,
consistent rebinding, the ordered cleanup trace and the two independent
interpreter checks for every finite sequence of sequential branches? The Lean
model should represent branch owner identities, the saved reference, separate
armed/running states and actual interpreter selection; it should prove local
preservation and the finite result without proof holes or custom axioms, and
exhibit the missing-outside-interpreter counterexample. Retain it only if these
claims check. The model assumes the resource-specific owner witness is valid;
it does not prove cloning real Ash owners, compiler evidence construction,
actual runtime simulation, arbitrary aliases, failures, or nested captures.

[SingleCleanup.lean](SingleCleanup.lean) is the retained model. Its `Step`
relation has the five state transitions above. `step_preserves` proves the
state invariant for each transition and `reachable_invariant` proves it for
every state reachable from `initial`; `done_has_no_step` proves that this
relation cannot replay or close after completion. `prepare_is_fresh` and
`prepare_preserves_reference` isolate fresh allocation and rebinding.

For any finite reply list, `many_reachable` and `closed_reachable` connect the
replay function and final close to the transition relation. `many_answers`
checks the reply-to-answer mapping, and `completed_trace` proves distinct
completed branch identities, the owner-tagged cleanup trace and its length
`n + 1`. The two interpreter counterexamples check that neither selection
premise entails the other. `two_branches_example` checks replies `[true,
false]`, answers `[1, 2]`, and—when read oldest first—cleanup events for
branch 0, branch 1 and the template.

The owner witness is represented by the model's defined `prepare`, `start` and
`finish` operations; it is not a proof that any external resource supports
those operations. The step relation abstracts away reply values and action
execution; the reply-list function and event update provide the bounded
observations. No model step changes the compatible interpreter context. The
proofs use only standard Lean axioms (`propext` and `Quot.sound` where
reported), with no proof holes or custom axioms. Reproduce the check with:

```sh
cd docs/design/retained-control
lean -DwarningAsError=true ../effects-logic/SingleCleanup.lean
```

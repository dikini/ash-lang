# Completed product traces and cleanup evidence

Related: [machine invariant bridges](machine-invariant-bridges.md), the
[bounded generic witness calculus](generic-witness-calculus.md), and
[DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md).

This note asks how much of the proposed continuation, owner and effect evidence
can be connected to the *same completed product execution*. The experiments
compare the full ordered cleanup trace with an effects-only projection and
with independently supplied interpreter-context evidence. They are design
evidence, not Ash semantics. The product remains sequential and its cleanup
step summarizes an already completed micro-run atomically.

## Use and cleanup observations on one path

[GenericProductMicrotrace.lean](GenericProductMicrotrace.lean) audits every
step of a supplied product path using the single-owner microstep-backed close
contract. For each close it records the actual keyed step, its support,
before and after worlds, and its complete cleanup observations. The product
cleanup log is exactly the ordered concatenation of those records. Each
recorded close has a modeled discharge, a start and a finish, and a required
completion obligation at every started but unfinished micro-prefix. This
applies to any supplied completed product path as well as to prefixes.

[GenericProductCleanupAccounting.lean](GenericProductCleanupAccounting.lean)
relates those observations to the product's continuation-use events. Along
any supplied product path, the number of cleanup starts and cleanup finishes
each equals the number of product close events. For a finished path whose
initial demand is tracked and whose finite policy passes the retained-mode
check, the same path's use trace is accepted by the retained automaton and
contains exactly one close; its cleanup log has exactly one start and finish.
The theorem checks policy compatibility, not that the subject itself has
retained mode. Cleanup finish and clause finish are distinct observations.

These statements do not establish that a path exists or that replay, a reply
or cleanup is available. The product log accounts for explicit close
observations only; arbitrary branch effects are not recorded. The permitted
observation predicate is supplied, and no compiler effect-row check follows
from these results. A finite policy still cannot represent all of `R* D F`.

## Requests and interpreter context

[GenericProductProvenance.lean](GenericProductProvenance.lean) connects the
cleanup log of a supplied product path to request records. Its generic
theorem assumes that each close has an instrumented micro-run whose ordered
observations recover that close log. Under that assumption, the product log's
request identities, order and multiplicity are recovered, and every recorded
request has a labeled microstep and a candidate list obtained from its modeled
pre-step state. Its chronology encoding round-trips the supplied recording.

For the existing microstep-backed close, the file derives the instrumentation
premise from its admitted cleanup path. That instrumented state consists of a
cleanup phase and the prior cleanup history. The request identifiers are
natural-number keys; operation identity, arguments and reply payloads are
not modeled. History is local to each close, and the combined result is not
a single contiguous run through intervening product or branch activity. The
exported combined invariant retains request-step origins; it does not assert
an independent origin theorem for every emitted event.

The candidate extractor remains a parameter. A checked example pairs an
existing completed product path with a compatible instrumented cleanup run
whose supplied nearest candidate is a removed source handler. The separate
context test rejects that request even though the permissive close contract
accepts the path. This shows that recording requests does not by itself prove
interpreter admissibility. It does not show that every possible instrumentation
or candidate extractor rejects that path, or that the path is reachable in Ash.

## Captured owner through a completed path

[GenericOwnedCleanup.lean](GenericOwnedCleanup.lean) connects the abstract
owner-to-holder map to a one-owner cleanup action. Its selection lemma derives
an armed action and an exact single-owner captured footprint from fresh modeled
transfer, provided exactly that owner was selected. Its completed-path theorem
starts from a supplied product state satisfying that owner invariant, follows a
supplied guarded replay-only prefix to ready close, executes a supplied admitted
cleanup micro-run, and finishes the clause.

Preservation of the owner invariant across replay entry, branch execution and
settlement is required separately for each stage. This particular invariant
requires the selected holder to remain in the capture and the action to remain
armed at each stage; it does not cover a replay that temporarily moves that
holder. The close updates the holder
map by setting that owner's holder to `none` and leaves all other holder slots
unchanged. The theorem records one cleanup start and finish. To apply the
selection lemma, the product's initial world must be shown to be the world
constructed by selection; the completed-path theorem does not perform selection.
It also assumes an appropriate initial product ledger and control rather than
deriving them from that transfer.

[GenericOwnedCleanupExample.lean](GenericOwnedCleanupExample.lean) inhabits
the construction: a modeled selection moves owner `4` into a fresh capture,
then a product execution replays once, closes and finishes. Its cleanup trace
contains an effect and a request/reply pair; the selected owner is removed
from its holder slot and an owner of another capture keeps its holder. The
example constructs the product's initial state from the selected world rather
than taking a product-selection transition. Its separately constructed
product ledger does not contain the other capture's earlier ledger entry, so
the example does not show that entry's preservation. Its replay stages
preserve the entire world by equality, and its observation predicate is always
true.

This is a singleton-footprint experiment, not a general owner-collection or
alias-safety proof. Closing does not remove opaque owner state, unregister the
capture or invalidate references in this model; references can still point at
the removed owner. The example checks such a dangling reference after close.
The model does not derive replay framing from witnesses,
authenticate source-level references, or show that an Ash cleanup implements
the specified holder-map update.

[GenericOwnedProductProvenance.lean](GenericOwnedProductProvenance.lean)
connects this owned close contract to the request recorder. It extracts the
admitted micro-run embedded in that very close, then derives request records
for the same completed product path that supplies the owner accounting. The
combined theorem keeps the explicit replay-frame, policy-guard and admitted
micro-run premises. The candidate extractor is supplied, so a recorded
resolution is a result for that extractor, not a proof of an Ash handler
selection.

The concrete selection, replay, close and finish example is also used in a
checked same-path result: owner `4` is removed, owner `9` retains its holder,
and the recorded request is `7`. Its constant toy candidate list resolves the
request to candidate `40`; the observation predicate remains always true.
This does not add a product-selection transition, validate references, or
account for branch effects.

[GenericOwnedProductAccounting.lean](GenericOwnedProductAccounting.lean)
extends the use-policy and cleanup-count result to that owned close contract.
For the same supplied completed path, initial tracking and a finite policy
that passes the retained-mode check give an automaton-accepted use trace, one
close, one cleanup start and one cleanup finish. The theorem also recovers the
path's request records under a supplied candidate extractor. The generic
accounting theorem does not derive initial or final owner-holder equalities;
those require the separate framed-prefix premises above.

An additional checked result instantiates the joint accounting and request
theorem on the selected-owner replay-and-close example. Its candidate list is
empty, so it does not establish a usable handler. This is a different supplied
extractor from the constant list used in the previous paragraph; neither
extractor is derived from Ash's interpreter context.

## Evidence and retention

Retain these experiments while their stated path, ordering, owner and negative
context results compile with warnings denied. They depend on supplied
component relations, finished micro-runs, and context extractors; the checked
results do not establish a simulation, interactive atomicity or progress.

From `docs/design/retained-control`, run the evidence block in
[machine invariant bridges](machine-invariant-bridges.md#5-evidence-and-retention)
in the same shell, then run the following commands. The first block creates
`ash_proof_dir` and compiles the shared dependencies there.

```sh
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericRegularCompletion.olean" ../effects-logic/GenericRegularCompletion.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericProvenanceLog.olean" ../effects-logic/GenericProvenanceLog.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCleanupProductExample.olean" ../effects-logic/GenericCleanupProductExample.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericAuthorityBridge.olean" ../effects-logic/GenericAuthorityBridge.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericOwnedCleanup.olean" ../effects-logic/GenericOwnedCleanup.lean
for ash_module in GenericProductCleanupAccounting GenericProductProvenance GenericOwnedCleanupExample; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericOwnedProductProvenance.olean" ../effects-logic/GenericOwnedProductProvenance.lean
for ash_module in GenericProductMicrotrace GenericOwnedProductAccounting; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic "../effects-logic/$ash_module.lean"
done
```

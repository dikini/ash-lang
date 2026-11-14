/-
Connect the selected source subject to the keyed replay ledger.

The source projection, support binding, certificate projection, component
realization and ledger transition are explicit assumptions. This adapter does
not construct support, establish the correctness of source/key projections,
or prove that the component relations describe Ash execution.
-/

import GenericSelectionReplay
import GenericReplayIdentity

namespace AshGenericSelectedReplayIdentity

open AshSelection AshGenericSelectionBridge AshGenericSelectionReplay
open GenericReplayBridge GenericLink
open AshLogicCut (Certificate)

/-- The keyed replay subject contains the actual selected capture subject. -/
def replaySubject {Key : Type} (key : Key) (subject : Subject) (mode : Mode) :
    GenericReplayIdentity.Subject Key Subject Certificate :=
  ⟨key, subject, subject.selected.certificate, mode⟩

/--
The selected support satisfies keyed replay's source binding when the keyed
source projector and handler certificate projector describe that same subject.
-/
theorem selected_source_bound {World Support Key Reply Answer Owner : Type}
    (contract : GenericReplayIdentity.KeyedContract
      Frame Certificate Key Subject World Support Reply Answer Owner)
    (keyOf : Support → Key) (subjectOf : Support → Subject)
    (s : Support) (subject : Subject) (key : Key) (mode : Mode)
    (bound : BoundSupport contract.base keyOf subjectOf s subject key)
    (sourceProjection : contract.source subject = ⟨subject.inner, .handler subject.selected⟩)
    (certificateProjection : contract.base.certificate (.handler subject.selected) =
      some subject.selected.certificate) :
    GenericReplayIdentity.SourceBound contract (replaySubject key subject mode) s := by
  simp only [GenericReplayIdentity.SourceBound, replaySubject, sourceProjection, Branch.frames]
  exact ⟨certificateProjection, bound.sourceSegment, bound.sourceCertificate⟩

/--
An actual selected subject can share the keyed replay entry and its running
ledger slot. The selected stamp and translated frame order follow from the
separate realization law and the imported component contract. The supplied
keyed entry relation must actually implement its key and capture arguments.
-/
theorem selected_keyed_replay_entry {World Support Key Reply Answer Owner : Type}
    [DecidableEq Key]
    (contract : GenericReplayIdentity.KeyedContract
      Frame Certificate Key Subject World Support Reply Answer Owner)
    (keyOf : Support → Key) (subjectOf : Support → Subject)
    (requested : Nat) (stack : List Frame) (subject : Subject)
    (choice : Selection (accepts requested) stack subject.inner (.handler subject.selected)
      subject.outer)
    (support : Support) (key : Key) (mode : Mode)
    (bound : BoundSupport contract.base keyOf subjectOf support subject key)
    (sourceProjection : contract.source subject = ⟨subject.inner, .handler subject.selected⟩)
    (certificateProjection : contract.base.certificate (.handler subject.selected) =
      some subject.selected.certificate)
    (selectedStamp : frameStamp (contract.base.translateFrame support (.handler subject.selected)) =
      some (stamp subject.selected))
    (ledger : GenericReplayIdentity.Ledger Frame Certificate Key Subject Support Reply)
    (demand policy : Language) (reply : Reply) (before : World) (branch : Branch Frame)
    (pending : Support) (after : World) (clausePrefix : List Frame) (tail : List Use)
    (lookup : ledger key = some (GenericReplayIdentity.readyEntry
      (replaySubject key subject mode) support demand policy))
    (ready : contract.base.ready support before) (framed : contract.base.framed before)
    (entered : contract.enter key subject mode reply support before branch pending after)
    (covered : Coverage (.ready demand policy)) (compatible : checkMode mode policy = true)
    (demanded : Use.replay :: tail ∈ demand) :
    let selected := replaySubject key subject mode
    let next := GenericReplayIdentity.put ledger key
      (GenericReplayIdentity.runningEntry selected pending demand policy reply branch
        clausePrefix subject.outer)
    GenericReplayIdentity.EntryStep contract selected demand policy reply ledger before after next ∧
    next key = some (GenericReplayIdentity.runningEntry selected pending demand policy reply branch
      clausePrefix subject.outer) ∧
    (∀ other, other ≠ key → next other = ledger other) ∧
    branch.inner = subject.inner.map (contract.base.translateFrame support) ∧
    frameStamp branch.selected = some (stamp subject.selected) ∧
    contract.base.certificate branch.selected = some subject.selected.certificate ∧
    contract.base.sourceCertificate pending subject.selected.certificate ∧
    Coverage (awaiting mode demand policy) := by
  have source := selected_source_bound contract keyOf subjectOf support subject key mode bound
    sourceProjection certificateProjection
  have keyed := GenericReplayIdentity.entry_preserves_key contract ledger
    (replaySubject key subject mode) support demand policy reply before branch pending after
    clausePrefix subject.outer tail lookup source ready framed entered covered compatible demanded
  have baseEntered := contract.enterBase (replaySubject key subject mode) reply support before
    branch pending after entered
  have actual := selected_replay_entry contract.base keyOf subjectOf requested subject.payload stack
    subject.inner subject.outer subject.selected choice support key bound selectedStamp mode before
    branch pending after clausePrefix demand policy tail ready framed baseEntered covered compatible
    demanded
  obtain ⟨_, _, _, _, _, innerEq, _, preservedStamp, cert, pendingCert, _, _, coverage⟩ := actual
  exact ⟨keyed.1, keyed.2.1, keyed.2.2.1, innerEq, preservedStamp, cert, pendingCert, coverage⟩

/--
If the component's segment laws hold, a retained entry followed by a completed
settlement leaves the residual support bound to the same selected capture.
This is a source-binding result, not a claim that another entry succeeds or
that the caller's key and subject projections are preserved by the component.
-/
theorem selected_retained_source_survives {World Support Key Reply Answer Owner : Type}
    (contract : GenericReplayIdentity.KeyedContract
      Frame Certificate Key Subject World Support Reply Answer Owner)
    (laws : GenericReplayIdentity.SegmentLaws contract)
    (keyOf : Support → Key) (subjectOf : Support → Subject)
    (support : Support) (subject : Subject) (key : Key) (reply : Reply) (answer : Answer)
    (bound : BoundSupport contract.base keyOf subjectOf support subject key)
    (sourceProjection : contract.source subject = ⟨subject.inner, .handler subject.selected⟩)
    (certificateProjection : contract.base.certificate (.handler subject.selected) =
      some subject.selected.certificate)
    (beforeEntry : World) (branch : Branch Frame) (pending : Support) (afterEntry : World)
    (ready : contract.base.ready support beforeEntry) (framed : contract.base.framed beforeEntry)
    (entered : contract.enter key subject .retained reply support beforeEntry branch pending afterEntry)
    (beforeReturn : World) (residual : Support) (afterReturn : World)
    (settled : contract.settle key subject .retained reply answer pending branch beforeReturn
      residual afterReturn) :
    GenericReplayIdentity.SourceBound contract (replaySubject key subject .retained) residual := by
  have initially := selected_source_bound contract keyOf subjectOf support subject key .retained
    bound sourceProjection certificateProjection
  have pendingBound := GenericReplayIdentity.source_bound_after_entry contract laws
    (replaySubject key subject .retained) reply support beforeEntry branch pending afterEntry
    initially ready framed entered
  exact GenericReplayIdentity.source_bound_after_retained_return contract laws
    (replaySubject key subject .retained) reply answer pending branch beforeReturn residual
    afterReturn rfl pendingBound settled

/--
With a completed retained return, the same ledger subject is ready under the
derived demand and policy, and its residual support remains source-bound.
Further entry still requires the next demand, mode, component and realization
premises. The result-dependency producer and segment laws remain assumptions.
-/
theorem selected_retained_return {World Support Key Reply Answer Owner : Type}
    [DecidableEq Key]
    (contract : GenericReplayIdentity.KeyedContract
      Frame Certificate Key Subject World Support Reply Answer Owner)
    (laws : GenericReplayIdentity.SegmentLaws contract)
    (keyOf : Support → Key) (subjectOf : Support → Subject)
    (support : Support) (subject : Subject) (key : Key) (reply : Reply) (answer : Answer)
    (bound : BoundSupport contract.base keyOf subjectOf support subject key)
    (sourceProjection : contract.source subject = ⟨subject.inner, .handler subject.selected⟩)
    (certificateProjection : contract.base.certificate (.handler subject.selected) =
      some subject.selected.certificate)
    (beforeEntry : World) (branch : Branch Frame) (pending : Support) (afterEntry : World)
    (ready : contract.base.ready support beforeEntry) (framed : contract.base.framed beforeEntry)
    (entered : contract.enter key subject .retained reply support beforeEntry branch pending afterEntry)
    (ledger : GenericReplayIdentity.Ledger Frame Certificate Key Subject Support Reply)
    (demand policy : Language) (clausePrefix : List Frame) (beforeReturn : World)
    (residual : Support) (afterReturn : World)
    (lookup : ledger key = some (GenericReplayIdentity.runningEntry
      (replaySubject key subject .retained) pending demand policy reply branch clausePrefix subject.outer))
    (finished : contract.base.finished pending branch beforeReturn)
    (returnFramed : contract.base.framed beforeReturn)
    (settled : contract.settle key subject .retained reply answer pending branch beforeReturn
      residual afterReturn)
    (covered : Coverage (awaiting .retained demand policy)) :
    let selected := replaySubject key subject .retained
    let next := GenericReplayIdentity.put ledger key
      (GenericReplayIdentity.returnedEntry selected residual demand policy)
    GenericReplayIdentity.ReturnStep contract selected demand policy reply answer ledger
      beforeReturn afterReturn next ∧
    next key = some (GenericReplayIdentity.readyEntry selected residual
      (derivative .replay demand) (derivative .replay policy)) ∧
    (∀ other, other ≠ key → next other = ledger other) ∧
    contract.base.ready residual afterReturn ∧
    GenericReplayIdentity.SourceBound contract selected residual ∧
    GenericReplayIdentity.ResultSafe contract.dependencies contract.live answer afterReturn ∧
    Coverage (.ready (derivative .replay demand) (derivative .replay policy)) := by
  have initially := selected_source_bound contract keyOf subjectOf support subject key .retained
    bound sourceProjection certificateProjection
  have pendingBound := GenericReplayIdentity.source_bound_after_entry contract laws
    (replaySubject key subject .retained) reply support beforeEntry branch pending afterEntry
    initially ready framed entered
  have residualBound := GenericReplayIdentity.source_bound_after_retained_return contract laws
    (replaySubject key subject .retained) reply answer pending branch beforeReturn residual
    afterReturn rfl pendingBound settled
  have result := GenericReplayIdentity.return_preserves_key contract ledger
    (replaySubject key subject .retained) pending demand policy reply answer branch beforeReturn
    residual afterReturn clausePrefix subject.outer lookup finished returnFramed settled
    pendingBound.2.2 covered
  obtain ⟨step, slot, other, _, _, retainedReady, _, safe, coverage, _⟩ := result
  have readySlot : GenericReplayIdentity.put ledger key
      (GenericReplayIdentity.returnedEntry (replaySubject key subject .retained) residual demand policy)
      key = some (GenericReplayIdentity.readyEntry (replaySubject key subject .retained) residual
        (derivative .replay demand) (derivative .replay policy)) := by
    simpa [GenericReplayIdentity.returnedEntry, GenericReplayIdentity.readyEntry,
      GenericReplayIdentity.returnedPhase, replaySubject, returned] using slot
  exact ⟨step, readySlot, other, retainedReady rfl, residualBound, safe, coverage⟩

#print axioms selected_source_bound
#print axioms selected_keyed_replay_entry
#print axioms selected_retained_source_survives
#print axioms selected_retained_return

end AshGenericSelectedReplayIdentity

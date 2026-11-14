import GenericLedgerSelection
import GenericControlOwnership

/-!
Reachability of the live ledger invariant in a bounded transition model.
Selection requires fresh key and fresh live capture guards. Replay transitions
are raw GenericReplayIdentity relations: their component relations and world
are abstract, and policy, effects, authentication, other holders, close,
deletion, cleanup, and concrete ownership transfer are not verified here.
The arbitrary selection transfer is a relation, not an ownership contract.
The selection rule does not create a control state or synchronize a clause;
the control-step projection below applies only to existing control states.
-/

namespace GenericLedgerReachability

open GenericLink GenericReplayIdentity GenericLedgerInvariant GenericLedgerSelection

variable {Frame Cert Key Capture World Support Reply Answer Owner : Type}

abbrev State (Frame Cert Key Capture World Support Reply : Type) :=
  Ledger Frame Cert Key Capture Support Reply × World

def emptyState (world : World) : State Frame Cert Key Capture World Support Reply :=
  (fun _ ↦ none, world)

/-- Selection's two guards are input premises, not the desired invariant as a
    postcondition. The supplied transfer relation says nothing by itself about
    real owner authority; no well-formedness property is assumed of it. -/
inductive Step [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (selectTransfer : World → Subject Key Capture Cert → World → Prop) :
    State Frame Cert Key Capture World Support Reply →
      State Frame Cert Key Capture World Support Reply → Prop where
  | select (ledger : Ledger Frame Cert Key Capture Support Reply) (before after : World)
      (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
      (freshKey : ledger subject.key = none) (freshCapture : FreshLiveCapture ledger subject.capture)
      (transfer : selectTransfer before subject after) :
      Step contract selectTransfer (ledger, before)
        (put ledger subject.key (readyEntry subject support demand policy), after)
  | entry (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
      (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
      (step : EntryStep contract subject demand policy reply ledger before after next) :
      Step contract selectTransfer (ledger, before) (next, after)
  | settle (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
      (answer : Answer) (ledger next : Ledger Frame Cert Key Capture Support Reply)
      (before after : World)
      (step : ReturnStep contract subject demand policy reply answer ledger before after next) :
      Step contract selectTransfer (ledger, before) (next, after)

theorem step_preserves [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (selectTransfer : World → Subject Key Capture Cert → World → Prop)
    (before after : State Frame Cert Key Capture World Support Reply)
    (step : Step contract selectTransfer before after) (valid : LiveWellFormed before.1) :
    LiveWellFormed after.1 := by
  cases step with
  | select ledger before after subject support demand policy freshKey freshCapture _ =>
    exact (live_selection_iff ledger subject support demand policy valid freshKey).2 freshCapture
  | entry subject demand policy reply ledger next before after step =>
    exact live_entry_preserves contract subject demand policy reply ledger next before after step valid
  | settle subject demand policy reply answer ledger next before after step =>
    exact live_return_preserves contract subject demand policy reply answer ledger next before after step valid

/-- Every existing modeled control entry/return projects to a ledger step.
    The converse is false in general: ledger steps do not constrain control.
    In particular this does not connect selection to a fresh clause frame. -/
theorem control_step_projects [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (selectTransfer : World → Subject Key Capture Cert → World → Prop)
    (subject : Subject Key Capture Cert)
    {before after : GenericControlOwnership.State Frame Cert Key Capture World Support Reply}
    (controlStep : GenericControlOwnership.Step contract subject before after) :
    Step contract selectTransfer (before.ledger, before.world) (after.ledger, after.world) := by
  cases controlStep with
  | enter ledger before after support pending demand policy reply branch clausePrefix outer lookup entered =>
    exact .entry subject demand policy reply ledger _ before after
      (.start support pending branch clausePrefix outer lookup entered)
  | resumeReturn ledger before after pending residual demand policy reply answer branch clausePrefix outer lookup finished settled =>
    exact .settle subject demand policy reply answer ledger _ before after
      (.settle pending residual branch clausePrefix outer lookup finished settled)

inductive Reachable [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (selectTransfer : World → Subject Key Capture Cert → World → Prop)
    (initial : State Frame Cert Key Capture World Support Reply) :
    State Frame Cert Key Capture World Support Reply → Prop where
  | initial : Reachable contract selectTransfer initial initial
  | next {before after} : Reachable contract selectTransfer initial before →
      Step contract selectTransfer before after → Reachable contract selectTransfer initial after

theorem empty_liveWellFormed :
    LiveWellFormed (fun _ : Key ↦ none : Ledger Frame Cert Key Capture Support Reply) := by
  constructor
  · exact (empty_wellFormed (Frame := Frame) (Cert := Cert) (Capture := Capture)
      (Support := Support) (Reply := Reply)).1
  · intro _ _ _ _ lookup
    cases lookup

/-- Every finite reachable state from an empty ledger is live well formed. -/
theorem reachable_wellFormed [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (selectTransfer : World → Subject Key Capture Cert → World → Prop) (world : World)
    (state : State Frame Cert Key Capture World Support Reply)
    (reachable : Reachable contract selectTransfer (emptyState world) state) :
    LiveWellFormed state.1 := by
  induction reachable with
  | initial => exact empty_liveWellFormed
  | next _ transition invariant => exact step_preserves contract selectTransfer _ _ transition invariant

/-! Fresh keys alone do not prevent two keys from naming the same live capture.
This finite counterexample concerns identity only, not overlapping resources. -/
def oneReady : Ledger Nat Nat Nat Nat Nat Bool :=
  put (fun _ ↦ none) oldSubject.key (readyEntry oldSubject 0 [] [])

theorem oneReady_valid : LiveWellFormed oneReady := by
  have keyFresh : (fun _ : Nat ↦ (none : Option (Entry Nat Nat Nat Nat Nat Bool))) oldSubject.key = none := rfl
  have captureFresh : FreshLiveCapture
      (fun _ : Nat ↦ (none : Option (Entry Nat Nat Nat Nat Nat Bool))) oldSubject.capture := by
    intro _ _ lookup
    cases lookup
  exact (live_selection_iff (fun _ ↦ none) oldSubject 0 [] [] empty_liveWellFormed keyFresh).2 captureFresh

theorem fresh_key_alone_fails : oneReady newSubject.key = none ∧
    ¬ LiveWellFormed (put oneReady newSubject.key (readyEntry newSubject 0 [] [])) := by
  constructor
  · simp [oneReady, oldSubject, newSubject, put]
  · intro invalid
    have first : put oneReady newSubject.key (readyEntry newSubject 0 [] []) 1 =
        some (readyEntry oldSubject 0 [] []) := by simp [oneReady, oldSubject, newSubject, put]
    have second : put oneReady newSubject.key (readyEntry newSubject 0 [] []) 2 =
        some (readyEntry newSubject 0 [] []) := by simp [newSubject, put]
    have bad := invalid.2 1 2 (readyEntry oldSubject 0 [] []) (readyEntry newSubject 0 [] [])
      first second (by trivial) (by trivial) rfl
    contradiction

/-! An inhabited selection, entry and one-shot return. This is the imported
toy keyed contract and raw relations, not an Ash handler or policy proof. -/
def demoSubject : Subject Nat Nat Nat := ⟨9, 7, 7, .move⟩
def demoTransfer (before : Nat) (_ : Subject Nat Nat Nat) (after : Nat) : Prop := before = after
def demoReady : Ledger Nat Nat Nat Nat Nat Bool :=
  put (fun _ ↦ none) demoSubject.key (readyEntry demoSubject 7 oneShot oneShot)
def demoRunning : Ledger Nat Nat Nat Nat Nat Bool :=
  put demoReady demoSubject.key
    (runningEntry demoSubject 7 oneShot oneShot true GenericReplayBridge.exampleBranch [8] [6])
def demoReturned : Ledger Nat Nat Nat Nat Nat Bool :=
  put demoRunning demoSubject.key (returnedEntry demoSubject 7 oneShot oneShot)

theorem demo_selection : Step exampleKeyed demoTransfer (emptyState 0) (demoReady, 0) := by
  apply Step.select (fun _ ↦ none) 0 0 demoSubject 7 oneShot oneShot
  · rfl
  · intro _ _ lookup
    cases lookup
  · rfl

theorem demo_entry : Step exampleKeyed demoTransfer (demoReady, 0) (demoRunning, 0) := by
  apply Step.entry demoSubject oneShot oneShot true demoReady demoRunning 0 0
  apply EntryStep.start 7 7 GenericReplayBridge.exampleBranch [8] [6]
  · exact put_same _ _ _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem demo_return : Step exampleKeyed demoTransfer (demoRunning, 0) (demoReturned, 1) := by
  apply Step.settle demoSubject oneShot oneShot true 7 demoRunning demoReturned 0 1
  apply ReturnStep.settle 7 7 GenericReplayBridge.exampleBranch [8] [6]
  · exact put_same _ _ _
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem demo_reachable :
    Reachable exampleKeyed demoTransfer (emptyState 0) (demoReturned, 1) := by
  exact .next (.next (.next .initial demo_selection) demo_entry) demo_return

theorem demo_consumed : demoReturned demoSubject.key =
    some (returnedEntry demoSubject 7 oneShot oneShot) ∧
    ¬ Active (returnedEntry demoSubject 7 oneShot oneShot : Entry Nat Nat Nat Nat Nat Bool) := by
  constructor
  · exact put_same _ _ _
  · simp [Active, returnedEntry, returnedPhase, demoSubject]

end GenericLedgerReachability

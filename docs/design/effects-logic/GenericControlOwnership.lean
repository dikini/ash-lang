import GenericReplayIdentity

/-!
Bounded clause-control and ledger synchronization experiment.

This model gives the saved clause an explicit ready, busy or consumed marker.
It assumes atomic successful component operations, an already evaluated reply,
and an already completed branch at return. It does not derive policy guards,
resource laws, typing, interpreter validity, branch evaluation, nested capture,
or a simulation of Ash. The state does not contain the currently evaluated
expression or returned answer; the return rule does not prove value delivery.
The synchronization predicates describe one local frame, not uniqueness of
all frames or a global control invariant.
-/

namespace GenericControlOwnership

open GenericReplayBridge GenericReplayIdentity GenericLink

inductive Status where
  | ready | busy | consumed
  deriving DecidableEq, Repr

inductive Item (Frame Key : Type) where
  | frame (value : Frame)
  | returnTo (key : Key)
  | clause (key : Key) (status : Status)
  deriving DecidableEq

def statusOf {Frame Key Reply : Type} : GenericReplayIdentity.Phase Frame Key Reply → Status
  | .ready => .ready
  | .running _ _ _ => .busy
  | .consumed => .consumed

def returnedStatus (mode : Mode) : Status :=
  match mode with
  | .move => .consumed
  | .retained => .ready

theorem returned_status_matches (mode : Mode) :
    statusOf (returnedPhase mode : GenericReplayIdentity.Phase Frame Key Reply) = returnedStatus mode := by
  cases mode <;> rfl

def clauseControl {Frame Key : Type} (key : Key) (status : Status)
    (clausePrefix outer : List Frame) : List (Item Frame Key) :=
  clausePrefix.map Item.frame ++ [Item.clause key status] ++ outer.map Item.frame

def runningControl {Frame Key : Type} (key : Key) (branch : Branch Frame)
    (clausePrefix outer : List Frame) : List (Item Frame Key) :=
  branch.frames.map Item.frame ++ Item.returnTo key :: clauseControl key .busy clausePrefix outer

variable {Frame Cert Key Capture World Support Reply Answer Owner : Type}

structure State (Frame Cert Key Capture World Support Reply : Type) where
  ledger : Ledger Frame Cert Key Capture Support Reply
  world : World
  control : List (Item Frame Key)

/-- One ready or consumed clause frame matches its ledger slot. -/
def ClauseSync (subject : Subject Key Capture Cert) (clausePrefix outer : List Frame)
    (state : State Frame Cert Key Capture World Support Reply) : Prop :=
  ∃ entry status,
    state.ledger subject.key = some entry ∧ entry.subject = subject ∧
    statusOf entry.phase = status ∧ status ≠ .busy ∧
    state.control = clauseControl subject.key status clausePrefix outer

/-- A running branch has the same key, branch and saved clause as its slot. -/
def RunningSync (subject : Subject Key Capture Cert) (clausePrefix outer : List Frame)
    (state : State Frame Cert Key Capture World Support Reply) : Prop :=
  ∃ entry reply branch,
    state.ledger subject.key = some entry ∧ entry.subject = subject ∧
    entry.phase = .running reply branch (savedControl subject.key clausePrefix outer) ∧
    state.control = runningControl subject.key branch clausePrefix outer

/-- The branch has reached its return marker, while the same slot is running. -/
def ReturnSync (subject : Subject Key Capture Cert) (clausePrefix outer : List Frame)
    (state : State Frame Cert Key Capture World Support Reply) : Prop :=
  ∃ entry reply branch,
    state.ledger subject.key = some entry ∧ entry.subject = subject ∧
    entry.phase = .running reply branch (savedControl subject.key clausePrefix outer) ∧
    state.control = Item.returnTo subject.key :: clauseControl subject.key .busy clausePrefix outer

/--
These are only the control and keyed-operation parts of the candidate rules.
The source control itself supplies the saved clause frames. Entry does not
assert a policy guard; branch reduction to the return marker is not modeled.
-/
inductive Step [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) :
    State Frame Cert Key Capture World Support Reply →
    State Frame Cert Key Capture World Support Reply → Prop where
  | enter (ledger : Ledger Frame Cert Key Capture Support Reply) (before after : World)
      (support pending : Support) (demand policy : Language) (reply : Reply)
      (branch : Branch Frame) (clausePrefix outer : List Frame)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after) :
      Step contract subject
        ⟨ledger, before, clauseControl subject.key .ready clausePrefix outer⟩
        ⟨put ledger subject.key (runningEntry subject pending demand policy reply branch clausePrefix outer),
          after, runningControl subject.key branch clausePrefix outer⟩
  | resumeReturn (ledger : Ledger Frame Cert Key Capture Support Reply) (before after : World)
      (pending residual : Support) (demand policy : Language) (reply : Reply) (answer : Answer)
      (branch : Branch Frame) (clausePrefix outer : List Frame)
      (lookup : ledger subject.key = some (runningEntry subject pending demand policy reply branch clausePrefix outer))
      (finished : contract.base.finished pending branch before)
      (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after) :
      Step contract subject
        ⟨ledger, before, Item.returnTo subject.key :: clauseControl subject.key .busy clausePrefix outer⟩
        ⟨put ledger subject.key (returnedEntry subject residual demand policy), after,
          clauseControl subject.key (returnedStatus subject.mode) clausePrefix outer⟩

/-- Entry writes the same subject, reply, branch and saved context to its slot. -/
theorem entered_control_synchronized [DecidableEq Key]
    (subject : Subject Key Capture Cert)
    (ledger : Ledger Frame Cert Key Capture Support Reply) (after : World)
    (pending : Support) (demand policy : Language) (reply : Reply) (branch : Branch Frame)
    (clausePrefix outer : List Frame) :
    RunningSync subject clausePrefix outer
      ⟨put ledger subject.key (runningEntry subject pending demand policy reply branch clausePrefix outer),
        after, runningControl subject.key branch clausePrefix outer⟩ := by
  exact ⟨_, reply, branch, put_same _ _ _, rfl, rfl, rfl⟩

/-- Return changes the actual clause marker to match the residual ledger phase. -/
theorem returned_control_synchronized [DecidableEq Key]
    (subject : Subject Key Capture Cert)
    (ledger : Ledger Frame Cert Key Capture Support Reply) (after : World)
    (residual : Support) (demand policy : Language) (clausePrefix outer : List Frame) :
    ClauseSync subject clausePrefix outer
      ⟨put ledger subject.key (returnedEntry subject residual demand policy), after,
        clauseControl subject.key (returnedStatus subject.mode) clausePrefix outer⟩ := by
  refine ⟨_, _, put_same _ _ _, rfl, returned_status_matches subject.mode, ?_, rfl⟩
  cases subject.mode <;> decide

/-- Every displayed control step produces its corresponding synchronized state. -/
theorem step_target_synchronized [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    {before after : State Frame Cert Key Capture World Support Reply}
    (step : Step contract subject before after) :
    (∃ clausePrefix outer, RunningSync subject clausePrefix outer after) ∨
      ∃ clausePrefix outer, ClauseSync subject clausePrefix outer after := by
  cases step with
  | enter ledger before after support pending demand policy reply branch clausePrefix outer lookup entered =>
    exact Or.inl ⟨clausePrefix, outer,
      entered_control_synchronized subject ledger after pending demand policy reply branch clausePrefix outer⟩
  | resumeReturn ledger before after pending residual demand policy reply answer branch clausePrefix outer lookup finished settled =>
    exact Or.inr ⟨clausePrefix, outer,
      returned_control_synchronized subject ledger after residual demand policy clausePrefix outer⟩

/-- Each case uses the actual clause control on both sides of the step. -/
theorem step_control_synchronized [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    {before after : State Frame Cert Key Capture World Support Reply}
    (step : Step contract subject before after) :
    (∃ clausePrefix outer, ClauseSync subject clausePrefix outer before ∧
      RunningSync subject clausePrefix outer after) ∨
    (∃ clausePrefix outer, ReturnSync subject clausePrefix outer before ∧
      ClauseSync subject clausePrefix outer after) := by
  cases step with
  | enter ledger before after support pending demand policy reply branch clausePrefix outer lookup entered =>
    refine Or.inl ⟨clausePrefix, outer, ?_, ?_⟩
    · exact ⟨_, .ready, lookup, rfl, rfl, by decide, rfl⟩
    · exact entered_control_synchronized subject ledger after pending demand policy reply branch clausePrefix outer
  | resumeReturn ledger before after pending residual demand policy reply answer branch clausePrefix outer lookup finished settled =>
    refine Or.inr ⟨clausePrefix, outer, ?_, ?_⟩
    · exact ⟨_, reply, branch, lookup, rfl, rfl, rfl⟩
    · exact returned_control_synchronized subject ledger after residual demand policy clausePrefix outer

/-- The preceding structural pop alone does not change a busy marker. -/
theorem pop_alone_does_not_restore_marker (key : Key) :
    (Item.returnTo key :: [Item.clause key .busy] : List (Item Frame Key)).tail =
      [Item.clause key .busy] := rfl

end GenericControlOwnership

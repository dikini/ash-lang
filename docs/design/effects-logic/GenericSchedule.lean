import Lean

/-!
Finite schedule check for the candidate calculus in generic-witness-calculus.md.
The traversal retains owner frames and drops other frames. Dependencies `(b, a)`
require both owners to occur and `b` to be earlier than `a`. Owner identities
are unique in an accepted schedule. This is not a proof of component laws,
interpreter selection, actual Ash extraction, or machine preservation.
-/

namespace GenericSchedule

inductive Frame (Owner : Type) where
  | owner (id : Owner)
  | other
  deriving DecidableEq, Repr

def traversal {Owner : Type} (frames : List (Frame Owner)) : List Owner :=
  frames.filterMap fun frame ↦
    match frame with
    | .owner id => some id
    | .other => none

def DependencyHolds {Owner : Type} [DecidableEq Owner]
    (schedule : List Owner) (dependency : Owner × Owner) : Prop :=
  dependency.1 ∈ schedule ∧ dependency.2 ∈ schedule ∧
    schedule.idxOf dependency.1 < schedule.idxOf dependency.2

def dependencyCheck {Owner : Type} [DecidableEq Owner]
    (schedule : List Owner) (dependency : Owner × Owner) : Bool :=
  decide (dependency.1 ∈ schedule ∧ dependency.2 ∈ schedule ∧
    schedule.idxOf dependency.1 < schedule.idxOf dependency.2)

def check {Owner : Type} [DecidableEq Owner]
    (frames : List (Frame Owner)) (schedule : List Owner)
    (dependencies : List (Owner × Owner)) : Bool :=
  decide (schedule = traversal frames ∧ schedule.Nodup) &&
    dependencies.all (dependencyCheck schedule)

def Valid {Owner : Type} [DecidableEq Owner]
    (frames : List (Frame Owner)) (schedule : List Owner)
    (dependencies : List (Owner × Owner)) : Prop :=
  schedule = traversal frames ∧ schedule.Nodup ∧
    ∀ dependency ∈ dependencies, DependencyHolds schedule dependency

theorem check_iff_valid {Owner : Type} [DecidableEq Owner]
    (frames : List (Frame Owner)) (schedule : List Owner)
    (dependencies : List (Owner × Owner)) :
    check frames schedule dependencies = true ↔ Valid frames schedule dependencies := by
  simp [check, dependencyCheck, DependencyHolds, Valid, and_assoc]

theorem check_sound {Owner : Type} [DecidableEq Owner]
    {frames : List (Frame Owner)} {schedule : List Owner}
    {dependencies : List (Owner × Owner)} (accepted : check frames schedule dependencies = true) :
    Valid frames schedule dependencies :=
  (check_iff_valid frames schedule dependencies).mp accepted

theorem accepted_dependency_order {Owner : Type} [DecidableEq Owner]
    {frames : List (Frame Owner)} {schedule : List Owner}
    {dependencies : List (Owner × Owner)} (accepted : check frames schedule dependencies = true)
    {b a : Owner} (specified : (b, a) ∈ dependencies) :
    b ∈ traversal frames ∧ a ∈ traversal frames ∧
      (traversal frames).idxOf b < (traversal frames).idxOf a := by
  obtain ⟨same, _, deps⟩ := check_sound accepted
  have order := deps (b, a) specified
  simpa [same, DependencyHolds] using order

def goodFrames : List (Frame Nat) := [.other, .owner 2, .owner 1, .other]
def wrongFrames : List (Frame Nat) := [.owner 1, .owner 2]
def orderBA : List Nat := [2, 1]
def dependsBA : List (Nat × Nat) := [(2, 1)]

theorem valid_b_before_a : check goodFrames orderBA dependsBA = true := by decide
theorem reversed_actual_frames_rejected : check wrongFrames orderBA dependsBA = false := by decide
theorem wrong_dependency_order_rejected :
    check wrongFrames [1, 2] dependsBA = false := by decide
theorem missing_owner_rejected : check [.owner (2 : Nat)] [2] dependsBA = false := by decide
theorem duplicate_owner_rejected :
    check [.owner (2 : Nat), .owner 1, .owner 2] [2, 1, 2] dependsBA = false := by decide
theorem cycle_rejected : check goodFrames orderBA [(2, 1), (1, 2)] = false := by decide

end GenericSchedule

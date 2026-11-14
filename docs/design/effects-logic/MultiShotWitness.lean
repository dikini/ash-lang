/-
Resource-free replay and one-use-owner countermodel for DN-0064.

This model does not implement Ash, effect rows, cleanup, or witness selection.
The Boolean world is a deliberately small, abstract ownership state.
-/
import Lean

namespace AshMultiShotWitness

abbrev World := Bool
abbrev Capture := Bool → World → Option (Nat × World)

def answer (reply : Bool) : Nat := if reply then 1 else 2

def replayable : Capture := fun reply world ↦ some (answer reply, world)

def singleOwner : Capture := fun reply available ↦
  if available then some (answer reply, false) else none

def runReplies (capture : Capture) : List Bool → World → Option (List Nat × World)
  | [], world => some ([], world)
  | reply :: rest, world =>
      match capture reply world with
      | none => none
      | some (result, next) =>
          match runReplies capture rest next with
          | none => none
          | some (results, finalWorld) => some (result :: results, finalWorld)

/-- All finite sequential uses succeed, beginning with an available owner. -/
def ReplayWitness (capture : Capture) : Prop :=
  ∀ replies, ∃ results finalWorld, runReplies capture replies true = some (results, finalWorld)

theorem replayable_all (replies : List Bool) (world : World) :
    runReplies replayable replies world = some (replies.map answer, world) := by
  induction replies generalizing world with
  | nil => rfl
  | cons reply rest ih => simp [runReplies, replayable, ih]

theorem replayable_witness : ReplayWitness replayable := by
  intro replies
  exact ⟨replies.map answer, true, replayable_all replies true⟩

theorem two_branch_result :
    runReplies replayable [true, false] true = some ([1, 2], true) := by
  rfl

theorem one_use_succeeds :
    runReplies singleOwner [true] true = some ([1], false) := by
  rfl

theorem two_uses_consume_owner :
    runReplies singleOwner [true, false] true = none := by
  rfl

theorem single_owner_has_no_replay_witness : ¬ ReplayWitness singleOwner := by
  intro witness
  obtain ⟨results, finalWorld, execution⟩ := witness [true, false]
  simp [runReplies, singleOwner] at execution

theorem same_interface_different_support :
    ∃ good bad : Capture, ReplayWitness good ∧ ¬ ReplayWitness bad :=
  ⟨replayable, singleOwner, replayable_witness, single_owner_has_no_replay_witness⟩

#print axioms replayable_all
#print axioms replayable_witness
#print axioms two_branch_result
#print axioms one_use_succeeds
#print axioms two_uses_consume_owner
#print axioms single_owner_has_no_replay_witness
#print axioms same_interface_different_support
end AshMultiShotWitness

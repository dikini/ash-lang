import GenericMode
import MultiShotWitness

set_option autoImplicit false

/-!
An isolated, resource-free interpreter for the updated note's concrete example.
Replies are explicit actions. The saved immutable prefix value is supplied
once when forming `choiceCapture`; each branch reads that same value.
Close is pure, total, and world-preserving, but changes the control phase.
This is not Ash elaboration, deep-handler selection, cleanup semantics, or
a proof that the proposed `Choose<H>` mechanism implements this interpreter.
-/

namespace WorkedChoiceExample

open GenericMode AshMultiShotWitness

inductive Action where
  | replay (reply : Bool)
  | close | finish
  deriving DecidableEq, Repr

def project : Action → Event
  | .replay _ => .replay
  | .close => .close
  | .finish => .finish

def execute (capture : Capture) : List Action → Phase → World → Option (List Nat × World)
  | [], phase, world => if phase = .done then some ([], world) else none
  | .replay reply :: rest, phase, world =>
      if phase = .ready then
        match capture reply world with
        | none => none
        | some (result, after) =>
            match execute capture rest .ready after with
            | none => none
            | some (results, finalWorld) => some (result :: results, finalWorld)
      else none
  | .close :: rest, phase, world =>
      if phase = .ready then execute capture rest .closed world else none
  | .finish :: rest, phase, world =>
      if phase = .closed then execute capture rest .done world else none

def choiceCapture (savedValue : Nat) : Capture :=
  fun reply world ↦ some ((if reply then savedValue else savedValue + 1), world)

def actions : List Action := [.replay true, .replay false, .close, .finish]

def observedAnswer (program : List Action) : Option Nat :=
  (execute (choiceCapture 10) program .ready true).map fun result ↦ result.1.sum

theorem exact_opposite_reply_results :
    execute (choiceCapture 10) actions .ready true = some ([10, 11], true) := by rfl

theorem same_trace_checks_retained_policy :
    actions.map project = [.replay, .replay, .close, .finish] ∧
    GenericMode.Run .retained .ready (actions.map project) .done := by
  exact ⟨rfl, retained_replays_then_closes 2⟩

theorem worked_answer_is_twenty_one : observedAnswer actions = some 21 := by rfl

theorem missing_close_is_rejected :
    execute (choiceCapture 10) [.replay true, .replay false, .finish] .ready true = none := by rfl

theorem repeating_true_does_not_pass_the_example :
    observedAnswer [.replay true, .replay true, .close, .finish] = some 20 ∧
    observedAnswer [.replay true, .replay true, .close, .finish] ≠ some 21 := by decide

end WorkedChoiceExample

#print axioms WorkedChoiceExample.exact_opposite_reply_results
#print axioms WorkedChoiceExample.same_trace_checks_retained_policy
#print axioms WorkedChoiceExample.worked_answer_is_twenty_one
#print axioms WorkedChoiceExample.missing_close_is_rejected
#print axioms WorkedChoiceExample.repeating_true_does_not_pass_the_example

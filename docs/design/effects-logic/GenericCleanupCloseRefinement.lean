import GenericProductCompletion
import GenericCleanupMicrosteps

/-!
A completed one-owner microstep path supplies a possible atomic close contract.
The world retains the owner's key, capture, support and lifecycle phase. Each
microstep must satisfy an externally supplied observation predicate. The full
ordered observations, including requests and replies, are kept in the summary.

This establishes only a one-owner, completed-path adapter. It does not identify
Ash states, determine callback transitions or interpreter provenance, prove a
pending request receives a response, or show contextual equivalence between a
suspending computation and an atomic transition.
-/

namespace GenericCleanupCloseRefinement

open GenericCleanupMicrosteps

structure World (Key Capture Support Request : Type) where
  key : Key
  capture : Capture
  support : Support
  phase : Phase Request

/-- Admissibility applies to every recorded microstep observation separately. -/
inductive AdmittedSteps (allowed : Observation Request Effect → Prop) :
    Phase Request → List (Observation Request Effect) → Phase Request → Prop where
  | refl (phase) : AdmittedSteps allowed phase [] phase
  | cons (step : Step before event middle) (admitted : allowed event)
      (rest : AdmittedSteps allowed middle events after) :
      AdmittedSteps allowed before (event :: events) after

theorem admitted_steps_forget (path : AdmittedSteps allowed before trace after) :
    Steps before trace after := by
  induction path with
  | refl phase => exact .refl phase
  | cons step _ _ ih => exact .cons step ih

theorem admitted_steps_allowed (path : AdmittedSteps allowed before trace after) :
    ∀ event ∈ trace, allowed event := by
  induction path with
  | refl => simp
  | cons _ admitted _ ih =>
    intro event member
    rcases List.mem_cons.mp member with same | later
    · subst event; exact admitted
    · exact ih event later

theorem admitted_steps_split
    (allowed : Observation Request Effect → Prop)
    (history suffix : List (Observation Request Effect))
    (before after : Phase Request)
    (path : AdmittedSteps allowed before (history ++ suffix) after) :
    ∃ middle, AdmittedSteps allowed before history middle ∧
      AdmittedSteps allowed middle suffix after := by
  induction history generalizing before with
  | nil => exact ⟨before, .refl before, path⟩
  | cons event history ih =>
    cases path with
    | cons step admitted rest =>
      obtain ⟨middle, first, second⟩ := ih _ rest
      exact ⟨middle, .cons step admitted first, second⟩

/-- Atomic close summarizes a complete run of this exact owner. -/
def closeContract (Key Capture Support Request Effect : Type)
    (allowed : Observation Request Effect → Prop) :
    GenericProductCompletion.CloseContract Key Capture Support
      (World Key Capture Support Request) (Observation Request Effect) where
  run key capture support before trace after :=
    before.key = key ∧ before.capture = capture ∧ before.support = support ∧
    before.phase = .armed ∧ after = { before with phase := .done } ∧
    AdmittedSteps allowed before.phase trace after.phase
  discharged key capture support world :=
    world.key = key ∧ world.capture = capture ∧ world.support = support ∧
    world.phase = .done
  allowed := allowed
  runDischarges := by
    intro key capture support before trace after run
    obtain ⟨keyMatch, captureMatch, supportMatch, _, afterEq, _⟩ := run
    subst after
    exact ⟨keyMatch, captureMatch, supportMatch, rfl⟩
  runAllowed := by
    intro key capture support before trace after run event member
    exact admitted_steps_allowed run.2.2.2.2.2 event member

/-- A summarized path invokes and completes the action exactly once. -/
theorem close_run_accounting
    (allowed : Observation Request Effect → Prop)
    (key : Key) (capture : Capture) (support : Support)
    (before after : World Key Capture Support Request) (trace : List (Observation Request Effect))
    (run : (closeContract Key Capture Support Request Effect allowed).run
      key capture support before trace after) :
    startCount trace = 1 ∧ finishCount trace = 1 := by
  obtain ⟨_, _, _, armed, afterEq, path⟩ := run
  subst after
  have micro := admitted_steps_forget path
  rw [armed] at micro
  exact completed_once micro

/-- Every actual micro-prefix that has started but has not finished retains
    the required owner, even if it lies inside an atomic summary. -/
theorem close_prefix_required
    (allowed : Observation Request Effect → Prop)
    (path : AdmittedSteps allowed (.armed : Phase Request) history middle)
    (started : startCount history = 1) (unfinished : finishCount history = 0) :
    required middle :=
  started_unfinished_required (admitted_steps_forget path) started unfinished

theorem close_run_prefix_required
    (allowed : Observation Request Effect → Prop)
    (key : Key) (capture : Capture) (support : Support)
    (before after : World Key Capture Support Request)
    (history suffix : List (Observation Request Effect))
    (run : (closeContract Key Capture Support Request Effect allowed).run
      key capture support before (history ++ suffix) after)
    (started : startCount history = 1) (unfinished : finishCount history = 0) :
    ∃ middle, AdmittedSteps allowed (.armed : Phase Request) history middle ∧
      AdmittedSteps allowed middle suffix .done ∧ required middle := by
  obtain ⟨_, _, _, armed, afterEq, path⟩ := run
  subst after
  rw [armed] at path
  obtain ⟨middle, first, second⟩ := admitted_steps_split allowed history suffix .armed .done path
  exact ⟨middle, first, second, close_prefix_required allowed first started unfinished⟩

def sampleBefore : World Nat Nat Nat Nat := ⟨1, 2, 3, .armed⟩
def sampleAfter : World Nat Nat Nat Nat := ⟨1, 2, 3, .done⟩

/-- A nonempty effect and a request/reply remain in the completed summary. -/
example : (closeContract Nat Nat Nat Nat Nat (fun _ => True)).run 1 2 3
    sampleBefore [.start, .effect 5, .request 7, .reply 7, .finish] sampleAfter := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply AdmittedSteps.cons Step.start trivial
  apply AdmittedSteps.cons (Step.effect 5) trivial
  apply AdmittedSteps.cons (Step.request 7) trivial
  apply AdmittedSteps.cons (Step.reply 7) trivial
  exact AdmittedSteps.cons Step.finish trivial (AdmittedSteps.refl _)

end GenericCleanupCloseRefinement

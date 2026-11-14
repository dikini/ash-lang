import Lean

/-!
A generic cleanup-owner microstep experiment for DN-0064.

This model separates emitted effects from outward request/reply labels. It
represents only one action owner; callback evaluation and the surrounding
close are parameters abstracted away. Its suspended state records a request
identity and the requirement to resume this owner. A completed run can be
summarized atomically only relative to the entire recorded observation trace;
this is not a simulation of Ash or evidence that arbitrary cleanup terminates.
-/

namespace GenericCleanupMicrosteps

inductive Phase (Request : Type) where
  | armed
  | running
  | suspended (request : Request)
  | done
  deriving DecidableEq, Repr

inductive Observation (Request Effect : Type) where
  | start
  | effect (event : Effect)
  | request (request : Request)
  | reply (request : Request)
  | finish
  deriving DecidableEq, Repr

inductive Step : Phase Request → Observation Request Effect → Phase Request → Prop where
  | start : Step .armed .start .running
  | effect (event : Effect) : Step .running (.effect event) .running
  | request (request : Request) : Step .running (.request request) (.suspended request)
  | reply (request : Request) : Step (.suspended request) (.reply request) .running
  | finish : Step .running .finish .done

inductive Steps : Phase Request → List (Observation Request Effect) → Phase Request → Prop where
  | refl (phase) : Steps phase [] phase
  | cons (first : Step before event middle) (rest : Steps middle events after) :
      Steps before (event :: events) after

def starts : Phase Request → Nat
  | .armed => 0
  | _ => 1

def finishes : Phase Request → Nat
  | .done => 1
  | _ => 0

def startCount : List (Observation Request Effect) → Nat
  | [] => 0
  | .start :: rest => 1 + startCount rest
  | _ :: rest => startCount rest

def finishCount : List (Observation Request Effect) → Nat
  | [] => 0
  | .finish :: rest => 1 + finishCount rest
  | _ :: rest => finishCount rest

/-- An action starts once at most, including across suspension and reply. -/
theorem start_accounting (steps : Steps before trace after) :
    starts before + startCount trace = starts after := by
  induction steps with
  | refl phase => simp [startCount]
  | cons first rest ih =>
    cases first <;> simp_all [starts, startCount]

/-- A completed action cannot finish a second time. -/
theorem finish_accounting (steps : Steps before trace after) :
    finishes before + finishCount trace = finishes after := by
  induction steps with
  | refl phase => simp [finishCount]
  | cons first rest ih =>
    cases first <;> simp_all [finishes, finishCount]

theorem completed_once (steps : Steps (.armed : Phase Request) trace .done) :
    startCount trace = 1 ∧ finishCount trace = 1 := by
  constructor
  · simpa [starts] using start_accounting steps
  · simpa [finishes] using finish_accounting steps

/-- Every prefix before the finish still owns required completion. -/
def required : Phase Request → Prop
  | .running | .suspended _ => True
  | _ => False

theorem started_unfinished_required (steps : Steps (.armed : Phase Request) trace phase)
    (started : startCount trace = 1) (unfinished : finishCount trace = 0) :
    required phase := by
  have hs := start_accounting steps
  have hf := finish_accounting steps
  cases phase <;> simp_all [starts, finishes, required]

/-- Reply can resume only the identity recorded by the outstanding request. -/
theorem suspended_only_reply (step : Step (.suspended r : Phase Request) event after) :
    event = .reply r ∧ after = .running := by
  cases step
  exact ⟨rfl, rfl⟩

/-- A completed micro-run, with all its ordered labels retained, supplies a
    candidate atomic summary. This definition assumes the run exists. -/
def Summary (trace : List (Observation Request Effect)) : Prop :=
  Steps (.armed : Phase Request) trace .done

def effectsOnly : List (Observation Request Effect) → List Effect
  | [] => []
  | .effect event :: rest => event :: effectsOnly rest
  | _ :: rest => effectsOnly rest

example : Summary ([.start, .effect 5, .request 7, .reply 7, .effect 9, .finish] :
    List (Observation Nat Nat)) := by
  apply Steps.cons Step.start
  apply Steps.cons (Step.effect 5)
  apply Steps.cons (Step.request 7)
  apply Steps.cons (Step.reply 7)
  apply Steps.cons (Step.effect 9)
  exact Steps.cons Step.finish (Steps.refl _)

/-- A request can suspend without a matching reply or a completed summary. -/
example : Steps (.armed : Phase Nat) ([.start, .request 7] : List (Observation Nat Nat))
    (.suspended 7) ∧ required (.suspended 7 : Phase Nat) := by
  constructor
  · exact Steps.cons Step.start (Steps.cons (Step.request 7) (Steps.refl _))
  · trivial

/-- An effects-only summary cannot reconstruct whether an outward request ran. -/
theorem effects_projection_loses_requests :
    ∃ first second : List (Observation Nat Nat),
      Summary first ∧ Summary second ∧ first ≠ second ∧
      effectsOnly first = effectsOnly second := by
  refine ⟨[.start, .effect 5, .finish],
    [.start, .effect 5, .request 7, .reply 7, .finish], ?_, ?_, ?_, ?_⟩
  · exact Steps.cons Step.start (Steps.cons (Step.effect 5)
      (Steps.cons Step.finish (Steps.refl _)))
  · exact Steps.cons Step.start (Steps.cons (Step.effect 5)
      (Steps.cons (Step.request 7) (Steps.cons (Step.reply 7)
      (Steps.cons Step.finish (Steps.refl _)))))
  · decide
  · rfl

end GenericCleanupMicrosteps

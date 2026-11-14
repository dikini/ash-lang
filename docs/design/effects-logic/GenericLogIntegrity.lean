import GenericEffectTrace

/-!
Trace completeness for the positioned action model. The action relation
emits actual events independently of a supplied request/event log. A local
recording contract provides a log, proves that its projection is exactly the
action output, and validates each entry at the action's context. This proves
composition of those premises over a run; it does not derive the contract,
request provenance, Ash interpreter selection, or a language simulation.
-/

namespace GenericLogIntegrity

open GenericEffectTrace

variable {Owner World Request Event Effect Context : Type}

/-- Recordings relate an independently emitted action trace to a log. -/
structure Contract
    (step : Context → Owner → World → World → List Event → Prop)
    (context : List Owner → Context)
    (record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop)
    (interpret : Context → World → World → Request → List Event → Prop)
    (effect : Event → Effect) (row : Effect → Prop) : Prop where
  available : ∀ owner owners before after actual,
    step (context (owner :: owners)) owner before after actual →
    ∃ log, record (context (owner :: owners)) owner before after actual log
  exact : ∀ owner owners before after actual log,
    step (context (owner :: owners)) owner before after actual →
    record (context (owner :: owners)) owner before after actual log →
    eventsOf log = actual
  entries : ∀ owner owners before after actual log,
    step (context (owner :: owners)) owner before after actual →
    record (context (owner :: owners)) owner before after actual log →
    ∀ entry ∈ log,
      interpret (context (owner :: owners)) before after entry.1 entry.2 ∧
      ∀ event ∈ entry.2, row (effect event)

/-- A log step retains its underlying actual action and its recording proof. -/
def LoggedStep
    (step : Context → Owner → World → World → List Event → Prop)
    (record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop)
    (context : Context) (owner : Owner) (before after : World)
    (log : List (Request × List Event)) : Prop :=
  ∃ actual, step context owner before after actual ∧ record context owner before after actual log

/-- A paired run keeps actual and logged actions at the same positions and worlds. -/
inductive PairedRun
    (step : Context → Owner → World → World → List Event → Prop)
    (context : List Owner → Context)
    (record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop) :
    List Owner → World → World → List Event → List (Request × List Event) → Prop where
  | nil (world : World) : PairedRun step context record [] world world [] []
  | cons {owner owners before middle after actual remaining log later}
      (action : step (context (owner :: owners)) owner before middle actual)
      (logging : record (context (owner :: owners)) owner before middle actual log)
      (tail : PairedRun step context record owners middle after remaining later) :
      PairedRun step context record (owner :: owners) before after
        (actual ++ remaining) (log ++ later)

/-- Availability supplies recordings for each action in the given actual run. -/
theorem pair_run
    {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context}
    {record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop}
    (contract : Contract step context record interpret effect row)
    {owners : List Owner} {before after : World} {actual : List Event}
    (run : GenericActionSchedule.Run step context owners before after actual) :
    ∃ log, PairedRun step context record owners before after actual log := by
  induction run with
  | nil world => exact ⟨[], .nil world⟩
  | @cons owner owners before middle after actual remaining action tail ih =>
      obtain ⟨log, logging⟩ := contract.available owner owners before middle actual action
      obtain ⟨later, tailLog⟩ := ih
      exact ⟨log ++ later, .cons action logging tailLog⟩

/-- Projecting a paired run to logs produces the positioned action run used by the row theorem. -/
theorem paired_log_run
    {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context}
    {record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop}
    {owners : List Owner} {before after : World} {actual : List Event}
    {log : List (Request × List Event)}
    (run : PairedRun step context record owners before after actual log) :
    GenericActionSchedule.Run (LoggedStep step record) context owners before after log := by
  induction run with
  | nil world => exact .nil world
  | cons action logging tail ih => exact .cons ⟨_, action, logging⟩ ih

/-- Local exactness preserves both event identity and order over the entire run. -/
theorem paired_exact
    {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context}
    {record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop}
    (contract : Contract step context record interpret effect row)
    {owners : List Owner} {before after : World} {actual : List Event}
    {log : List (Request × List Event)}
    (run : PairedRun step context record owners before after actual log) :
    eventsOf log = actual := by
  induction run with
  | nil => rfl
  | @cons owner owners before middle after actual remaining log later action logging tail ih =>
      simp only [eventsOf, List.flatMap_append]
      have headExact := contract.exact owner owners before middle actual log action logging
      simp only [eventsOf] at headExact ih
      rw [headExact, ih]

/-- Recorded entries satisfy the pre-existing position-indexed trace contract. -/
theorem logged_faithful
    {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context}
    {record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop}
    (contract : Contract step context record interpret effect row) :
    LocalLogAdmissible (LoggedStep step record) context interpret effect row := by
  intro owner owners before after log action entry member
  obtain ⟨actual, original, logging⟩ := action
  exact contract.entries owner owners before after actual log original logging entry member

/-- The same actual run has an exact ordered log and a row-bounded actual trace. -/
theorem account_actual_run
    {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context}
    {record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop}
    (contract : Contract step context record interpret effect row)
    {owners : List Owner} {before after : World} {actual : List Event}
    (run : GenericActionSchedule.Run step context owners before after actual) :
    ∃ log, PairedRun step context record owners before after actual log ∧
      eventsOf log = actual ∧ ∀ event ∈ actual, row (effect event) := by
  obtain ⟨log, paired⟩ := pair_run contract run
  have exactLog := paired_exact contract paired
  have bound := logged_run_bound (logged_faithful contract) (paired_log_run paired)
  exact ⟨log, paired, exactLog, by simpa only [exactLog] using bound⟩

/-- Staged construction, lifecycle, complete logging and the row apply to one actual run. -/
theorem complete_staged_actual
    {step : Context → Owner → World → World → List Event → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {stage : List Owner → World → Prop} {outside : World → Prop}
    {record : Context → Owner → World → World → List Event → List (Request × List Event) → Prop}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop} {live : World → Owner → Prop}
    (laws : GenericActionSchedule.StageLaws step ready context stage outside (fun _ ↦ True))
    (lifecycle : GenericActionSchedule.LocalLifecycle step live)
    (contract : Contract step context record interpret effect row)
    (owners : List Owner) (world : World) (framed : outside world) (prepared : stage owners world) :
    ∃ after actual log, GenericActionSchedule.Run step context owners world after actual ∧
      PairedRun step context record owners world after actual log ∧
      eventsOf log = actual ∧ outside after ∧ stage [] after ∧
      (∀ event ∈ actual, row (effect event)) ∧
      (∀ owner, live after owner ↔ live world owner ∧ owner ∉ owners) := by
  obtain ⟨after, actual, run, frame, finalStage, _, finalLife⟩ :=
    GenericActionSchedule.complete_staged_with_lifecycle laws lifecycle owners world framed prepared
  obtain ⟨log, paired, exactLog, bound⟩ := account_actual_run contract run
  exact ⟨after, actual, log, run, paired, exactLog, frame, finalStage, bound, finalLife⟩

/-- An empty recording cannot account for a nonempty independently emitted trace. -/
theorem empty_log_rejected {actual : List Event} (nonempty : actual ≠ []) :
    eventsOf ([] : List (Request × List Event)) ≠ actual := by
  simpa [eventsOf] using Ne.symm nonempty

end GenericLogIntegrity

namespace GenericLogIntegrityExample

open GenericEffectTrace GenericLogIntegrity

/-- This recording rule checks trace equality, but says nothing about request provenance. -/
def record (actual : List Nat) (log : List (Nat × List Nat)) : Prop := eventsOf log = actual

theorem recorded : record [7] [(0, [7])] := rfl

theorem omitted_rejected : ¬ record [7] [] := by
  simp [record, eventsOf]

/-- Equal projection alone does not prove that the logged request actually occurred. -/
theorem fabricated_request_also_projects : record [7] [(99, [7])] := rfl

/-- Event equality cannot detect that a zero-output request was omitted. -/
theorem silent_request_omission_is_invisible :
    record [] [] ∧ record [] [(3, [])] ∧ ([] : List (Nat × List Nat)) ≠ [(3, [])] := by
  simp [record, eventsOf]

/-- This action emits its event independently of any request/event recording. -/
inductive Tick : Unit → Unit → Nat → Nat → List Nat → Prop where
  | tick : Tick () () 0 1 [7]

def tickContext (_ : List Unit) : Unit := ()

def tickRecord (_ : Unit) (_ : Unit) (_before _after : Nat)
    (actual : List Nat) (log : List (Nat × List Nat)) : Prop :=
  eventsOf log = actual ∧ log = [(0, [7])]

def tickInterpret (_ : Unit) (_before _after request : Nat) (output : List Nat) : Prop :=
  request = 0 ∧ output = [7]

theorem tickContract : Contract Tick tickContext tickRecord tickInterpret id (fun event ↦ event = 7) where
  available := by
    intro owner owners before after actual action
    cases action
    exact ⟨[(0, [7])], rfl, rfl⟩
  exact := by
    intro owner owners before after actual log action logging
    exact logging.1
  entries := by
    intro owner owners before after actual log action logging entry member
    rw [logging.2] at member
    simp only [List.mem_singleton] at member
    subst entry
    simp [tickInterpret]

theorem tickRun : GenericActionSchedule.Run Tick tickContext [()] 0 1 [7] := by
  have action : Tick (tickContext [()]) () 0 1 [7] := .tick
  exact .cons action (.nil 1)

/-- One concrete actual run has a complete log and the proved output bound. -/
theorem tickAccounted :
    ∃ log, PairedRun Tick tickContext tickRecord [()] 0 1 [7] log ∧
      eventsOf log = [7] ∧ ∀ event ∈ [7], event = 7 :=
  account_actual_run tickContract tickRun

end GenericLogIntegrityExample

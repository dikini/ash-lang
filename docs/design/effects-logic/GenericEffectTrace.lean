import GenericActions

/-!
Ordered trace accounting for supplied successful component actions.

The interpreter relation is an explicit contract about a request at an action's
actual position and enclosing before/after worlds. It must account for all
effects of executing that request, including transitive handler effects. This
file does not construct that relation from Ash execution, prove action-time
availability, model state changes *inside* a component action, or establish
Ash's provenance-sensitive cleanup-context check.
-/

namespace GenericEffectTrace

variable {Owner World Request Event Effect Context : Type}

/-- A supplied log pairs each recorded request with recorded emitted events. -/
def eventsOf (log : List (Request × List Event)) : List Event :=
  log.flatMap Prod.snd

/-- Per-entry validity does not prove that a supplied log is complete. -/
def LocalLogAdmissible
    (step : Context → Owner → World → World → List (Request × List Event) → Prop)
    (context : List Owner → Context)
    (interpret : Context → World → World → Request → List Event → Prop)
    (effect : Event → Effect) (row : Effect → Prop) : Prop :=
  ∀ owner owners before after log,
    step (context (owner :: owners)) owner before after log →
    ∀ entry ∈ log,
      interpret (context (owner :: owners)) before after entry.1 entry.2 ∧
      ∀ event ∈ entry.2, row (effect event)

/-- Per-entry checking is vacuous for an action relation that only records empty logs. -/
theorem empty_logs_always_admissible
    (step : Context → Owner → World → World → List (Request × List Event) → Prop)
    (context : List Owner → Context)
    (interpret : Context → World → World → Request → List Event → Prop)
    (effect : Event → Effect) (row : Effect → Prop)
    (onlyEmpty : ∀ ctx owner before after log,
      step ctx owner before after log → log = []) :
    LocalLogAdmissible step context interpret effect row := by
  intro owner owners before after log action entry member
  have empty := onlyEmpty (context (owner :: owners)) owner before after log action
  subst log
  simp at member

/-- Every event listed in this run's log satisfies the supplied row predicate. -/
theorem logged_run_bound
    {step : Context → Owner → World → World → List (Request × List Event) → Prop}
    {context : List Owner → Context}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop}
    (admissible : LocalLogAdmissible step context interpret effect row)
    {owners : List Owner} {before after : World} {log : List (Request × List Event)}
    (run : GenericActionSchedule.Run step context owners before after log) :
    ∀ event ∈ eventsOf log, row (effect event) := by
  induction run with
  | nil => simp [eventsOf]
  | @cons owner owners before middle after first rest head tail ih =>
      intro event member
      simp only [eventsOf, List.flatMap_append, List.mem_append] at member
      rcases member with inFirst | inRest
      · obtain ⟨entry, inLog, inEvents⟩ := List.mem_flatMap.mp inFirst
        exact (admissible owner owners before middle first head entry inLog).2 event inEvents
      · exact ih event inRest

/-- Staged progress, lifecycle and event accounting concern one and the same run. -/
theorem complete_staged_logged
    {step : Context → Owner → World → World → List (Request × List Event) → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {stage : List Owner → World → Prop} {outside : World → Prop}
    {interpret : Context → World → World → Request → List Event → Prop}
    {effect : Event → Effect} {row : Effect → Prop} {live : World → Owner → Prop}
    (laws : GenericActionSchedule.StageLaws step ready context stage outside (fun _ ↦ True))
    (lifecycle : GenericActionSchedule.LocalLifecycle step live)
    (admissible : LocalLogAdmissible step context interpret effect row)
    (owners : List Owner) (world : World) (framed : outside world) (prepared : stage owners world) :
    ∃ after log, GenericActionSchedule.Run step context owners world after log ∧
      outside after ∧ stage [] after ∧
      (∀ event ∈ eventsOf log, row (effect event)) ∧
      (∀ owner, live after owner ↔ live world owner ∧ owner ∉ owners) := by
  obtain ⟨after, log, run, frame, finalStage, _, finalLife⟩ :=
    GenericActionSchedule.complete_staged_with_lifecycle laws lifecycle owners world framed prepared
  exact ⟨after, log, run, frame, finalStage, logged_run_bound admissible run, finalLife⟩

end GenericEffectTrace

namespace GenericEffectTraceExample

open GenericEffectTrace

/-- The same request emits different events at two supplied action contexts. -/
inductive Step : Bool → Bool → Nat → Nat → List (Nat × List Nat) → Prop where
  | first : Step true false 0 1 [(0, [10])]
  | second : Step false true 1 2 [(0, [20])]

def context (owners : List Bool) : Bool := owners == [false, true]

def interpret (context : Bool) (_before _after request : Nat) (events : List Nat) : Prop :=
  request = 0 ∧ events = if context then [10] else [20]

def row (event : Nat) : Prop := event = 10 ∨ event = 20

theorem admissible : LocalLogAdmissible Step context interpret id row := by
  intro owner owners before after log action entry member
  generalize eqn : context (owner :: owners) = ctx at action ⊢
  cases action <;> simp_all [interpret, row]

theorem run : GenericActionSchedule.Run Step context [false, true] 0 2
    [(0, [10]), (0, [20])] := by
  have firstAction : Step (context [false, true]) false 0 1 [(0, [10])] := .first
  have secondAction : Step (context [true]) true 1 2 [(0, [20])] := .second
  exact .cons firstAction (.cons secondAction (.nil 2))

theorem row_bound : ∀ event ∈ eventsOf [(0, [10]), (0, [20])], row event :=
  logged_run_bound admissible run

/-- A row allowing only the first position's event does not bound the second. -/
theorem first_position_bound_insufficient :
    ¬ (∀ event ∈ eventsOf [(0, [10]), (0, [20])], event = 10) := by
  simp [eventsOf]

end GenericEffectTraceExample

import Lean

/-!
Generic component-close composition for the bounded witness calculus.

The single-action relation is supplied by a component semantics, not derived
here. Its lifecycle and event laws below are explicit hypotheses. The model
does not represent Ash terms, authority, references, handlers, or failure.
-/

namespace GenericActions

variable {Owner World Event : Type}

/-- The action list is the actual owner traversal, including event order. -/
inductive Run (step : Owner → World → World → List Event → Prop) :
    List Owner → World → World → List Event → Prop where
  | nil (world : World) : Run step [] world world []
  | cons {owner owners before middle after first rest}
      (head : step owner before middle first)
      (tail : Run step owners middle after rest) :
      Run step (owner :: owners) before after (first ++ rest)

/-- Each action makes its subject non-live and preserves other liveness. -/
def LocalLifecycle (step : Owner → World → World → List Event → Prop)
    (live : World → Owner → Prop) : Prop :=
  ∀ owner before after events, step owner before after events →
    ∀ candidate, live after candidate ↔ live before candidate ∧ candidate ≠ owner

/-- Final liveness is initial liveness with the scheduled identities removed. -/
theorem run_lifecycle {step : Owner → World → World → List Event → Prop}
    {live : World → Owner → Prop} (localLaw : LocalLifecycle step live)
    {owners : List Owner} {before after : World} {events : List Event}
    (run : Run step owners before after events) (candidate : Owner) :
    live after candidate ↔ live before candidate ∧ candidate ∉ owners := by
  induction run with
  | nil => simp
  | @cons owner owners before middle after first rest head tail ih =>
      rw [ih, localLaw owner before middle first head candidate]
      simp only [List.mem_cons, not_or, and_assoc]

theorem run_preserves_unscheduled {step : Owner → World → World → List Event → Prop}
    {live : World → Owner → Prop} (localLaw : LocalLifecycle step live)
    {owners : List Owner} {before after : World} {events : List Event}
    (run : Run step owners before after events) {candidate : Owner}
    (outside : candidate ∉ owners) : live after candidate ↔ live before candidate := by
  rw [run_lifecycle localLaw run candidate]
  simp [outside]

theorem run_closes_scheduled {step : Owner → World → World → List Event → Prop}
    {live : World → Owner → Prop} (localLaw : LocalLifecycle step live)
    {owners : List Owner} {before after : World} {events : List Event}
    (run : Run step owners before after events) {candidate : Owner}
    (inside : candidate ∈ owners) : ¬ live after candidate := by
  intro alive
  exact (run_lifecycle localLaw run candidate).mp alive |>.2 inside

/-- Component events must be admitted at each actual action. -/
def LocalEvents (step : Owner → World → World → List Event → Prop)
    (allowed : Event → Prop) : Prop :=
  ∀ owner before after events, step owner before after events →
    ∀ event ∈ events, allowed event

theorem run_events {step : Owner → World → World → List Event → Prop}
    {allowed : Event → Prop} (localLaw : LocalEvents step allowed)
    {owners : List Owner} {before after : World} {events : List Event}
    (run : Run step owners before after events) : ∀ event ∈ events, allowed event := by
  induction run with
  | nil => simp
  | @cons owner owners before middle after first rest head tail ih =>
      intro event member
      rcases List.mem_append.mp member with inFirst | inRest
      · exact localLaw owner before middle first head event inFirst
      · exact ih event inRest

end GenericActions

namespace GenericActionSchedule

variable {Owner World Event Context : Type}

/-- `context remaining` is supplied for the actual owner position. -/
inductive Run (step : Context → Owner → World → World → List Event → Prop)
    (context : List Owner → Context) : List Owner → World → World → List Event → Prop where
  | nil (world : World) : Run step context [] world world []
  | cons {owner owners before middle after first rest}
      (head : step (context (owner :: owners)) owner before middle first)
      (tail : Run step context owners middle after rest) :
      Run step context (owner :: owners) before after (first ++ rest)

/-- Forgetting the position preserves exactly the same actions, worlds and events. -/
theorem erase_context {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context} {owners : List Owner} {before after : World}
    {events : List Event} (run : Run step context owners before after events) :
    GenericActions.Run (fun owner first last trace ↦ ∃ ctx, step ctx owner first last trace)
      owners before after events := by
  induction run with
  | nil world => exact .nil world
  | @cons owner owners before middle after first rest head tail ih =>
      exact .cons ⟨context (owner :: owners), head⟩ ih

/-- Each future action is ready at the context belonging to its own suffix. -/
def AllReady (ready : Context → Owner → World → Prop) (context : List Owner → Context)
    (owners : List Owner) (world : World) : Prop :=
  ∀ pre owner suffix, owners = pre ++ owner :: suffix →
    ready (context (owner :: suffix)) owner world

/-- Each condition is a local obligation on a component action. -/
structure Laws (step : Context → Owner → World → World → List Event → Prop)
    (ready : Context → Owner → World → Prop) (context : List Owner → Context)
    (outside : World → Prop) (allowed : Event → Prop) : Prop where
  progress : ∀ owner owners world, outside world →
    ready (context (owner :: owners)) owner world →
    ∃ after events, step (context (owner :: owners)) owner world after events
  frame : ∀ owner owners before after events, outside before →
    step (context (owner :: owners)) owner before after events → outside after
  rely : ∀ owner owners before after events future suffix,
    step (context (owner :: owners)) owner before after events →
    future ∈ owners → future ≠ owner →
    ready (context (future :: suffix)) future before →
    ready (context (future :: suffix)) future after
  effects : ∀ owner owners before after events,
    step (context (owner :: owners)) owner before after events →
    ∀ event ∈ events, allowed event

/-- Local progress, pairwise rely, and framing produce one complete finite run. -/
theorem complete {step : Context → Owner → World → World → List Event → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {outside : World → Prop} {allowed : Event → Prop}
    (laws : Laws step ready context outside allowed) (owners : List Owner) (world : World)
    (nodup : owners.Nodup) (framed : outside world) (prepared : AllReady ready context owners world) :
    ∃ after events, Run step context owners world after events ∧ outside after ∧
      ∀ event ∈ events, allowed event := by
  induction owners generalizing world with
  | nil =>
      exact ⟨world, [], .nil world, framed, by simp⟩
  | cons owner owners ih =>
      have nd := List.nodup_cons.mp nodup
      have headReady : ready (context (owner :: owners)) owner world := by
        exact prepared [] owner owners rfl
      obtain ⟨middle, first, head⟩ := laws.progress owner owners world framed headReady
      have framedMiddle : outside middle := laws.frame owner owners world middle first framed head
      have tailReady : AllReady ready context owners middle := by
        intro pre future suffix decomp
        have inTail : future ∈ owners := by
          rw [decomp]
          simp
        have distinct : future ≠ owner := by
          intro eq
          subst future
          exact nd.1 inTail
        have beforeReady : ready (context (future :: suffix)) future world := by
          apply prepared (owner :: pre) future suffix
          simp only [List.cons_append, List.cons.injEq, true_and]
          exact decomp
        exact laws.rely owner owners world middle first future suffix head inTail distinct beforeReady
      obtain ⟨after, rest, tail, finalFrame, tailEffects⟩ := ih middle nd.2 framedMiddle tailReady
      refine ⟨after, first ++ rest, .cons head tail, finalFrame, ?_⟩
      intro event member
      rcases List.mem_append.mp member with inFirst | inRest
      · exact laws.effects owner owners world middle first head event inFirst
      · exact tailEffects event inRest

/-- A position-indexed action has the stated local lifecycle effect. -/
def LocalLifecycle (step : Context → Owner → World → World → List Event → Prop)
    (live : World → Owner → Prop) : Prop :=
  ∀ context owner before after events, step context owner before after events →
    ∀ candidate, live after candidate ↔ live before candidate ∧ candidate ≠ owner

theorem run_lifecycle {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context} {live : World → Owner → Prop}
    (localLaw : LocalLifecycle step live) {owners : List Owner}
    {before after : World} {events : List Event}
    (run : Run step context owners before after events) (candidate : Owner) :
    live after candidate ↔ live before candidate ∧ candidate ∉ owners := by
  have erasedLaw : GenericActions.LocalLifecycle
      (fun owner first last trace ↦ ∃ ctx, step ctx owner first last trace) live := by
    intro owner first last trace action subject
    obtain ⟨ctx, action⟩ := action
    exact localLaw ctx owner first last trace action subject
  exact GenericActions.run_lifecycle erasedLaw (erase_context run) candidate

/-- A run annotated with each action subject's liveness before and after its action. -/
inductive RunLive (step : Context → Owner → World → World → List Event → Prop)
    (context : List Owner → Context) (live : World → Owner → Prop) :
    List Owner → World → World → List Event → Prop where
  | nil (world : World) : RunLive step context live [] world world []
  | cons {owner owners before middle after first rest}
      (beforeLive : live before owner) (afterDead : ¬ live middle owner)
      (head : step (context (owner :: owners)) owner before middle first)
      (tail : RunLive step context live owners middle after rest) :
      RunLive step context live (owner :: owners) before after (first ++ rest)

/-- A duplicate-free initially-live schedule starts each subject live. -/
theorem run_live {step : Context → Owner → World → World → List Event → Prop}
    {context : List Owner → Context} {live : World → Owner → Prop}
    (localLaw : LocalLifecycle step live) {owners : List Owner}
    {before after : World} {events : List Event}
    (run : Run step context owners before after events) (nodup : owners.Nodup)
    (initialLive : ∀ owner ∈ owners, live before owner) :
    RunLive step context live owners before after events := by
  induction run with
  | nil world => exact .nil world
  | @cons owner owners before middle after first rest head tail ih =>
      have nd := List.nodup_cons.mp nodup
      have subjectLive : live before owner := initialLive owner (by simp)
      have subjectDead : ¬ live middle owner := by
        intro liveAfter
        exact ((localLaw (context (owner :: owners)) owner before middle first head owner).mp
          liveAfter).2 rfl
      have tailLive : ∀ candidate ∈ owners, live middle candidate := by
        intro candidate member
        have different : candidate ≠ owner := by
          intro same
          subst candidate
          exact nd.1 member
        have liveBefore : live before candidate := initialLive candidate (by simp [member])
        exact (localLaw (context (owner :: owners)) owner before middle first head candidate).mpr
          ⟨liveBefore, different⟩
      exact .cons subjectLive subjectDead head (ih nd.2 tailLive)

/-- The same completed run also satisfies the final-liveness equation. -/
theorem complete_with_lifecycle
    {step : Context → Owner → World → World → List Event → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {outside : World → Prop} {allowed : Event → Prop} {live : World → Owner → Prop}
    (laws : Laws step ready context outside allowed) (localLaw : LocalLifecycle step live)
    (owners : List Owner) (world : World) (nodup : owners.Nodup)
    (framed : outside world) (prepared : AllReady ready context owners world) :
    ∃ after events, Run step context owners world after events ∧ outside after ∧
      (∀ event ∈ events, allowed event) ∧
      (∀ candidate, live after candidate ↔ live world candidate ∧ candidate ∉ owners) := by
  obtain ⟨after, events, run, frame, effects⟩ := complete laws owners world nodup framed prepared
  exact ⟨after, events, run, frame, effects, run_lifecycle localLaw run⟩

/-- The constructed run also starts each scheduled subject live under these extra premises. -/
theorem complete_with_live_subjects
    {step : Context → Owner → World → World → List Event → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {outside : World → Prop} {allowed : Event → Prop} {live : World → Owner → Prop}
    (laws : Laws step ready context outside allowed) (localLaw : LocalLifecycle step live)
    (owners : List Owner) (world : World) (nodup : owners.Nodup)
    (framed : outside world) (prepared : AllReady ready context owners world)
    (initialLive : ∀ owner ∈ owners, live world owner) :
    ∃ after events, RunLive step context live owners world after events ∧ outside after ∧
      (∀ event ∈ events, allowed event) ∧
      (∀ candidate, live after candidate ↔ live world candidate ∧ candidate ∉ owners) := by
  obtain ⟨after, events, run, frame, effects⟩ := complete laws owners world nodup framed prepared
  exact ⟨after, events, run_live localLaw run nodup initialLive, frame, effects,
    run_lifecycle localLaw run⟩

/-- A staged invariant allows an earlier action to enable a later action. -/
structure StageLaws (step : Context → Owner → World → World → List Event → Prop)
    (ready : Context → Owner → World → Prop) (context : List Owner → Context)
    (stage : List Owner → World → Prop) (outside : World → Prop) (allowed : Event → Prop) :
    Prop where
  head : ∀ owner owners world, stage (owner :: owners) world →
    ready (context (owner :: owners)) owner world
  progress : ∀ owner owners world, outside world →
    ready (context (owner :: owners)) owner world →
    ∃ after events, step (context (owner :: owners)) owner world after events
  advance : ∀ owner owners before after events, stage (owner :: owners) before →
    step (context (owner :: owners)) owner before after events → stage owners after
  frame : ∀ owner owners before after events, outside before →
    step (context (owner :: owners)) owner before after events → outside after
  effects : ∀ owner owners before after events,
    step (context (owner :: owners)) owner before after events →
    ∀ event ∈ events, allowed event

/-- The stage proof is local to each action, including its actual context. -/
theorem complete_staged {step : Context → Owner → World → World → List Event → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {stage : List Owner → World → Prop} {outside : World → Prop} {allowed : Event → Prop}
    (laws : StageLaws step ready context stage outside allowed) (owners : List Owner)
    (world : World) (framed : outside world) (prepared : stage owners world) :
    ∃ after events, Run step context owners world after events ∧ outside after ∧
      stage [] after ∧ ∀ event ∈ events, allowed event := by
  induction owners generalizing world with
  | nil => exact ⟨world, [], .nil world, framed, prepared, by simp⟩
  | cons owner owners ih =>
      have headReady := laws.head owner owners world prepared
      obtain ⟨middle, first, head⟩ := laws.progress owner owners world framed headReady
      have middleFrame := laws.frame owner owners world middle first framed head
      have middleStage := laws.advance owner owners world middle first prepared head
      obtain ⟨after, rest, tail, finalFrame, finalStage, tailEffects⟩ :=
        ih middle middleFrame middleStage
      refine ⟨after, first ++ rest, .cons head tail, finalFrame, finalStage, ?_⟩
      intro event member
      rcases List.mem_append.mp member with inFirst | inRest
      · exact laws.effects owner owners world middle first head event inFirst
      · exact tailEffects event inRest

theorem complete_staged_with_lifecycle
    {step : Context → Owner → World → World → List Event → Prop}
    {ready : Context → Owner → World → Prop} {context : List Owner → Context}
    {stage : List Owner → World → Prop} {outside : World → Prop} {allowed : Event → Prop}
    {live : World → Owner → Prop}
    (laws : StageLaws step ready context stage outside allowed) (localLaw : LocalLifecycle step live)
    (owners : List Owner) (world : World) (framed : outside world) (prepared : stage owners world) :
    ∃ after events, Run step context owners world after events ∧ outside after ∧ stage [] after ∧
      (∀ event ∈ events, allowed event) ∧
      (∀ candidate, live after candidate ↔ live world candidate ∧ candidate ∉ owners) := by
  obtain ⟨after, events, run, frame, finalStage, effects⟩ :=
    complete_staged laws owners world framed prepared
  exact ⟨after, events, run, frame, finalStage, effects, run_lifecycle localLaw run⟩

end GenericActionSchedule

namespace GenericActionEnablementExample

open GenericActionSchedule

/-- The first action changes the state so that the second becomes ready. -/
inductive Step : Unit → Bool → Nat → Nat → List Nat → Prop where
  | enable : Step () false 0 1 [0]
  | finish : Step () true 1 2 [1]

def ready (_ : Unit) (owner : Bool) (world : Nat) : Prop :=
  (owner = false ∧ world = 0) ∨ (owner = true ∧ world = 1)

def context (_ : List Bool) : Unit := ()

/-- This predicate mentions only the remaining identities and current state. -/
def stage (owners : List Bool) (world : Nat) : Prop :=
  (owners = [false, true] ∧ world = 0) ∨
    (owners = [true] ∧ world = 1) ∨ (owners = [] ∧ world = 2)

theorem laws : StageLaws Step ready context stage (fun _ ↦ True) (fun _ ↦ True) where
  head := by
    intro owner owners world staged
    simp [stage] at staged
    rcases staged with ⟨⟨ownerEq, _ownersEq⟩, stateEq⟩ | ⟨⟨ownerEq, _ownersEq⟩, stateEq⟩
    · exact Or.inl ⟨ownerEq, stateEq⟩
    · exact Or.inr ⟨ownerEq, stateEq⟩
  progress := by
    intro owner owners world _ readyHead
    rcases readyHead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, [0], .enable⟩
    · exact ⟨2, [1], .finish⟩
  advance := by
    intro owner owners before after events staged action
    cases action with
    | enable =>
        simp [stage] at staged
        exact Or.inr (Or.inl ⟨staged, rfl⟩)
    | finish =>
        simp [stage] at staged
        exact Or.inr (Or.inr ⟨staged, rfl⟩)
  frame := by intros; trivial
  effects := by intros; trivial

theorem initially_not_all_ready : ¬ AllReady ready context [false, true] 0 := by
  intro allReady
  have second := allReady [false] true [] rfl
  simp [ready] at second

/-- The staged rule admits a run although the later action is not initially ready. -/
theorem staged_run : ∃ after events, Run Step context [false, true] 0 after events ∧
    stage [] after := by
  have initial : stage [false, true] 0 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨after, events, run, _, finalStage, _⟩ :=
    complete_staged laws [false, true] 0 trivial initial
  exact ⟨after, events, run, finalStage⟩

end GenericActionEnablementExample

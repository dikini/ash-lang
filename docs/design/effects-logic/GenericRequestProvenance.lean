import GenericCleanupContext

/-!
Request provenance for a deliberately instrumented finite transition system.

A component's microsteps supply requests and events independently of the
recorder. A request's candidates are read from the actual pre-step state, not
from a separately supplied log. This file proves that the recorder preserves
all and only the request labels in order and checks cleanup resolution at the
request's state. Relating the supplied step relation and candidate extractor to
Ash, including transitive callbacks and hidden requests, remains a premise.
This is a bounded design experiment, not Ash's operational semantics.
-/

namespace GenericRequestProvenance

open GenericCleanupContext

variable {State Event : Type}

inductive Label (Event : Type) where
  | silent
  | request (effect : Nat)
  | emit (event : Event)
  deriving DecidableEq, Repr

/-- The state is the actual source state of the labeled microstep. -/
abbrev Located (State Event : Type) := State × Label Event

structure Entry where
  effect : Nat
  candidates : List Candidate
  resolution : Resolution
  deriving DecidableEq, Repr

/-- This is a component-supplied relation, not derived from any request log. -/
inductive Run (step : State → Label Event → State → Prop) :
    State → State → List (Located State Event) → Prop where
  | nil (state : State) : Run step state state []
  | cons {before middle after label rest}
      (microstep : step before label middle) (tail : Run step middle after rest) :
      Run step before after ((before, label) :: rest)

def requests : List (Located State Event) → List Nat
  | [] => []
  | (_, .request effect) :: rest => effect :: requests rest
  | _ :: rest => requests rest

def events : List (Located State Event) → List Event
  | [] => []
  | (_, .emit event) :: rest => event :: events rest
  | _ :: rest => events rest

/-- The recorder uses each request's actual pre-step state. -/
def record (candidatesAt : State → List Candidate) : List (Located State Event) → List Entry
  | [] => []
  | (state, .request effect) :: rest =>
      ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩ ::
        record candidatesAt rest
  | _ :: rest => record candidatesAt rest

/-- No silent request can be omitted, and no fabricated request inserted or reordered. -/
theorem request_exact (candidatesAt : State → List Candidate)
    (trace : List (Located State Event)) :
    (record candidatesAt trace).map Entry.effect = requests trace := by
  induction trace with
  | nil => rfl
  | cons item tail ih =>
      rcases item with ⟨state, label⟩
      cases label <;> simp [record, requests, ih]

/-- Every located request label comes from a transition in this actual run. -/
theorem request_origin {step : State → Label Event → State → Prop}
    {before after : State} {trace : List (Located State Event)}
    (run : Run step before after trace) {state : State} {effect : Nat}
    (member : (state, .request effect) ∈ trace) :
    ∃ next, step state (.request effect) next := by
  induction run with
  | nil => simp at member
  | @cons first middle last label rest microstep tail ih =>
      simp only [List.mem_cons, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | later
      · exact ⟨middle, microstep⟩
      · exact ih later

/-- Located requests produce entries at the exact state where they occurred. -/
theorem record_request (candidatesAt : State → List Candidate)
    {trace : List (Located State Event)} {state : State} {effect : Nat}
    (member : (state, .request effect) ∈ trace) :
    Entry.mk effect (candidatesAt state) (resolve effect (candidatesAt state)) ∈
      record candidatesAt trace := by
  induction trace with
  | nil => simp at member
  | cons head rest ih =>
      rcases head with ⟨current, label⟩
      simp only [List.mem_cons, Prod.mk.injEq] at member
      cases label with
      | silent =>
          rcases member with ⟨_, impossible⟩ | later
          · cases impossible
          · simpa [record] using ih later
      | emit event =>
          rcases member with ⟨_, impossible⟩ | later
          · cases impossible
          · simpa [record] using ih later
      | request requested =>
          simp only [Label.request.injEq] at member
          rcases member with ⟨rfl, rfl⟩ | later
          · simp [record]
          · simp only [record, List.mem_cons]
            exact Or.inr (ih later)

/-- No recorded entry can be fabricated or assigned a different request context. -/
theorem record_origin (candidatesAt : State → List Candidate)
    {trace : List (Located State Event)} {entry : Entry}
    (member : entry ∈ record candidatesAt trace) :
    ∃ state effect, (state, .request effect) ∈ trace ∧
      entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩ := by
  induction trace with
  | nil => simp [record] at member
  | cons head rest ih =>
      rcases head with ⟨state, label⟩
      cases label with
      | silent =>
          simp only [record] at member
          obtain ⟨source, effect, actual, same⟩ := ih member
          exact ⟨source, effect, by simp [actual], same⟩
      | emit event =>
          simp only [record] at member
          obtain ⟨source, effect, actual, same⟩ := ih member
          exact ⟨source, effect, by simp [actual], same⟩
      | request effect =>
          simp only [record, List.mem_cons] at member
          rcases member with same | later
          · exact ⟨state, effect, by simp, same⟩
          · obtain ⟨source, requested, actual, same⟩ := ih later
            exact ⟨source, requested, by simp [actual], same⟩

/-- On a run, every entry identifies a request emitted by a real step. -/
theorem recorded_step (candidatesAt : State → List Candidate)
    {step : State → Label Event → State → Prop} {before after : State}
    {trace : List (Located State Event)} (run : Run step before after trace)
    {entry : Entry} (member : entry ∈ record candidatesAt trace) :
    ∃ state effect next, step state (.request effect) next ∧
      entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩ := by
  obtain ⟨state, effect, actual, same⟩ := record_origin candidatesAt member
  obtain ⟨next, microstep⟩ := request_origin run actual
  exact ⟨state, effect, next, microstep, same⟩

/-- Each request is admitted only if its own nearest candidate is usable. -/
def admissible (log : List Entry) : Prop :=
  ∀ entry ∈ log, ∃ identity, entry.resolution = .usable identity

/-- Checking the complete log checks all actual request positions, including silent ones. -/
theorem all_actual_requests_usable (candidatesAt : State → List Candidate)
    {trace : List (Located State Event)} (checked : admissible (record candidatesAt trace))
    {state : State} {effect : Nat} (request : (state, .request effect) ∈ trace) :
    ∃ identity, resolve effect (candidatesAt state) = .usable identity := by
  exact checked _ (record_request candidatesAt request)

/-- A matching removed candidate at the actual nearest position prevents admission. -/
theorem nearest_removed_rejects (candidatesAt : State → List Candidate)
    {trace : List (Located State Event)} {state : State} {effect : Nat}
    (request : (state, .request effect) ∈ trace)
    (prior outer : List Candidate) (removed : Candidate)
    (contextEq : candidatesAt state = prior ++ removed :: outer)
    (misses : ∀ c ∈ prior, c.effect ≠ effect)
    (same : removed.effect = effect) (absent : removed.status = .removed) :
    ¬ admissible (record candidatesAt trace) := by
  intro checked
  obtain ⟨identity, usable⟩ := all_actual_requests_usable candidatesAt checked request
  rw [contextEq, nearest_removed_blocks effect prior outer removed misses same absent] at usable
  cases usable

/-- Event bounds require a distinct local premise on actual emitted labels. -/
theorem event_bound {step : State → Label Event → State → Prop}
    {allowed : Event → Prop}
    (localBound : ∀ state next event, step state (.emit event) next → allowed event)
    {before after : State} {trace : List (Located State Event)}
    (run : Run step before after trace) : ∀ event ∈ events trace, allowed event := by
  induction run with
  | nil => simp [events]
  | @cons first middle last label rest microstep tail ih =>
      cases label with
      | silent => simpa [events] using ih
      | request effect => simpa [events] using ih
      | emit value =>
          intro event member
          simp only [events, List.mem_cons] at member
          rcases member with rfl | member
          · exact localBound first middle event microstep
          · exact ih event member

end GenericRequestProvenance

namespace GenericRequestProvenanceExample

open GenericCleanupContext GenericRequestProvenance

/-- This request emits no event but remains present in the recorded request sequence. -/
inductive Step : Nat → Label Nat → Nat → Prop where
  | ask : Step 0 (.request 7) 1
  | finish : Step 1 .silent 2

def candidates (_state : Nat) : List Candidate := [removedSource, outsideSame]

def trace : List (Located Nat Nat) := [(0, .request 7), (1, .silent)]

theorem run : Run Step 0 2 trace := .cons .ask (.cons .finish (.nil 2))

example : events trace = [] := rfl
example : (record candidates trace).map Entry.effect = [7] := rfl
example : ¬ admissible (record candidates trace) := by
  intro checked
  obtain ⟨identity, usable⟩ := all_actual_requests_usable candidates checked
    (trace := trace) (state := 0) (effect := 7) (by simp [trace])
  simp [candidates, resolve, removedSource] at usable

/-- An outer same-instance candidate cannot replace the removed nearest one. -/
example : resolve 7 (candidates 0) = .blocked 10 := by decide

/-- A local handler present at this request's state would instead win. -/
example : resolve 7 [localSame, removedSource, outsideSame] = .usable 40 := by decide

/-- A later request has a different nearest candidate at its own state. -/
inductive ChangingStep : Nat → Label Nat → Nat → Prop where
  | first : ChangingStep 0 (.request 7) 1
  | second : ChangingStep 1 (.request 7) 2

def changingCandidates (state : Nat) : List Candidate :=
  if state = 0 then [localSame, removedSource, outsideSame] else [removedSource, outsideSame]

def changingTrace : List (Located Nat Nat) := [(0, .request 7), (1, .request 7)]

theorem changing_run : Run ChangingStep 0 2 changingTrace :=
  .cons .first (.cons .second (.nil 2))

example : (record changingCandidates changingTrace).map Entry.effect = [7, 7] := rfl

example : ¬ admissible (record changingCandidates changingTrace) := by
  intro checked
  obtain ⟨identity, usable⟩ := all_actual_requests_usable changingCandidates checked
    (trace := changingTrace) (state := 1) (effect := 7) (by simp [changingTrace])
  simp [changingCandidates, resolve, removedSource] at usable

/-- Reusing the initial context hides the later removed candidate. -/
example : admissible (record (fun _ ↦ changingCandidates 0) changingTrace) := by
  simp [admissible, record, changingTrace, changingCandidates, resolve, localSame]

end GenericRequestProvenanceExample

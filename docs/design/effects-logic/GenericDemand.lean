import Lean

/-!
A syntactic demand producer for a nonrecursive clause-use fragment. `compile`
constructs a finite trace language in continuation-passing form. The saved
`let` bodies are included in the supplied stack, and the empty stack ends with
`finish`. Branch tests are abstracted by allowing either branch. An action step
requires a separate `succeeds` premise: syntactic demand does not entail it.

This model omits values and substitution, effects, handler frames, nested
requests, replay entry/return, owner state, and Ash syntax. It establishes no
producer completeness or preservation theorem for Ash or the larger calculus.
-/

namespace GenericDemand

inductive Action where
  | replay
  | close
  deriving DecidableEq, Repr

inductive Event where
  | replay
  | close
  | finish
  deriving DecidableEq, Repr

def Action.event : Action → Event
  | .replay => .replay
  | .close => .close

inductive Expr where
  | value
  | action (action : Action)
  | letIn (first thenDo : Expr)
  | branch (left right : Expr)
  deriving DecidableEq, Repr

abbrev Language := List Event → Prop

def compile : Expr → Language → Language
  | .value, continuation => continuation
  | .action action, continuation =>
      fun trace ↦ ∃ tail, trace = action.event :: tail ∧ continuation tail
  | .letIn first thenDo, continuation => compile first (compile thenDo continuation)
  | .branch left right, continuation =>
      fun trace ↦ compile left continuation trace ∨ compile right continuation trace

def stackLanguage : List Expr → Language
  | [] => fun trace ↦ trace = [.finish]
  | frame :: rest => compile frame (stackLanguage rest)

def demand (active : Expr) (stack : List Expr) : Language :=
  compile active (stackLanguage stack)

def enumerate : Expr → List (List Event) → List (List Event)
  | .value, continuation => continuation
  | .action action, continuation => continuation.map (fun tail ↦ action.event :: tail)
  | .letIn first thenDo, continuation => enumerate first (enumerate thenDo continuation)
  | .branch left right, continuation => enumerate left continuation ++ enumerate right continuation

theorem enumerate_correct (expr : Expr) (continuation : List (List Event)) (trace : List Event) :
    trace ∈ enumerate expr continuation ↔ compile expr (fun tail ↦ tail ∈ continuation) trace := by
  induction expr generalizing continuation trace with
  | value => rfl
  | action action => simp [enumerate, compile, and_comm, eq_comm]
  | letIn first thenDo ihFirst ihThen =>
    simp only [enumerate, compile, ihFirst]
    have same : (fun tail ↦ tail ∈ enumerate thenDo continuation) =
        compile thenDo (fun tail ↦ tail ∈ continuation) := by
      funext tail
      exact propext (ihThen continuation tail)
    rw [same]
  | branch left right ihLeft ihRight => simp [enumerate, compile, ihLeft, ihRight]

def enumerateStack : List Expr → List (List Event)
  | [] => [[.finish]]
  | frame :: rest => enumerate frame (enumerateStack rest)

theorem enumerate_stack_correct (stack : List Expr) (trace : List Event) :
    trace ∈ enumerateStack stack ↔ stackLanguage stack trace := by
  induction stack generalizing trace with
  | nil => simp [enumerateStack, stackLanguage]
  | cons frame rest ih =>
    simp only [enumerateStack, stackLanguage, enumerate_correct]
    have same : (fun tail ↦ tail ∈ enumerateStack rest) = stackLanguage rest := by
      funext tail
      exact propext (ih tail)
    rw [same]

def enumerateDemand (active : Expr) (stack : List Expr) : List (List Event) :=
  enumerate active (enumerateStack stack)

theorem enumerate_demand_correct (active : Expr) (stack : List Expr) (trace : List Event) :
    trace ∈ enumerateDemand active stack ↔ demand active stack trace := by
  simp only [enumerateDemand, enumerate_correct, demand]
  have same : (fun tail ↦ tail ∈ enumerateStack stack) = stackLanguage stack := by
    funext tail
    exact propext (enumerate_stack_correct stack tail)
  rw [same]

theorem compile_nonempty (expr : Expr) (continuation : Language)
    (nonempty : ∃ trace, continuation trace) : ∃ trace, compile expr continuation trace := by
  induction expr generalizing continuation with
  | value => exact nonempty
  | action action =>
    obtain ⟨tail, h⟩ := nonempty
    exact ⟨action.event :: tail, tail, rfl, h⟩
  | letIn first thenDo ihFirst ihThen =>
    exact ihFirst (compile thenDo continuation) (ihThen continuation nonempty)
  | branch left right ihLeft _ =>
    obtain ⟨trace, h⟩ := ihLeft continuation nonempty
    exact ⟨trace, Or.inl h⟩

theorem stack_nonempty (stack : List Expr) : ∃ trace, stackLanguage stack trace := by
  induction stack with
  | nil => exact ⟨[.finish], rfl⟩
  | cons frame rest ih => exact compile_nonempty frame (stackLanguage rest) ih

theorem enter_let_preserves_demand (first thenDo : Expr) (stack : List Expr) :
    demand (.letIn first thenDo) stack = demand first (thenDo :: stack) := by
  rfl

theorem return_let_preserves_demand (next : Expr) (stack : List Expr) :
    demand .value (next :: stack) = demand next stack := by
  rfl

theorem left_branch_narrows (left right : Expr) (stack : List Expr) (trace : List Event)
    (after : demand left stack trace) : demand (.branch left right) stack trace := by
  exact Or.inl after

theorem right_branch_narrows (left right : Expr) (stack : List Expr) (trace : List Event)
    (after : demand right stack trace) : demand (.branch left right) stack trace := by
  exact Or.inr after

theorem completed_action_derivative (action : Action) (stack : List Expr) (trace : List Event) :
    demand (.action action) stack (action.event :: trace) ↔ demand .value stack trace := by
  simp [demand, compile]

theorem action_has_head_independent_of_success (action : Action) (stack : List Expr) :
    ∃ tail, demand (.action action) stack (action.event :: tail) := by
  obtain ⟨tail, h⟩ := stack_nonempty stack
  exact ⟨tail, tail, rfl, h⟩

theorem covered_action_has_head (action : Action) (stack : List Expr) (upper : Language)
    (coverage : ∀ trace, demand (.action action) stack trace → upper trace) :
    ∃ tail, upper (action.event :: tail) := by
  obtain ⟨tail, possible⟩ := action_has_head_independent_of_success action stack
  exact ⟨tail, coverage (action.event :: tail) possible⟩

inductive Step (succeeds : Action → Prop) : Expr → List Expr → Option Action →
    Expr → List Expr → Prop where
  | enterLet (first next : Expr) (stack : List Expr) :
      Step succeeds (.letIn first next) stack none first (next :: stack)
  | returnLet (next : Expr) (stack : List Expr) :
      Step succeeds .value (next :: stack) none next stack
  | chooseLeft (left right : Expr) (stack : List Expr) :
      Step succeeds (.branch left right) stack none left stack
  | chooseRight (left right : Expr) (stack : List Expr) :
      Step succeeds (.branch left right) stack none right stack
  | completed (action : Action) (stack : List Expr) (success : succeeds action) :
      Step succeeds (.action action) stack (some action) .value stack

/-
Conditional progress of this toy control machine: it does not provide
availability. The assumption says every syntactically demanded action whose
head is policy-permitted can execute. Component, world, and interpreter laws
must justify that assumption for the real calculus.
-/
theorem progress_from_coverage_and_availability (active : Expr) (stack : List Expr)
    (succeeds : Action → Prop) (upper policy : Language)
    (demandCoverage : ∀ trace, demand active stack trace → upper trace)
    (policyCoverage : ∀ trace, upper trace → policy trace)
    (availability : ∀ action, (∃ tail, policy (action.event :: tail)) → succeeds action) :
    (active = .value ∧ stack = []) ∨
      ∃ label after stackAfter, Step succeeds active stack label after stackAfter := by
  cases active with
  | value =>
    cases stack with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons next rest => exact Or.inr ⟨none, next, rest, .returnLet next rest⟩
  | action action =>
    obtain ⟨tail, represented⟩ := covered_action_has_head action stack upper demandCoverage
    have allowed : ∃ tail, policy (action.event :: tail) :=
      ⟨tail, policyCoverage _ represented⟩
    exact Or.inr ⟨some action, .value, stack, .completed action stack (availability action allowed)⟩
  | letIn first next => exact Or.inr ⟨none, first, next :: stack, .enterLet first next stack⟩
  | branch left right => exact Or.inr ⟨none, left, stack, .chooseLeft left right stack⟩

def labelPrefix : Option Action → List Event
  | none => []
  | some action => [action.event]

theorem step_preserves_demand_under_prefix {succeeds : Action → Prop}
    {before after : Expr} {stackBefore stackAfter : List Expr} {label : Option Action}
    (step : Step succeeds before stackBefore label after stackAfter) (trace : List Event)
    (remaining : demand after stackAfter trace) :
    demand before stackBefore (labelPrefix label ++ trace) := by
  cases step with
  | enterLet first next stack => exact remaining
  | returnLet next stack => exact remaining
  | chooseLeft left right stack => exact Or.inl remaining
  | chooseRight left right stack => exact Or.inr remaining
  | completed action stack success =>
    exact ⟨trace, rfl, remaining⟩

inductive Steps (succeeds : Action → Prop) : Expr → List Expr → List Event →
    Expr → List Expr → Prop where
  | refl (expr : Expr) (stack : List Expr) : Steps succeeds expr stack [] expr stack
  | cons {first middle last : Expr} {stackFirst stackMiddle stackLast : List Expr}
      {label : Option Action} {events : List Event}
      (step : Step succeeds first stackFirst label middle stackMiddle)
      (rest : Steps succeeds middle stackMiddle events last stackLast) :
      Steps succeeds first stackFirst (labelPrefix label ++ events) last stackLast

theorem path_preserves_demand_under_prefix {succeeds : Action → Prop}
    {before after : Expr} {stackBefore stackAfter : List Expr} {events : List Event}
    (steps : Steps succeeds before stackBefore events after stackAfter) (trace : List Event)
    (remaining : demand after stackAfter trace) :
    demand before stackBefore (events ++ trace) := by
  induction steps with
  | refl expr stack => exact remaining
  | cons step rest ih =>
    rw [List.append_assoc]
    exact step_preserves_demand_under_prefix step _ (ih remaining)

/- The saved body contributes close after replay, and finish is a boundary event. -/
theorem saved_body_is_in_demand :
    demand (.action .replay) [.action .close] [.replay, .close, .finish] := by
  exact ⟨[.close, .finish], rfl, [.finish], rfl, rfl⟩

theorem saved_body_enumerates_exactly :
    enumerateDemand (.action .replay) [.action .close] = [[.replay, .close, .finish]] := by
  decide

theorem saved_body_demand_exact (trace : List Event) :
    demand (.action .replay) [.action .close] trace ↔
      trace = [.replay, .close, .finish] := by
  simp [demand, compile, stackLanguage, Action.event]

theorem saved_body_completed_path :
    Steps (fun _ ↦ True) (.letIn (.action .replay) (.action .close)) []
      [.replay, .close] .value [] := by
  have close : Steps (fun _ ↦ True) (.action .close) [] [.close] .value [] :=
    .cons (.completed .close [] trivial) (.refl .value [])
  have enteredClose : Steps (fun _ ↦ True) .value [.action .close] [.close] .value [] :=
    .cons (.returnLet (.action .close) []) close
  have replay : Steps (fun _ ↦ True) (.action .replay) [.action .close]
      [.replay, .close] .value [] :=
    .cons (.completed .replay [.action .close] trivial) enteredClose
  exact .cons (.enterLet (.action .replay) (.action .close) []) replay

/- The syntactic head exists even when the action has no operational step. -/
theorem unavailable_action_has_head_but_no_step :
    (∃ tail, demand (.action .close) [] (.close :: tail)) ∧
      ¬ ∃ label after stack, Step (fun _ ↦ False) (.action .close) [] label after stack := by
  constructor
  · exact action_has_head_independent_of_success .close []
  · intro ⟨label, after, stack, step⟩
    cases step with
    | completed action stack impossible => exact impossible

end GenericDemand

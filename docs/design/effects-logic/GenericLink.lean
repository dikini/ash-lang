import Lean

/-!
Finite alias checking for the candidate calculus in generic-witness-calculus.md.
This checks a supplied list of concrete occurrence identities; it does not prove
Ash capture extraction, witness contracts, owner lifetimes, handler selection,
or preservation of the full machine. The residual model covers one exact trace
and does not model concurrent capability uses or certificate issuance.
-/

namespace GenericLink

structure Occurrence (Source Target : Type) where
  source : Source
  target : Target

def pairAgrees {Source Target : Type} [DecidableEq Source] [DecidableEq Target]
    (p q : Occurrence Source Target) : Bool :=
  if p.source = q.source then decide (p.target = q.target) else true

def check {Source Target : Type} [DecidableEq Source] [DecidableEq Target]
    (ports : List (Occurrence Source Target)) : Bool :=
  ports.all (fun p ↦ ports.all (pairAgrees p))

def Coherent {Source Target : Type} (ports : List (Occurrence Source Target)) : Prop :=
  ∀ p ∈ ports, ∀ q ∈ ports, p.source = q.source → p.target = q.target

theorem pairAgrees_iff {Source Target : Type} [DecidableEq Source] [DecidableEq Target]
    (p q : Occurrence Source Target) :
    pairAgrees p q = true ↔ (p.source = q.source → p.target = q.target) := by
  by_cases h : p.source = q.source <;> simp [pairAgrees, h]

theorem check_iff_coherent {Source Target : Type} [DecidableEq Source] [DecidableEq Target]
    (ports : List (Occurrence Source Target)) : check ports = true ↔ Coherent ports := by
  simp [check, Coherent, pairAgrees_iff]

theorem accepted_preserves_aliases {Source Target : Type} [DecidableEq Source]
    [DecidableEq Target] {ports : List (Occurrence Source Target)}
    (accepted : check ports = true) {p q : Occurrence Source Target}
    (hp : p ∈ ports) (hq : q ∈ ports) (sameSource : p.source = q.source) :
    p.target = q.target := by
  exact (check_iff_coherent ports).mp accepted p hp q hq sameSource

def splitAlias : List (Occurrence Nat Nat) := [⟨1, 11⟩, ⟨1, 12⟩]
def consistentAlias : List (Occurrence Nat Nat) := [⟨1, 11⟩, ⟨1, 11⟩, ⟨2, 12⟩]

theorem split_alias_rejected : check splitAlias = false := by decide
theorem consistent_alias_accepted : check consistentAlias = true := by decide

inductive Use where
  | replay
  | close
  | finish
  deriving DecidableEq, Repr

def derivative (event : Use) (traces : List (List Use)) : List (List Use) :=
  traces.filterMap fun trace ↦
    match trace with
    | [] => none
    | first :: rest => if first = event then some rest else none

theorem mem_derivative (event : Use) (traces : List (List Use)) (tail : List Use) :
    tail ∈ derivative event traces ↔ event :: tail ∈ traces := by
  constructor
  · intro h
    rcases List.mem_filterMap.mp h with ⟨trace, hmem, heq⟩
    cases trace with
    | nil => simp at heq
    | cons first rest =>
      by_cases hfirst : first = event
      · simp [hfirst] at heq
        cases heq
        simpa [hfirst] using hmem
      · simp [hfirst] at heq
  · intro h
    exact List.mem_filterMap.mpr ⟨event :: tail, h, by simp⟩

theorem derivative_mono (event : Use) (demand policy : List (List Use))
    (covered : ∀ trace ∈ demand, trace ∈ policy) :
    ∀ tail ∈ derivative event demand, tail ∈ derivative event policy := by
  intro tail h
  apply (mem_derivative event policy tail).mpr
  exact covered (event :: tail) ((mem_derivative event demand tail).mp h)

theorem derivative_nonempty_of_demand (event : Use) (demand policy : List (List Use))
    (covered : ∀ trace ∈ demand, trace ∈ policy) (tail : List Use)
    (possible : event :: tail ∈ demand) : derivative event policy ≠ [] := by
  have hmem : tail ∈ derivative event policy :=
    (mem_derivative event policy tail).mpr (covered (event :: tail) possible)
  intro hempty
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

def residual : List Use → List (List Use) → List (List Use)
  | [], traces => traces
  | event :: events, traces => residual events (derivative event traces)

theorem residual_mono (events : List Use) (demand policy : List (List Use))
    (covered : ∀ trace ∈ demand, trace ∈ policy) :
    ∀ tail ∈ residual events demand, tail ∈ residual events policy := by
  induction events generalizing demand policy with
  | nil => exact covered
  | cons event events ih =>
    exact ih (derivative event demand) (derivative event policy)
      (derivative_mono event demand policy covered)

def exactTwo : List (List Use) := [[.replay, .replay, .close, .finish]]

theorem exact_two_residuals :
    derivative .replay exactTwo = [[.replay, .close, .finish]] ∧
    derivative .replay (derivative .replay exactTwo) = [[.close, .finish]] ∧
    derivative .replay (derivative .replay (derivative .replay exactTwo)) = [] := by
  decide

theorem exact_two_iterated_residuals :
    residual [.replay, .replay] exactTwo = [[.close, .finish]] ∧
    residual [.replay, .replay, .replay] exactTwo = [] := by
  decide

/-!
The following policy-only machine abstracts a successful replay as entry and
return, with a separate moved/consumed path, and closes atomically. Guard
membership represents supplied clause demand. It assumes a unique ledger and
successful, permitted operational actions; it does not model support links,
owners or actual owner consumption, handler selection, failure, or execution.
No transition assumes or asserts demand coverage.
-/

abbrev Language := List (List Use)

inductive PolicyState where
  | ready (demand policy : Language)
  | running (demand policy : Language)
  | moveRunning (demand policy : Language)
  | consumed (demand policy : Language)
  | closed (demand policy : Language)
  | done

def Coverage : PolicyState → Prop
  | .ready demand policy | .running demand policy | .moveRunning demand policy
  | .consumed demand policy | .closed demand policy =>
      ∀ trace ∈ demand, trace ∈ policy
  | .done => True

inductive PolicyStep : PolicyState → PolicyState → Prop where
  | enter {demand policy : Language} {tail : List Use}
      (demanded : Use.replay :: tail ∈ demand) :
      PolicyStep (.ready demand policy) (.running demand policy)
  | returnReplay {demand policy : Language} :
      PolicyStep (.running demand policy)
        (.ready (derivative .replay demand) (derivative .replay policy))
  | moveEnter {demand policy : Language} {tail : List Use}
      (demanded : Use.replay :: tail ∈ demand)
      (finalAfterReplay : ∀ suffix, Use.replay :: suffix ∈ demand → suffix = [Use.finish]) :
      PolicyStep (.ready demand policy) (.moveRunning demand policy)
  | moveReturn {demand policy : Language} :
      PolicyStep (.moveRunning demand policy)
        (.consumed (derivative .replay demand) (derivative .replay policy))
  | close {demand policy : Language} {tail : List Use}
      (demanded : Use.close :: tail ∈ demand) :
      PolicyStep (.ready demand policy)
        (.closed (derivative .close demand) (derivative .close policy))
  | finish {demand policy : Language} (demanded : [Use.finish] ∈ demand) :
      PolicyStep (.closed demand policy) .done
  | finishMoved {demand policy : Language} (demanded : [Use.finish] ∈ demand) :
      PolicyStep (.consumed demand policy) .done

theorem policy_step_preserves_coverage {before after : PolicyState}
    (step : PolicyStep before after) (covered : Coverage before) : Coverage after := by
  cases step with
  | enter _ => exact covered
  | returnReplay => exact derivative_mono .replay _ _ covered
  | moveEnter _ _ => exact covered
  | moveReturn => exact derivative_mono .replay _ _ covered
  | close _ => exact derivative_mono .close _ _ covered
  | finish _ => trivial
  | finishMoved _ => trivial

inductive PolicySteps (start : PolicyState) : PolicyState → Prop where
  | refl : PolicySteps start start
  | next {middle finish : PolicyState} :
      PolicySteps start middle → PolicyStep middle finish → PolicySteps start finish

theorem policy_path_preserves_coverage {start finish : PolicyState}
    (steps : PolicySteps start finish) (covered : Coverage start) : Coverage finish := by
  induction steps with
  | refl => exact covered
  | next _ step ih => exact policy_step_preserves_coverage step ih

theorem done_has_no_policy_step (after : PolicyState) : ¬ PolicyStep .done after := by
  intro step
  cases step

theorem consumed_only_finishes {demand policy : Language} {after : PolicyState}
    (step : PolicyStep (.consumed demand policy) after) : after = .done := by
  cases step
  rfl

theorem replay_guard_has_policy_residual {demand policy : Language} {tail : List Use}
    (covered : Coverage (.ready demand policy)) (demanded : Use.replay :: tail ∈ demand) :
    derivative .replay policy ≠ [] :=
  derivative_nonempty_of_demand .replay demand policy covered tail demanded

theorem close_guard_has_policy_residual {demand policy : Language} {tail : List Use}
    (covered : Coverage (.ready demand policy)) (demanded : Use.close :: tail ∈ demand) :
    derivative .close policy ≠ [] :=
  derivative_nonempty_of_demand .close demand policy covered tail demanded

theorem exact_two_policy_path : PolicySteps (.ready exactTwo exactTwo) .done := by
  let afterOne := derivative .replay exactTwo
  let afterTwo := derivative .replay afterOne
  let afterClose := derivative .close afterTwo
  have s0 : PolicySteps (.ready exactTwo exactTwo) (.ready exactTwo exactTwo) := .refl
  have s1 : PolicySteps (.ready exactTwo exactTwo) (.running exactTwo exactTwo) :=
    .next s0 (.enter (tail := [.replay, .close, .finish]) (by decide))
  have s2 : PolicySteps (.ready exactTwo exactTwo) (.ready afterOne afterOne) :=
    .next s1 .returnReplay
  have s3 : PolicySteps (.ready exactTwo exactTwo) (.running afterOne afterOne) :=
    .next s2 (.enter (tail := [.close, .finish]) (by decide))
  have s4 : PolicySteps (.ready exactTwo exactTwo) (.ready afterTwo afterTwo) :=
    .next s3 .returnReplay
  have s5 : PolicySteps (.ready exactTwo exactTwo) (.closed afterClose afterClose) :=
    .next s4 (.close (tail := [.finish]) (by decide))
  exact .next s5 (.finish (by decide))

def oneShot : Language := [[.replay, .finish], [.close, .finish]]

theorem one_shot_move_path : PolicySteps (.ready oneShot oneShot) .done := by
  have s0 : PolicySteps (.ready oneShot oneShot) (.ready oneShot oneShot) := .refl
  have s1 : PolicySteps (.ready oneShot oneShot) (.moveRunning oneShot oneShot) :=
    .next s0 (.moveEnter (tail := [.finish]) (by decide) (by
      intro suffix h
      simpa [oneShot] using h))
  have s2 : PolicySteps (.ready oneShot oneShot)
      (.consumed (derivative .replay oneShot) (derivative .replay oneShot)) :=
    .next s1 .moveReturn
  exact .next s2 (.finishMoved (by decide))

theorem one_shot_close_path : PolicySteps (.ready oneShot oneShot) .done := by
  have s0 : PolicySteps (.ready oneShot oneShot) (.ready oneShot oneShot) := .refl
  have s1 : PolicySteps (.ready oneShot oneShot)
      (.closed (derivative .close oneShot) (derivative .close oneShot)) :=
    .next s0 (.close (tail := [.finish]) (by decide))
  exact .next s1 (.finish (by decide))

/-!
The policy-only relation intentionally leaves the realization mode unlinked.
It therefore overapproximates the intended calculus: it allows retained entry
under `oneShot`, even though return leaves only `[finish]` and a ready state
cannot finish. This counterexample identifies a missing mode-link/progress
premise in this model; it does not claim the full calculus admits that entry.
-/

theorem one_shot_retained_path :
    PolicySteps (.ready oneShot oneShot)
      (.ready (derivative .replay oneShot) (derivative .replay oneShot)) := by
  have s0 : PolicySteps (.ready oneShot oneShot) (.ready oneShot oneShot) := .refl
  have s1 : PolicySteps (.ready oneShot oneShot) (.running oneShot oneShot) :=
    .next s0 (.enter (tail := [.finish]) (by decide))
  exact .next s1 .returnReplay

theorem one_shot_retained_ready_stuck (after : PolicyState) :
    ¬ PolicyStep (.ready (derivative .replay oneShot) (derivative .replay oneShot)) after := by
  intro step
  cases step with
  | enter demanded => simp [derivative, oneShot] at demanded
  | moveEnter demanded _ => simp [derivative, oneShot] at demanded
  | close demanded => simp [derivative, oneShot] at demanded

/-!
This finite checker filters policy traces by their syntactic mode grammar.
The lemmas below derive a move-entry guard from mode acceptance and coverage;
the permissive transition relation does not itself enforce that mode. The
checker does not authenticate a witness, realize or consume an owner, or
establish progress. The empty policy passes vacuously; nonempty demand is checked
separately.
-/

inductive Mode where
  | move
  | retained
  deriving DecidableEq, Repr

def RetainedShape : List Use → Prop
  | .replay :: tail => RetainedShape tail
  | [.close, .finish] => True
  | _ => False

def retainedTrace : List Use → Bool
  | .replay :: tail => retainedTrace tail
  | [.close, .finish] => true
  | _ => false

def TraceShape : Mode → List Use → Prop
  | .move, trace => trace = [.replay, .finish] ∨ trace = [.close, .finish]
  | .retained, trace => RetainedShape trace

def checkTrace : Mode → List Use → Bool
  | .move, trace => decide (trace = [.replay, .finish] ∨ trace = [.close, .finish])
  | .retained, trace => retainedTrace trace

def checkMode (mode : Mode) (policy : Language) : Bool :=
  policy.all (checkTrace mode)

theorem retained_trace_correct (trace : List Use) :
    retainedTrace trace = true ↔ RetainedShape trace := by
  induction trace with
  | nil => simp [retainedTrace, RetainedShape]
  | cons event tail ih =>
    cases event with
    | replay => simpa [retainedTrace, RetainedShape] using ih
    | finish => simp [retainedTrace, RetainedShape]
    | close =>
      cases tail with
      | nil => simp [retainedTrace, RetainedShape]
      | cons second rest =>
        cases second with
        | replay => simp [retainedTrace, RetainedShape]
        | close => simp [retainedTrace, RetainedShape]
        | finish => cases rest <;> simp [retainedTrace, RetainedShape]

theorem check_trace_correct (mode : Mode) (trace : List Use) :
    checkTrace mode trace = true ↔ TraceShape mode trace := by
  cases mode with
  | move => simp [checkTrace, TraceShape]
  | retained => exact retained_trace_correct trace

theorem check_mode_correct (mode : Mode) (policy : Language) :
    checkMode mode policy = true ↔ ∀ trace ∈ policy, TraceShape mode trace := by
  simp [checkMode, check_trace_correct]

theorem one_shot_mode_checks :
    checkMode .move oneShot = true ∧ checkMode .retained oneShot = false := by
  decide

theorem exact_two_mode_checks :
    checkMode .retained exactTwo = true ∧ checkMode .move exactTwo = false := by
  decide

theorem retained_accepts_every_replay_count (n : Nat) :
    retainedTrace (List.replicate n .replay ++ [.close, .finish]) = true := by
  induction n with
  | zero => decide
  | succ n ih => simpa [List.replicate_succ, retainedTrace] using ih

theorem move_compatibility_supplies_guard (demand policy : Language)
    (covered : ∀ trace ∈ demand, trace ∈ policy) (compatible : checkMode .move policy = true) :
    ∀ suffix, Use.replay :: suffix ∈ demand → suffix = [Use.finish] := by
  intro suffix demanded
  have shape := (check_mode_correct .move policy).mp compatible
    (Use.replay :: suffix) (covered (Use.replay :: suffix) demanded)
  simpa [TraceShape] using shape

theorem move_compatible_policy_entry {demand policy : Language} {tail : List Use}
    (covered : ∀ trace ∈ demand, trace ∈ policy) (compatible : checkMode .move policy = true)
    (demanded : Use.replay :: tail ∈ demand) :
    PolicyStep (.ready demand policy) (.moveRunning demand policy) :=
  .moveEnter demanded (move_compatibility_supplies_guard demand policy covered compatible)

theorem retained_compatibility_replay_suffix (demand policy : Language)
    (covered : ∀ trace ∈ demand, trace ∈ policy)
    (compatible : checkMode .retained policy = true) :
    ∀ suffix, Use.replay :: suffix ∈ demand → RetainedShape suffix := by
  intro suffix demanded
  have shape := (check_mode_correct .retained policy).mp compatible
    (Use.replay :: suffix) (covered (Use.replay :: suffix) demanded)
  simpa [TraceShape, RetainedShape] using shape

theorem retained_excludes_terminal_replay (demand policy : Language)
    (covered : ∀ trace ∈ demand, trace ∈ policy)
    (compatible : checkMode .retained policy = true) :
    [Use.replay, Use.finish] ∉ demand := by
  intro demanded
  have shape := retained_compatibility_replay_suffix demand policy covered compatible
    [Use.finish] demanded
  simp [RetainedShape] at shape

end GenericLink

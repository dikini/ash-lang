import GenericCompletionInvariant
import GenericRegularPolicy

/-!
Bridge the retained finite-list mode check to the unbounded finite-trace
automaton. The completion theorem applies only to paths already admitted by
the bounded product, and it does not replace that product's finite policies.
-/

namespace GenericRegularCompletion

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandAdequacy GenericGuardedProduct GenericProductCompletion
open GenericCompletionInvariant

def modeEvent : Use → GenericMode.Event
  | .replay => .replay
  | .close => .close
  | .finish => .finish

theorem retained_shape_iff_automaton (trace : List Use) :
    RetainedShape trace ↔ GenericRegularPolicy.accepts (trace.map modeEvent) := by
  rw [GenericRegularPolicy.automaton_correct]
  induction trace with
  | nil =>
    constructor <;> intro impossible <;> cases impossible
  | cons event tail ih =>
    cases event with
    | replay =>
      change RetainedShape tail ↔ GenericRegularPolicy.Good (.replay :: tail.map modeEvent)
      constructor
      · intro shape
        exact .replay (ih.mp shape)
      · intro good
        cases good with
        | replay rest => exact ih.mpr rest
    | finish =>
      constructor <;> intro impossible <;> cases impossible
    | close =>
      cases tail with
      | nil => constructor <;> intro impossible <;> cases impossible
      | cons second rest =>
        cases second with
        | replay => constructor <;> intro impossible <;> cases impossible
        | close => constructor <;> intro impossible <;> cases impossible
        | finish =>
          cases rest with
          | nil => exact ⟨fun _ ↦ .close, fun _ ↦ trivial⟩
          | cons third rest =>
            constructor <;> intro impossible <;> cases impossible

theorem finite_policy_check_iff_automaton (policy : Language) :
    checkMode .retained policy = true ↔
      ∀ trace ∈ policy, GenericRegularPolicy.accepts (trace.map modeEvent) := by
  rw [check_mode_correct]
  constructor
  · intro check trace member
    exact (retained_shape_iff_automaton trace).mp (check trace member)
  · intro check trace member
    exact (retained_shape_iff_automaton trace).mpr (check trace member)

theorem finite_policy_length_bound (policy : Language) :
    ∃ bound, ∀ trace ∈ policy, trace.length ≤ bound := by
  induction policy with
  | nil => exact ⟨0, by simp⟩
  | cons head rest ih =>
    obtain ⟨bound, bounded⟩ := ih
    refine ⟨max head.length bound, ?_⟩
    intro trace member
    rcases List.mem_cons.mp member with same | member
    · subst trace
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (bounded trace member) (Nat.le_max_right _ _)

/-- No finite list policy contains all the automaton's retained traces. -/
theorem finite_policy_misses_retained_trace (policy : Language) :
    ∃ n, (List.replicate n Use.replay ++ [.close, .finish]) ∉ policy ∧
      GenericRegularPolicy.accepts
        ((List.replicate n Use.replay ++ [Use.close, Use.finish]).map modeEvent) := by
  obtain ⟨bound, bounded⟩ := finite_policy_length_bound policy
  refine ⟨bound + 1, ?_, ?_⟩
  · intro member
    have lengthBound := bounded _ member
    simp at lengthBound
    omega
  · apply (retained_shape_iff_automaton _).mp
    exact (retained_trace_correct _).mp (retained_accepts_every_replay_count _)

variable {Cert Key Capture World Support Reply Answer Owner Obs : Type}

/-- A completed path under a retained-compatible finite policy emits an accepted trace. -/
theorem completed_retained_trace_accepted [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial final : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (compatible : checkMode .retained policy = true)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.finished final)) :
    GenericRegularPolicy.accepts ((events.map encode).map modeEvent) := by
  have accepted := (completed_trace_accepted contract close subject branchRun outer initial final
    policy events cleanup start path).2
  exact (finite_policy_check_iff_automaton policy).mp compatible _ accepted

end GenericRegularCompletion

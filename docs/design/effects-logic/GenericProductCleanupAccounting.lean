import GenericCleanupCloseRefinement
import GenericGuardedProduct
import GenericRegularCompletion

/-!
Count the close events and cleanup lifecycle observations in product paths
that use the single-owner microstep-backed close contract. This is accounting
for supplied finite paths, not a progress result or an Ash simulation.
-/

namespace GenericProductCleanupAccounting

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericGuardedProduct GenericProductCompletion
open GenericCleanupMicrosteps GenericCleanupCloseRefinement

variable {Cert Key Capture Support Request Effect Reply Answer Owner : Type}

def closeCount : List GenericDemand.Event → Nat
  | [] => 0
  | .close :: rest => 1 + closeCount rest
  | _ :: rest => closeCount rest

def modeCloseCount : List GenericMode.Event → Nat
  | [] => 0
  | .close :: rest => 1 + modeCloseCount rest
  | _ :: rest => modeCloseCount rest

theorem mode_good_one_close {events : List GenericMode.Event}
    (good : GenericRegularPolicy.Good events) : modeCloseCount events = 1 := by
  induction good with
  | close => rfl
  | replay rest ih => simpa [modeCloseCount] using ih

theorem mapped_close_count (events : List GenericDemand.Event) :
    modeCloseCount ((events.map encode).map GenericRegularCompletion.modeEvent) = closeCount events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.map_map] at ih
    cases event <;>
      simp [GenericRegularCompletion.modeEvent, encode, modeCloseCount, closeCount, List.map_map, ih]

theorem close_count_append (first second : List GenericDemand.Event) :
    closeCount (first ++ second) = closeCount first + closeCount second := by
  induction first with
  | nil => simp [closeCount]
  | cons event rest ih => cases event <;> simp [closeCount, ih, Nat.add_assoc]

theorem starts_append (first second : List (Observation Request Effect)) :
    startCount (first ++ second) = startCount first + startCount second := by
  induction first with
  | nil => simp [startCount]
  | cons event rest ih => cases event <;> simp [startCount, ih, Nat.add_assoc]

theorem finishes_append (first second : List (Observation Request Effect)) :
    finishCount (first ++ second) = finishCount first + finishCount second := by
  induction first with
  | nil => simp [finishCount]
  | cons event rest ih => cases event <;> simp [finishCount, ih, Nat.add_assoc]

theorem step_counts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop)
    (outer : List GenericDemand.Expr) {before after events log}
    (step : GenericProductCompletion.Step contract
      (closeContract Key Capture Support Request Effect allowed) subject branchRun outer
      before events log after) :
    startCount log = closeCount events ∧ finishCount log = closeCount events := by
  cases step with
  | prior prior guard =>
    have shape := product_label_shape contract subject branchRun outer prior
    rcases shape with h | h <;> simp [h, closeCount, startCount, finishCount]
  | administrativeClosed => simp [closeCount, startCount, finishCount]
  | closeCapture stack ledger before after support demand policy log lookup guard head run =>
    have counts := close_run_accounting allowed subject.key subject.capture support before after log run
    simpa [closeCount] using counts
  | finishMoved => simp [closeCount, startCount, finishCount]
  | finishClosed => simp [closeCount, startCount, finishCount]

theorem path_counts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop)
    (outer : List GenericDemand.Expr) {before after events log}
    (path : GenericProductCompletion.Steps contract
      (closeContract Key Capture Support Request Effect allowed) subject branchRun outer
      before events log after) :
    startCount log = closeCount events ∧ finishCount log = closeCount events := by
  induction path with
  | refl => simp [closeCount, startCount, finishCount]
  | cons first rest ih =>
    obtain ⟨firstStart, firstFinish⟩ := step_counts contract allowed subject branchRun outer first
    simp only [starts_append, finishes_append, close_count_append]
    exact ⟨by rw [firstStart, ih.1], by rw [firstFinish, ih.2]⟩

/-- A single finished product path satisfies the use policy and close accounting. -/
theorem completed_policy_and_cleanup [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop)
    (outer : List GenericDemand.Expr)
    (initial final : Product Cert Key Capture (World Key Capture Support Request) Support Reply)
    (policy : Language) (events : List GenericDemand.Event) (log : List (Observation Request Effect))
    (start : Tracks subject initial policy [] initial)
    (compatible : checkMode .retained policy = true)
    (path : GenericProductCompletion.Steps contract
      (closeContract Key Capture Support Request Effect allowed) subject branchRun outer
      (.active initial) events log (.finished final)) :
    GenericRegularPolicy.accepts ((events.map encode).map GenericRegularCompletion.modeEvent) ∧
      startCount log = closeCount events ∧ finishCount log = closeCount events := by
  exact ⟨GenericRegularCompletion.completed_retained_trace_accepted contract
      (closeContract Key Capture Support Request Effect allowed) subject branchRun outer
      initial final policy events log start compatible path,
    path_counts contract allowed subject branchRun outer path⟩

/-- Every completed retained-compatible trace closes exactly once in this model. -/
theorem completed_retained_closes_once [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop)
    (outer : List GenericDemand.Expr)
    (initial final : Product Cert Key Capture (World Key Capture Support Request) Support Reply)
    (policy : Language) (events : List GenericDemand.Event) (log : List (Observation Request Effect))
    (start : Tracks subject initial policy [] initial)
    (compatible : checkMode .retained policy = true)
    (path : GenericProductCompletion.Steps contract
      (closeContract Key Capture Support Request Effect allowed) subject branchRun outer
      (.active initial) events log (.finished final)) :
    closeCount events = 1 ∧ startCount log = 1 ∧ finishCount log = 1 := by
  have ⟨accepted, starts, finishes⟩ := completed_policy_and_cleanup contract allowed subject
    branchRun outer initial final policy events log start compatible path
  have one := mode_good_one_close ((GenericRegularPolicy.automaton_correct _).mp accepted)
  rw [mapped_close_count] at one
  exact ⟨one, starts.trans one, finishes.trans one⟩

end GenericProductCleanupAccounting

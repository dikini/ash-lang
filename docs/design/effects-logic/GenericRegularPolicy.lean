import GenericMode

/-!
A finite automaton for the unbounded finite retained-use language R* D F.
This is a policy-language experiment: it abstracts successful completed
actions and says nothing about runtime availability, owner safety or Ash.
-/

namespace GenericRegularPolicy

open GenericMode

inductive State where
  | ready | closed | done | reject
  deriving DecidableEq, Repr

def advance : State → Event → State
  | .ready, .replay => .ready
  | .ready, .close => .closed
  | .closed, .finish => .done
  | _, _ => .reject

def run : State → List Event → State
  | state, [] => state
  | state, event :: rest => run (advance state event) rest

def accepts (events : List Event) : Prop := run .ready events = .done

inductive Good : List Event → Prop where
  | close : Good [.close, .finish]
  | replay {rest : List Event} : Good rest → Good (.replay :: rest)

theorem reject_absorbs (events : List Event) : run .reject events = .reject := by
  induction events with
  | nil => rfl
  | cons event rest ih => simpa [run, advance] using ih

theorem done_accepts_only_empty (events : List Event) :
    run .done events = .done ↔ events = [] := by
  cases events with
  | nil => simp [run]
  | cons event rest => simp [run, advance, reject_absorbs]

theorem closed_accepts_only_finish (events : List Event) :
    run .closed events = .done ↔ events = [.finish] := by
  cases events with
  | nil => simp [run]
  | cons event rest =>
    cases event with
    | replay => simp [run, advance, reject_absorbs]
    | close => simp [run, advance, reject_absorbs]
    | finish => simpa [run, advance] using done_accepts_only_empty rest

theorem automaton_correct (events : List Event) : accepts events ↔ Good events := by
  induction events with
  | nil =>
      constructor
      · intro impossible
        cases impossible
      · intro impossible
        cases impossible
  | cons event rest ih =>
      cases event with
      | replay =>
          change accepts rest ↔ Good (.replay :: rest)
          constructor
          · intro accepted
            exact .replay (ih.mp accepted)
          · intro good
            cases good with
            | replay inner => exact ih.mpr inner
      | close =>
          change run .closed rest = .done ↔ Good (.close :: rest)
          rw [closed_accepts_only_finish]
          constructor
          · intro same
            subst rest
            exact .close
          · intro good
            cases good
            rfl
      | finish =>
          change run .reject rest = .done ↔ Good (.finish :: rest)
          rw [reject_absorbs]
          constructor
          · intro impossible
            cases impossible
          · intro impossible
            cases impossible

/-- Every finite replay count is admitted by one fixed finite automaton. -/
theorem accepts_all_replay_counts (n : Nat) :
    accepts (List.replicate n .replay ++ [.close, .finish]) := by
  induction n with
  | zero => exact (automaton_correct _).mpr .close
  | succ n ih =>
      apply (automaton_correct _).mpr
      have good := (automaton_correct _).mp ih
      simpa [List.replicate_succ] using Good.replay good

theorem good_has_run {events : List Event} (good : Good events) :
    GenericMode.Run .retained .ready events .done := by
  induction good with
  | close => exact .cons (.close .retained) (.cons (.finishClosed .retained) (.nil .done))
  | replay _ ih => exact .cons .retainedReplay ih

theorem good_replicate (n : Nat) :
    Good (List.replicate n .replay ++ [.close, .finish]) := by
  induction n with
  | zero => exact .close
  | succ n ih => simpa [List.replicate_succ] using Good.replay ih

/-- The automaton and fixed-mode machine characterize the same finite traces. -/
theorem automaton_iff_mode_run (events : List Event) :
    accepts events ↔ GenericMode.Run .retained .ready events .done := by
  constructor
  · intro accepted
    exact good_has_run ((automaton_correct events).mp accepted)
  · intro path
    obtain ⟨n, same⟩ := GenericMode.retained_completed_trace_shape path
    subst events
    exact (automaton_correct _).mpr (good_replicate n)

end GenericRegularPolicy

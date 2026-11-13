/-
Mode-indexed completion traces for DN-0064's bounded witness calculus.

A replay transition below represents a successful completed replay, not its
entry, internal evaluation, owner actions, or return. The machine assumes those
operations are available and successful; it does not prove their contracts or
progress of the full calculus.
-/
import Lean

namespace GenericMode

inductive Mode where
  | move | retained
  deriving DecidableEq, Repr

inductive Phase where
  | ready | consumed | closed | done
  deriving DecidableEq, Repr

inductive Event where
  | replay | close | finish
  deriving DecidableEq, Repr

/-- Abstract successful actions. Mode is fixed for the whole run. -/
inductive Step : Mode → Phase → Event → Phase → Prop where
  | moveReplay : Step .move .ready .replay .consumed
  | retainedReplay : Step .retained .ready .replay .ready
  | close (m : Mode) : Step m .ready .close .closed
  | finishMoved : Step .move .consumed .finish .done
  | finishClosed (m : Mode) : Step m .closed .finish .done

inductive Run (m : Mode) : Phase → List Event → Phase → Prop where
  | nil (p : Phase) : Run m p [] p
  | cons {p q r : Phase} {e : Event} {es : List Event} :
      Step m p e q → Run m q es r → Run m p (e :: es) r

theorem move_replay_finishes : Run .move .ready [.replay, .finish] .done :=
  .cons .moveReplay (.cons .finishMoved (.nil .done))

theorem move_close_finishes : Run .move .ready [.close, .finish] .done :=
  .cons (.close .move) (.cons (.finishClosed .move) (.nil .done))

theorem retained_replays_then_closes (n : Nat) :
    Run .retained .ready (List.replicate n .replay ++ [.close, .finish]) .done := by
  induction n with
  | zero => exact .cons (.close .retained) (.cons (.finishClosed .retained) (.nil .done))
  | succ n ih => simpa [List.replicate_succ] using Run.cons Step.retainedReplay ih

theorem closed_run_shape {m : Mode} {events : List Event}
    (run : Run m .closed events .done) : events = [.finish] := by
  cases run with
  | cons step rest =>
    cases step with
    | finishClosed _ =>
      cases rest with
      | nil => rfl
      | cons step _ => cases step

theorem moved_run_shape {events : List Event}
    (run : Run .move .consumed events .done) : events = [.finish] := by
  cases run with
  | cons step rest =>
    cases step with
    | finishMoved =>
      cases rest with
      | nil => rfl
      | cons step _ => cases step

theorem move_completed_trace_shape {events : List Event}
    (run : Run .move .ready events .done) :
    events = [.replay, .finish] ∨ events = [.close, .finish] := by
  cases run with
  | cons step rest =>
    cases step with
    | moveReplay => exact Or.inl (by rw [moved_run_shape rest])
    | close _ => exact Or.inr (by rw [closed_run_shape rest])

theorem retained_completed_trace_shape {events : List Event}
    (run : Run .retained .ready events .done) :
    ∃ n, events = List.replicate n .replay ++ [.close, .finish] := by
  generalize hstart : Phase.ready = start at run
  generalize hend : Phase.done = finish at run
  induction run with
  | nil p => cases hstart.trans hend.symm
  | @cons p q r e es step rest ih =>
    cases hstart
    cases step with
    | retainedReplay =>
      obtain ⟨n, hn⟩ := ih rfl hend
      exact ⟨n + 1, by simp [List.replicate_succ, hn]⟩
    | close _ =>
      cases hend
      have hn := closed_run_shape rest
      exact ⟨0, by simp [hn]⟩

theorem retained_cannot_finish_live : ¬ Step .retained .ready .finish .done := by
  intro step
  cases step

theorem move_cannot_replay_after_move : ¬ Step .move .consumed .replay .consumed := by
  intro step
  cases step

theorem move_cannot_use_retained_replay : ¬ Step .move .ready .replay .ready := by
  intro step
  cases step

theorem done_has_no_step {m : Mode} {event : Event} {next : Phase} :
    ¬ Step m .done event next := by
  intro step
  cases step

end GenericMode

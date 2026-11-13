import ExplicitTokenProtocol
import GenericMode

/-!
An inhabited implementation of GenericMode's successful sequential actions.

A receiver is consumed by each call; retained replay must return a ready
successor receiver. This is sequential reuse, never contraction of a captured
Owner. Actual protocol traces establish token preservation; no successor Valid
proof is an input to a control constructor. Finish requires an empty restricted
context. Completion obligations therefore cannot disappear on discard/finish.

These are macro transitions over the token machine, not Ash source elaboration,
runtime continuation capture, divergence, failure, parallel replay or FFI proofs.
There is no rule for an implicit effect that abandons a surrounding frame.
-/

namespace ExplicitTokenControl

open ExplicitTokenProtocol

structure Config where
  phase : GenericMode.Phase
  support : State
  deriving DecidableEq, Repr

inductive Step (mode : GenericMode.Mode) (scope : Nat) :
    Config → GenericMode.Event → Config → Prop where
  | moveReplay (before after : State) (events : List ExplicitTokenProtocol.Event)
      (modeIsMove : mode = .move)
      (receiver : .owner scope 0 ∈ before.tokens)
      (body : Trace before events after) :
      Step mode scope ⟨.ready, before⟩ .replay ⟨.consumed, after⟩
  | retainedReplay (before after : State) (events : List ExplicitTokenProtocol.Event)
      (modeIsRetained : mode = .retained)
      (receiver : .owner scope 0 ∈ before.tokens)
      (body : Trace before events after)
      (successor : .owner scope 0 ∈ after.tokens) :
      Step mode scope ⟨.ready, before⟩ .replay ⟨.ready, after⟩
  | close (next : Nat) (rest : List Token) (views retired : List Nat) :
      Step mode scope ⟨.ready, ⟨next, .owner scope 0 :: rest, views, retired⟩⟩ .close
        ⟨.closed, ⟨next, rest, views, scope :: retired⟩⟩
  | finishMoved (state : State) (modeIsMove : mode = .move) (settled : state.tokens = []) :
      Step mode scope ⟨.consumed, state⟩ .finish ⟨.done, state⟩
  | finishClosed (state : State) (settled : state.tokens = []) :
      Step mode scope ⟨.closed, state⟩ .finish ⟨.done, state⟩

inductive Run (mode : GenericMode.Mode) (scope : Nat) :
    Config → List GenericMode.Event → Config → Prop where
  | nil (config : Config) : Run mode scope config [] config
  | cons {before middle after : Config} {event : GenericMode.Event}
      {events : List GenericMode.Event} :
      Step mode scope before event middle → Run mode scope middle events after →
      Run mode scope before (event :: events) after

theorem step_projects {mode : GenericMode.Mode} {scope : Nat}
    {before after : Config} {event : GenericMode.Event}
    (step : Step mode scope before event after) :
    GenericMode.Step mode before.phase event after.phase := by
  cases step with
  | moveReplay _ _ _ same _ _ => cases same; exact .moveReplay
  | retainedReplay _ _ _ same _ _ _ => cases same; exact .retainedReplay
  | close => exact .close _
  | finishMoved _ same _ => cases same; exact .finishMoved
  | finishClosed => exact .finishClosed _

theorem run_projects {mode : GenericMode.Mode} {scope : Nat}
    {before after : Config} {events : List GenericMode.Event}
    (run : Run mode scope before events after) :
    GenericMode.Run mode before.phase events after.phase := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (step_projects step) ih

theorem step_preserves {mode : GenericMode.Mode} {scope : Nat}
    {before after : Config} {event : GenericMode.Event}
    (step : Step mode scope before event after) (valid : Valid before.support) :
    Valid after.support := by
  cases step with
  | moveReplay _ _ _ _ _ body => exact trace_preserves body valid
  | retainedReplay _ _ _ _ _ body _ => exact trace_preserves body valid
  | close next rest views retired =>
      exact ExplicitTokenProtocol.step_preserves (.close next scope rest views retired) valid
  | finishMoved => exact valid
  | finishClosed => exact valid

theorem run_preserves {mode : GenericMode.Mode} {scope : Nat}
    {before after : Config} {events : List GenericMode.Event}
    (run : Run mode scope before events after) (valid : Valid before.support) :
    Valid after.support := by
  induction run with
  | nil => exact valid
  | cons step _ ih => exact ih (step_preserves step valid)

/-- This invokes the existing theorem unchanged, through a proved trace projection. -/
theorem completed_move_shape {scope : Nat} {before after : State}
    {events : List GenericMode.Event}
    (run : Run .move scope ⟨.ready, before⟩ events ⟨.done, after⟩) :
    events = [.replay, .finish] ∨ events = [.close, .finish] :=
  GenericMode.move_completed_trace_shape (run_projects run)

theorem completed_retained_shape {scope : Nat} {before after : State}
    {events : List GenericMode.Event}
    (run : Run .retained scope ⟨.ready, before⟩ events ⟨.done, after⟩) :
    ∃ n, events = List.replicate n .replay ++ [.close, .finish] :=
  GenericMode.retained_completed_trace_shape (run_projects run)

/-- Nonvacuous retained replay uses the actual lend/read/recover protocol. -/
theorem retained_read_step :
    Step .retained 0 ⟨.ready, ready⟩ .replay ⟨.ready, ready⟩ :=
  .retainedReplay ready ready [.lend 0, .read 0, .recover 0] rfl
    (by decide) read_cycle (by decide)

theorem retained_reads_then_closes (n : Nat) :
    Run .retained 0 ⟨.ready, ready⟩
      (List.replicate n .replay ++ [.close, .finish]) ⟨.done, closed⟩ := by
  induction n with
  | zero =>
      exact .cons (.close 1 [] [0] []) (.cons (.finishClosed closed rfl) (.nil _))
  | succ n ih => simpa [List.replicate_succ] using Run.cons retained_read_step ih

theorem one_shot_reads_then_closes :
    Run .move 0 ⟨.ready, ready⟩ [.replay, .finish] ⟨.done, closed⟩ := by
  have body : Trace ready [.lend 0, .read 0, .recover 0, .close 0] closed :=
    .cons (.lend 1 0 0 [] [0] [])
      (.cons (.read accessing 0 0 (by decide) (by decide))
        (.cons (.recover 1 0 0 [] [0] []) early_close))
  exact .cons (.moveReplay ready closed _ rfl (by decide) body)
    (.cons (.finishMoved closed rfl rfl) (.nil _))

theorem discard_without_resume (mode : GenericMode.Mode) :
    Run mode 0 ⟨.ready, ready⟩ [.close, .finish] ⟨.done, closed⟩ :=
  .cons (.close 1 [] [0] []) (.cons (.finishClosed closed rfl) (.nil _))

theorem moved_receiver_cannot_replay {scope : Nat} {before after : State}
    {phase : GenericMode.Phase} :
    ¬ Step .move scope ⟨.consumed, before⟩ .replay ⟨phase, after⟩ := by
  intro step
  cases step

theorem outstanding_completion_cannot_finish {mode : GenericMode.Mode} {scope : Nat}
    {phase : GenericMode.Phase} {after : Config} :
    ¬ Step mode scope ⟨phase, blocked⟩ .finish after := by
  intro step
  cases step <;> rename_i settled <;> cases settled

/-- Any finite successful replay sequence keeps one original authority, then retires it. -/
theorem retained_final_safe (n : Nat) :
    Valid closed ∧ closed.tokens = [] ∧
      ¬ ∃ after, ExplicitTokenProtocol.Step closed (.read 0) after := by
  exact ⟨run_preserves (retained_reads_then_closes n) ready_valid, rfl,
    early_closed_read_rejected⟩

#print axioms run_preserves
#print axioms completed_move_shape
#print axioms completed_retained_shape
#print axioms retained_reads_then_closes
#print axioms retained_final_safe

end ExplicitTokenControl

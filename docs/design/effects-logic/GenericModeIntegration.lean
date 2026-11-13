import GenericLink
import GenericMode
import GenericControlIntegration

/-!
Relates the finite policy mode checker to the separate fixed-mode macro-action
machine. Both models abstract successful completed actions. This file does not
establish action availability, actual replay/close execution, component
contracts, or runtime progress.
-/
namespace GenericModeIntegration

def encode : GenericLink.Use → GenericMode.Event
  | .replay => .replay
  | .close => .close
  | .finish => .finish

def decode : GenericMode.Event → GenericLink.Use
  | .replay => .replay
  | .close => .close
  | .finish => .finish

def encodeMode : GenericLink.Mode → GenericMode.Mode
  | .move => .move
  | .retained => .retained

theorem decode_encode (event : GenericLink.Use) : decode (encode event) = event := by
  cases event <;> rfl

theorem encode_decode (event : GenericMode.Event) : encode (decode event) = event := by
  cases event <;> rfl

theorem decode_encode_trace (events : List GenericLink.Use) :
    (events.map encode).map decode = events := by
  simp [List.map_map, Function.comp_def, decode_encode]

theorem retained_shape_replicate (n : Nat) :
    GenericLink.RetainedShape
      (List.replicate n .replay ++ [.close, .finish]) := by
  induction n with
  | zero => trivial
  | succ n ih => simpa [List.replicate_succ, GenericLink.RetainedShape] using ih

theorem retained_shape_run (events : List GenericLink.Use)
    (shape : GenericLink.RetainedShape events) :
    GenericMode.Run .retained .ready (events.map encode) .done := by
  induction events with
  | nil => simp [GenericLink.RetainedShape] at shape
  | cons first rest ih =>
    cases first with
    | replay =>
      exact .cons .retainedReplay (ih shape)
    | finish => simp [GenericLink.RetainedShape] at shape
    | close =>
      cases rest with
      | nil => simp [GenericLink.RetainedShape] at shape
      | cons next more =>
        cases next with
        | replay => simp [GenericLink.RetainedShape] at shape
        | close => simp [GenericLink.RetainedShape] at shape
        | finish =>
          cases more with
          | nil => exact .cons (.close .retained) (.cons (.finishClosed .retained) (.nil .done))
          | cons first rest => simp [GenericLink.RetainedShape] at shape

theorem retained_run_shape (events : List GenericLink.Use)
    (run : GenericMode.Run .retained .ready (events.map encode) .done) :
    GenericLink.RetainedShape events := by
  obtain ⟨n, eq⟩ := GenericMode.retained_completed_trace_shape run
  have mapped := congrArg (List.map decode) eq
  rw [decode_encode_trace] at mapped
  simp [decode] at mapped
  rw [mapped]
  exact retained_shape_replicate n

/-- A finite trace passes the checker exactly when its translated macro run completes. -/
theorem trace_check_iff_run (mode : GenericLink.Mode) (events : List GenericLink.Use) :
    GenericLink.checkTrace mode events = true ↔
      GenericMode.Run (encodeMode mode) .ready (events.map encode) .done := by
  rw [GenericLink.check_trace_correct]
  cases mode with
  | retained =>
    constructor
    · exact retained_shape_run events
    · exact retained_run_shape events
  | move =>
    constructor
    · intro shape
      rcases shape with replay | close
      · rw [replay]
        exact GenericMode.move_replay_finishes
      · rw [close]
        exact GenericMode.move_close_finishes
    · intro run
      have shape := GenericMode.move_completed_trace_shape run
      rcases shape with replay | close
      · left
        have mapped := congrArg (List.map decode) replay
        rw [decode_encode_trace] at mapped
        exact mapped
      · right
        have mapped := congrArg (List.map decode) close
        rw [decode_encode_trace] at mapped
        exact mapped

/-- Policy checking characterizes every member trace, including arbitrary replay counts. -/
theorem policy_check_iff_runs (mode : GenericLink.Mode) (policy : GenericLink.Language) :
    GenericLink.checkMode mode policy = true ↔
      ∀ events ∈ policy, GenericMode.Run (encodeMode mode) .ready (events.map encode) .done := by
  simp [GenericLink.checkMode, trace_check_iff_run]

theorem covered_demand_run (mode : GenericLink.Mode) (demand policy : GenericLink.Language)
    (covered : ∀ events ∈ demand, events ∈ policy)
    (compatible : GenericLink.checkMode mode policy = true)
    (events : List GenericLink.Use) (member : events ∈ demand) :
    GenericMode.Run (encodeMode mode) .ready (events.map encode) .done :=
  (policy_check_iff_runs mode policy).mp compatible events (covered events member)

/-- Checked syntactic demand produces the corresponding complete abstract mode run. -/
theorem checked_syntactic_demand_run (mode : GenericLink.Mode) (active : GenericDemand.Expr)
    (stack : List GenericDemand.Expr) (policy : GenericLink.Language)
    (checked : GenericControlIntegration.checkCoverage active stack policy = true)
    (compatible : GenericLink.checkMode mode policy = true)
    (events : List GenericDemand.Event) (demanded : GenericDemand.demand active stack events) :
    GenericMode.Run (encodeMode mode) .ready
      ((events.map GenericControlIntegration.encode).map encode) .done := by
  have member : events.map GenericControlIntegration.encode ∈
      GenericControlIntegration.translatedDemand active stack := by
    apply (GenericControlIntegration.translated_correct active stack _).mpr
    rw [GenericControlIntegration.decode_encode_trace]
    exact demanded
  exact covered_demand_run mode (GenericControlIntegration.translatedDemand active stack) policy
    (GenericControlIntegration.checked_translated_coverage active stack policy checked)
    compatible _ member

end GenericModeIntegration

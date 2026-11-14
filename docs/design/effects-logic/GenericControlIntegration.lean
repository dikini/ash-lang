import GenericDemand
import GenericLink

/-!
Adapter between the finite syntactic clause-demand producer and finite policy
checks. Both imported models are abstractions: a replay event denotes a completed
macro action, not the entry, execution or return of an Ash replay. Neither the
translation nor a successful policy check establishes component availability.
-/
namespace GenericControlIntegration

def encode : GenericDemand.Event → GenericLink.Use
  | .replay => .replay
  | .close => .close
  | .finish => .finish

def decode : GenericLink.Use → GenericDemand.Event
  | .replay => .replay
  | .close => .close
  | .finish => .finish

theorem decode_encode (event : GenericDemand.Event) : decode (encode event) = event := by
  cases event <;> rfl

theorem encode_decode (event : GenericLink.Use) : encode (decode event) = event := by
  cases event <;> rfl

theorem decode_encode_trace (trace : List GenericDemand.Event) :
    (trace.map encode).map decode = trace := by
  simp [List.map_map, Function.comp_def, decode_encode]

theorem encode_decode_trace (trace : List GenericLink.Use) :
    (trace.map decode).map encode = trace := by
  simp [List.map_map, Function.comp_def, encode_decode]

def translatedDemand (active : GenericDemand.Expr) (stack : List GenericDemand.Expr) :
    GenericLink.Language :=
  (GenericDemand.enumerateDemand active stack).map (List.map encode)

/-- The adapter neither loses nor adds syntactic demand traces. -/
theorem translated_correct (active : GenericDemand.Expr) (stack : List GenericDemand.Expr)
    (trace : List GenericLink.Use) :
    trace ∈ translatedDemand active stack ↔ GenericDemand.demand active stack (trace.map decode) := by
  constructor
  · intro member
    obtain ⟨source, sourceMember, same⟩ := List.mem_map.mp member
    subst trace
    rw [decode_encode_trace]
    exact (GenericDemand.enumerate_demand_correct active stack source).mp sourceMember
  · intro demanded
    apply List.mem_map.mpr
    refine ⟨trace.map decode, (GenericDemand.enumerate_demand_correct active stack _).mpr demanded, ?_⟩
    exact encode_decode_trace trace

def checkCoverage (active : GenericDemand.Expr) (stack : List GenericDemand.Expr)
    (policy : GenericLink.Language) : Bool :=
  (translatedDemand active stack).all (fun trace ↦ decide (trace ∈ policy))

/-- A successful finite inclusion check covers the producer's syntactic demand. -/
theorem coverage_correct (active : GenericDemand.Expr) (stack : List GenericDemand.Expr)
    (policy : GenericLink.Language) :
    checkCoverage active stack policy = true ↔
      ∀ trace, GenericDemand.demand active stack trace → trace.map encode ∈ policy := by
  simp only [checkCoverage, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro coverage trace demanded
    apply coverage (trace.map encode)
    apply (translated_correct active stack _).mpr
    rw [decode_encode_trace]
    exact demanded
  · intro coverage trace member
    have demanded := (translated_correct active stack trace).mp member
    have accepted := coverage (trace.map decode) demanded
    rw [encode_decode_trace] at accepted
    exact accepted

theorem checked_translated_coverage (active : GenericDemand.Expr)
    (stack : List GenericDemand.Expr) (policy : GenericLink.Language)
    (checked : checkCoverage active stack policy = true) :
    ∀ trace ∈ translatedDemand active stack, trace ∈ policy := by
  intro trace member
  have demanded := (translated_correct active stack trace).mp member
  have accepted := (coverage_correct active stack policy).mp checked (trace.map decode) demanded
  rw [encode_decode_trace] at accepted
  exact accepted

/-- Checked move-mode coverage gives a guard on the original syntactic demand. -/
theorem checked_move_guard (active : GenericDemand.Expr) (stack : List GenericDemand.Expr)
    (policy : GenericLink.Language) (checked : checkCoverage active stack policy = true)
    (compatible : GenericLink.checkMode .move policy = true) (suffix : List GenericDemand.Event)
    (demanded : GenericDemand.demand active stack (.replay :: suffix)) :
    suffix = [.finish] := by
  have translated : GenericLink.Use.replay :: suffix.map encode ∈ translatedDemand active stack := by
    apply (translated_correct active stack _).mpr
    change GenericDemand.demand active stack (.replay :: (suffix.map encode).map decode)
    rw [decode_encode_trace]
    exact demanded
  have encoded := GenericLink.move_compatibility_supplies_guard (translatedDemand active stack)
    policy (checked_translated_coverage active stack policy checked) compatible (suffix.map encode)
    translated
  have decoded : (suffix.map encode).map decode = [GenericDemand.Event.finish] := by
    rw [encoded]
    rfl
  rw [decode_encode_trace] at decoded
  exact decoded

theorem completed_derivative (action : GenericDemand.Action) (stack : List GenericDemand.Expr)
    (tail : List GenericLink.Use) :
    tail ∈ GenericLink.derivative (encode action.event) (translatedDemand (.action action) stack) ↔
      tail ∈ translatedDemand .value stack := by
  rw [GenericLink.mem_derivative, translated_correct, translated_correct]
  cases action with
  | replay =>
      simpa [encode, decode, GenericDemand.Action.event] using
        (GenericDemand.completed_action_derivative .replay stack (tail.map decode))
  | close =>
      simpa [encode, decode, GenericDemand.Action.event] using
        (GenericDemand.completed_action_derivative .close stack (tail.map decode))

def replayClose : GenericLink.Language := [[.replay, .close, .finish]]

theorem replay_close_checks :
    checkCoverage (.action .replay) [.action .close] replayClose = true ∧
    GenericLink.checkMode .retained replayClose = true ∧
    GenericLink.checkMode .move replayClose = false := by
  decide

theorem replay_close_retained_entry :
    GenericLink.PolicyStep
      (.ready (translatedDemand (.action .replay) [.action .close]) replayClose)
      (.running (translatedDemand (.action .replay) [.action .close]) replayClose) := by
  apply GenericLink.PolicyStep.enter (tail := [.close, .finish])
  decide

theorem one_shot_move_entry :
    GenericLink.PolicyStep
      (.ready (translatedDemand (.action .replay) []) GenericLink.oneShot)
      (.moveRunning (translatedDemand (.action .replay) []) GenericLink.oneShot) := by
  apply GenericLink.move_compatible_policy_entry (tail := [.finish])
  · intro trace member
    simp [translatedDemand, GenericDemand.enumerateDemand, GenericDemand.enumerate,
      GenericDemand.enumerateStack, GenericDemand.Action.event, encode, GenericLink.oneShot] at *
    subst trace
    decide
  · decide
  · decide

end GenericControlIntegration

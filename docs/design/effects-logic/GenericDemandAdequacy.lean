import GenericControlIntegration
import GenericReplayIdentity

/-!
Connect reachable toy clause control to the keyed replay model. The producer
includes all syntactic branch choices, so a reachable branch may have strictly
less demand than the ledger's residual of the initial demand. The association
of that residual with a real keyed ledger entry is an explicit premise; no
product-machine invariant establishing the association is asserted here.

A toy completed replay is one atomic, successful action. The separate keyed
entry abstracts only the start of a replay. The theorem does not identify a
particular toy completion with a keyed entry and return, prove component
availability, or cover Ash expressions, substitutions, effects, or nested
capture. The result is a demand and policy guard at a synchronized ready state.
-/

namespace GenericDemandAdequacy

open GenericLink GenericControlIntegration GenericReplayBridge GenericReplayIdentity

/-- A finite residual contains exactly the tails following the supplied prefix. -/
theorem residual_membership (events : List Use) (language : Language) (tail : List Use) :
    tail ∈ residual events language ↔ events ++ tail ∈ language := by
  induction events generalizing language with
  | nil => rfl
  | cons event rest ih =>
    rw [residual, ih, mem_derivative]
    rfl

/-- At any control state reached by successful toy actions, its syntactic
    demand is included in the residual of the initial syntactic demand. -/
theorem reached_demand_in_residual {succeeds : GenericDemand.Action → Prop}
    {initial active : GenericDemand.Expr} {initialStack stack : List GenericDemand.Expr}
    {events : List GenericDemand.Event}
    (path : GenericDemand.Steps succeeds initial initialStack events active stack)
    (trace : List Use) (current : trace ∈ translatedDemand active stack) :
    trace ∈ residual (events.map encode) (translatedDemand initial initialStack) := by
  apply (residual_membership _ _ _).mpr
  apply (translated_correct initial initialStack _).mpr
  have now := (translated_correct active stack trace).mp current
  have before := GenericDemand.path_preserves_demand_under_prefix path _ now
  simpa [List.map_append, List.map_map, Function.comp_def, decode_encode] using before

/-- If the current toy expression is replay, a replay-headed trace belongs to
    the residual stored by a ledger that tracks the initial demand. -/
theorem reached_replay_head {succeeds : GenericDemand.Action → Prop}
    {initial : GenericDemand.Expr} {initialStack stack : List GenericDemand.Expr}
    {events : List GenericDemand.Event}
    (path : GenericDemand.Steps succeeds initial initialStack events (.action .replay) stack) :
    ∃ tail, Use.replay :: tail ∈
      residual (events.map encode) (translatedDemand initial initialStack) := by
  obtain ⟨tail, head⟩ := GenericDemand.action_has_head_independent_of_success .replay stack
  have translated : Use.replay :: tail.map encode ∈ translatedDemand (.action .replay) stack := by
    apply (translated_correct _ _ _).mpr
    change GenericDemand.demand (.action .replay) stack (.replay :: (tail.map encode).map decode)
    rw [decode_encode_trace]
    exact head
  exact ⟨tail.map encode, reached_demand_in_residual path _ translated⟩

/-- A synchronized ready ledger supplies a policy entry guard at an actual
    reachable toy replay expression. Ledger synchronization and component
    readiness/entry remain independent premises. -/
theorem reached_ready_replay_entry
    {Frame Cert Key Capture World Support Reply Answer Owner : Type} [DecidableEq Key]
    {succeeds : GenericDemand.Action → Prop}
    {initial : GenericDemand.Expr} {initialStack stack : List GenericDemand.Expr}
    {events : List GenericDemand.Event}
    (path : GenericDemand.Steps succeeds initial initialStack events (.action .replay) stack)
    (policy : Language)
    (initialCoverage : ∀ trace ∈ translatedDemand initial initialStack, trace ∈ policy)
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (support pending : Support)
    (ledger : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (reply : Reply) (branch : Branch Frame) (clausePrefix outer : List Frame)
    (lookup : ledger subject.key = some (readyEntry subject support
      (residual (events.map encode) (translatedDemand initial initialStack))
      (residual (events.map encode) policy)))
    (sourceBound : SourceBound contract subject support)
    (ready : contract.base.ready support before) (framed : contract.base.framed before)
    (compatible : checkMode subject.mode (residual (events.map encode) policy) = true)
    (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after) :
    let demand := residual (events.map encode) (translatedDemand initial initialStack)
    let remainingPolicy := residual (events.map encode) policy
    let next := put ledger subject.key
      (runningEntry subject pending demand remainingPolicy reply branch clausePrefix outer)
    (∃ tail, Use.replay :: tail ∈ demand) ∧
    Coverage (.ready demand remainingPolicy) ∧
    PolicyStep (.ready demand remainingPolicy) (awaiting subject.mode demand remainingPolicy) ∧
    EntryStep contract subject demand remainingPolicy reply ledger before after next ∧
    next subject.key = some (runningEntry subject pending demand remainingPolicy reply branch clausePrefix outer) := by
  let demand := residual (events.map encode) (translatedDemand initial initialStack)
  let remainingPolicy := residual (events.map encode) policy
  have coverage : Coverage (.ready demand remainingPolicy) :=
    residual_mono (events.map encode) _ _ initialCoverage
  obtain ⟨tail, head⟩ := reached_replay_head path
  have result := entry_preserves_key contract ledger subject support demand remainingPolicy reply before
    branch pending after clausePrefix outer tail lookup sourceBound ready framed entered coverage compatible head
  exact ⟨⟨tail, head⟩, coverage, result.2.2.2.2.2.2.2.2.1, result.1, result.2.1⟩

theorem residual_append (front suffix : List Use) (language : Language) :
    residual (front ++ suffix) language = residual suffix (residual front language) := by
  induction front generalizing language with
  | nil => rfl
  | cons event rest ih => exact ih (derivative event language)

theorem steps_snoc {succeeds : GenericDemand.Action → Prop}
    {initial active after : GenericDemand.Expr}
    {initialStack stack stackAfter : List GenericDemand.Expr}
    {events : List GenericDemand.Event} {label : Option GenericDemand.Action}
    (path : GenericDemand.Steps succeeds initial initialStack events active stack)
    (step : GenericDemand.Step succeeds active stack label after stackAfter) :
    GenericDemand.Steps succeeds initial initialStack
      (events ++ GenericDemand.labelPrefix label) after stackAfter := by
  induction path with
  | refl => simpa using GenericDemand.Steps.cons step (.refl _ _)
  | cons first rest ih =>
    simpa [List.append_assoc] using GenericDemand.Steps.cons first (ih step)

/-- A completed toy replay and a separate retained keyed return keep the
    residual ledger synchronized. This assumes both actions occurred and does
    not identify the toy success premise with component completion. -/
theorem retained_return_resynchronizes
    {Frame Cert Key Capture World Support Reply Answer Owner : Type} [DecidableEq Key]
    {succeeds : GenericDemand.Action → Prop}
    {initial : GenericDemand.Expr} {initialStack stack : List GenericDemand.Expr}
    {events : List GenericDemand.Event}
    (path : GenericDemand.Steps succeeds initial initialStack events (.action .replay) stack)
    (success : succeeds .replay)
    (policy : Language)
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (retained : subject.mode = .retained)
    (reply : Reply) (answer : Answer)
    (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (returnedStep : ReturnStep contract subject
      (residual (events.map encode) (translatedDemand initial initialStack))
      (residual (events.map encode) policy) reply answer ledger before after next) :
    GenericDemand.Steps succeeds initial initialStack (events ++ [.replay]) .value stack ∧
    ∃ support, next subject.key = some (readyEntry subject support
      (residual ((events ++ [GenericDemand.Event.replay]).map encode)
        (translatedDemand initial initialStack))
      (residual ((events ++ [GenericDemand.Event.replay]).map encode) policy)) := by
  constructor
  · simpa [GenericDemand.labelPrefix, GenericDemand.Action.event] using
      steps_snoc path (.completed .replay stack success)
  · cases returnedStep with
    | settle pending support branch clausePrefix outer lookup finished settled =>
      refine ⟨support, ?_⟩
      rw [put_same]
      simp [readyEntry, returnedEntry, returnedPhase, returned, retained, List.map_append,
        encode, residual_append, residual]

/-- Branching can make the current producer strictly smaller than the ledger
    residual; requiring equality would reject a valid synchronized control path. -/
theorem chosen_branch_may_narrow :
    GenericDemand.Steps (fun _ ↦ True)
      (.branch (.action .replay) (.action .close)) [] [] (.action .replay) [] ∧
    [Use.close, .finish] ∈ translatedDemand (.branch (.action .replay) (.action .close)) [] ∧
    [Use.close, .finish] ∉ translatedDemand (.action .replay) [] := by
  constructor
  · exact .cons (.chooseLeft _ _ _) (.refl _ _)
  · constructor <;> decide

/-- The reachability result applies after a completed replay, not only at the
    initial clause. The second replay remains demanded after the first. -/
theorem second_replay_reachable :
    let initial := GenericDemand.Expr.letIn (.action .replay)
      (.letIn (.action .replay) (.action .close))
    GenericDemand.Steps (fun _ ↦ True) initial [] [.replay]
      (.action .replay) [.action .close] ∧
    [Use.replay, .close, .finish] ∈
      residual [.replay] (translatedDemand initial []) := by
  constructor
  · exact .cons (.enterLet _ _ [])
      (.cons (.completed .replay _ trivial)
        (.cons (.returnLet _ []) (.cons (.enterLet _ _ []) (.refl _ _))))
  · decide

end GenericDemandAdequacy

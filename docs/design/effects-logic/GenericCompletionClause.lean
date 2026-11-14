import GenericCompletionInvariant

/-!
Relate the actual toy clause and saved stack to the synchronized ledger during
completion. This model continues to assume abstract replay and close component
relations and is not an Ash simulation or a progress theorem.
-/

namespace GenericCompletionClause

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandAdequacy GenericGuardedProduct GenericProductCompletion GenericCompletionInvariant

variable {Cert Key Capture World Support Reply Answer Owner Obs : Type}

theorem finished_path_stays_finished [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (first : Product Cert Key Capture World Support Reply) (last : Configuration Cert Key Capture World Support Reply)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (path : Steps contract close subject branchRun outer (.finished first) events cleanup last) :
    last = .finished first := by
  cases path with
  | refl => rfl
  | cons step rest => cases step

theorem active_path_projects_toy [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (before after : Product Cert Key Capture World Support Reply)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (path : Steps contract close subject branchRun outer (.active before) events cleanup (.active after)) :
    GenericDemand.Steps (fun _ ↦ True) before.expression before.stack events after.expression after.stack := by
  generalize hstart : Configuration.active before = start at path
  generalize hend : Configuration.active after = finish at path
  induction path generalizing before with
  | refl state =>
    cases hstart
    cases hend
    exact .refl _ _
  | @cons first middle last head tail log logs step rest ih =>
    cases hstart
    cases step with
    | prior raw guard =>
      have next := ih _ rfl hend
      exact GenericDemandControl.toy_steps_append
        (GenericDemandControl.step_projects_toy contract subject branchRun outer raw) next
    | administrativeClosed expression next stack nextStack ledger world support demand policy lookup eval =>
      have continuation := ih _ rfl hend
      exact .cons eval continuation
    | closeCapture stack ledger before after support demand policy log lookup guard head run =>
      have continuation := ih _ rfl hend
      exact .cons (.completed .close stack trivial) continuation
    | finishMoved ledger world support demand policy lookup covered head discharged =>
      have impossible := finished_path_stays_finished contract close subject branchRun outer _ _ _ _ rest
      cases hend.trans impossible
    | finishClosed ledger world support demand policy lookup covered head discharged =>
      have impossible := finished_path_stays_finished contract close subject branchRun outer _ _ _ _ rest
      cases hend.trans impossible

/-- A reached clause's current alternatives are covered by the actual stored
    residual. Branch selection may narrow it, so equality is not asserted. -/
theorem reached_clause_covered [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.active current))
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (entry : Entry GenericDemand.Expr Cert Key Capture Support Reply)
    (lookup : current.state.ledger subject.key = some entry) :
    (∀ trace ∈ translatedDemand current.expression current.stack, trace ∈ (languages entry.policy).1) ∧
    (∀ trace ∈ (languages entry.policy).1, trace ∈ (languages entry.policy).2) := by
  have toy := active_path_projects_toy contract close subject branchRun outer initial current events cleanup path
  have tracked := tracks_completion_path contract close subject branchRun outer initial policy
    (.active current) events cleanup start path
  have same := tracks_lookup subject initial current policy events entry tracked lookup
  constructor
  · intro trace member
    rw [same]
    exact reached_demand_in_residual toy trace member
  · simpa [same] using residual_mono (events.map encode) _ _ covered

def actionUse : GenericDemand.Action → Use
  | .replay => .replay
  | .close => .close

/-- The current action supplies a head in the reached clause's own demand. -/
theorem action_head (action : GenericDemand.Action) (stack : List GenericDemand.Expr) :
    ∃ tail, (actionUse action) :: tail ∈
      translatedDemand (.action action) stack := by
  obtain ⟨tail, head⟩ := GenericDemand.action_has_head_independent_of_success action stack
  refine ⟨tail.map encode, ?_⟩
  apply (translated_correct _ _ _).mpr
  simp only [List.map_cons, decode_encode_trace]
  cases action <;> simpa [actionUse, decode, GenericDemand.Action.event] using head

/-- A reached action has its head and coverage in its actual ready slot. -/
theorem reached_ready_action [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.active current))
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (support : Support) (demand currentPolicy : Language) (action : GenericDemand.Action)
    (atAction : current.expression = .action action)
    (lookup : current.state.ledger subject.key = some (readyEntry subject support demand currentPolicy)) :
    (∀ trace ∈ demand, trace ∈ currentPolicy) ∧
      ∃ tail, (actionUse action) :: tail ∈ demand := by
  have currentCovered := reached_clause_covered contract close subject branchRun outer initial current policy
    events cleanup start path covered _ lookup
  simp [readyEntry, languages] at currentCovered
  refine ⟨currentCovered.2, ?_⟩
  obtain ⟨tail, head⟩ := action_head action current.stack
  rw [atAction] at currentCovered
  exact ⟨tail, currentCovered.1 _ head⟩

/-- At the actual clause boundary the terminal finish head is present in the
    synchronized ledger, including after close or a moved return. -/
theorem reached_finish_head [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.active current))
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (entry : Entry GenericDemand.Expr Cert Key Capture Support Reply)
    (lookup : current.state.ledger subject.key = some entry)
    (atValue : current.expression = .value) (noStack : current.stack = []) :
    [Use.finish] ∈ (languages entry.policy).1 ∧
      (∀ trace ∈ (languages entry.policy).1, trace ∈ (languages entry.policy).2) := by
  have currentCovered := reached_clause_covered contract close subject branchRun outer initial current policy
    events cleanup start path covered entry lookup
  exact ⟨currentCovered.1 _ (by simpa [atValue, noStack] using (show [Use.finish] ∈
    translatedDemand .value [] by decide)), currentCovered.2⟩

/-- Before a replay or close in a retained-shaped trace, only replays can have
    occurred. -/
theorem retained_prefix_only_replays (history : List Use) (action : GenericDemand.Action)
    (tail : List Use) (shape : RetainedShape (history ++ actionUse action :: tail)) :
    ∀ event ∈ history, event = Use.replay := by
  induction history with
  | nil => simp
  | cons event rest ih =>
    cases event with
    | replay =>
      have restShape : RetainedShape (rest ++ actionUse action :: tail) := by
        simpa [RetainedShape] using shape
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨trivial, ih restShape⟩
    | close =>
      cases rest with
      | nil => cases action <;> simp [actionUse, RetainedShape] at shape
      | cons next rest =>
        cases next <;> cases rest <;> cases action <;> simp [actionUse, RetainedShape] at shape
    | finish => simp [RetainedShape] at shape

theorem retained_compatible_after_replays (history : List Use) (policy : Language)
    (onlyReplay : ∀ event ∈ history, event = Use.replay)
    (compatible : checkMode .retained policy = true) :
    checkMode .retained (residual history policy) = true := by
  induction history generalizing policy with
  | nil => simpa [residual] using compatible
  | cons event rest ih =>
    have eventReplay : event = .replay := onlyReplay event (by simp)
    subst event
    have allRest : ∀ e ∈ rest, e = Use.replay := by
      intro e member
      exact onlyReplay e (by simp [member])
    exact ih (derivative .replay policy) allRest (retained_derivative_compatible policy compatible)

theorem move_action_prefix_empty (history : List Use) (action : GenericDemand.Action)
    (tail : List Use) (shape : TraceShape .move (history ++ actionUse action :: tail)) : history = [] := by
  cases history with
  | nil => rfl
  | cons event rest =>
    cases event <;> cases rest <;> cases action <;> simp [TraceShape, actionUse] at shape

/-- For a reached ready replay or close, initial mode compatibility implies
    compatibility of the policy stored at that very slot. -/
theorem reached_ready_mode [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.active current))
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (support : Support) (demand currentPolicy : Language) (action : GenericDemand.Action)
    (atAction : current.expression = .action action)
    (lookup : current.state.ledger subject.key = some (readyEntry subject support demand currentPolicy)) :
    checkMode subject.mode currentPolicy = true := by
  have toy := active_path_projects_toy contract close subject branchRun outer initial current events cleanup path
  have tracked := tracks_completion_path contract close subject branchRun outer initial policy
    (.active current) events cleanup start path
  have same := tracks_lookup subject initial current policy events _ tracked lookup
  simp [readyEntry, languages] at same
  obtain ⟨tail, head⟩ := action_head action current.stack
  have currentHead : actionUse action :: tail ∈ translatedDemand current.expression current.stack := by
    rw [atAction]
    exact head
  have reached := reached_demand_in_residual toy _ currentHead
  have initialHead := (residual_membership (events.map encode)
    (translatedDemand initial.expression initial.stack) (actionUse action :: tail)).mp reached
  have shape := (check_mode_correct subject.mode policy).mp compatible _ (covered _ initialHead)
  cases hm : subject.mode with
  | retained =>
    have onlyReplay := retained_prefix_only_replays (events.map encode) action tail (by simpa [hm, TraceShape] using shape)
    have mode := retained_compatible_after_replays (events.map encode) policy onlyReplay (by simpa [hm] using compatible)
    simpa [same.2, hm] using mode
  | move =>
    have empty := move_action_prefix_empty (events.map encode) action tail (by simpa [hm] using shape)
    have eventsEmpty : events = [] := by simpa using empty
    simpa [same.2, eventsEmpty, hm, residual] using compatible

/-- The complete replay guard follows at every reached active state. The path
    is in the existing guarded completion relation; this does not yet replace
    it with a raw relation or prove that an action is available. -/
theorem reached_replay_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.active current))
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true) : ReplayGuard subject current := by
  intro support demand currentPolicy atReplay lookup
  have ⟨coverage, head⟩ := reached_ready_action contract close subject branchRun outer initial current policy
    events cleanup start path covered support demand currentPolicy .replay atReplay lookup
  have mode := reached_ready_mode contract close subject branchRun outer initial current policy events cleanup
    start path covered compatible support demand currentPolicy .replay atReplay lookup
  exact ⟨⟨coverage, mode⟩, head⟩

/-- At a ready close expression, the same inputs derive its full local guard. -/
theorem reached_close_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.active current))
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (support : Support) (demand currentPolicy : Language)
    (atClose : current.expression = .action .close)
    (lookup : current.state.ledger subject.key = some (readyEntry subject support demand currentPolicy)) :
    ReadyGuard subject.mode demand currentPolicy ∧ ∃ tail, Use.close :: tail ∈ demand := by
  have ⟨coverage, head⟩ := reached_ready_action contract close subject branchRun outer initial current policy
    events cleanup start path covered support demand currentPolicy .close atClose lookup
  have mode := reached_ready_mode contract close subject branchRun outer initial current policy events cleanup
    start path covered compatible support demand currentPolicy .close atClose lookup
  exact ⟨⟨coverage, mode⟩, head⟩

end GenericCompletionClause

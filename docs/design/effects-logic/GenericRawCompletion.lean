import GenericCompletionClause

/-!
Unguarded active completion transitions. Component and close operations remain
premises. Demand and policy guards are removed, so this is a proof device,
not a safe implementation or an Ash execution model.
-/

namespace GenericRawCompletion

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericDemandAdequacy GenericGuardedProduct GenericProductCompletion
open GenericCompletionClause

variable {Cert Key Capture World Support Reply Answer Owner Obs : Type}

inductive Step [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr) :
    Product Cert Key Capture World Support Reply → List GenericDemand.Event → List Obs →
    Product Cert Key Capture World Support Reply → Prop where
  | prior {before after events} (step : GenericDemandControl.Step contract subject branchRun outer before events after) :
      Step contract close subject branchRun outer before events [] after
  | administrativeClosed (expression next : GenericDemand.Expr) (stack nextStack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (closedEntry subject support demand policy))
      (eval : GenericDemand.Step (fun _ ↦ True) expression stack none next nextStack) :
      Step contract close subject branchRun outer
        ⟨expression, stack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩ [] []
        ⟨next, nextStack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed nextStack outer⟩⟩
  | closeCapture (stack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (before after : World)
      (support : Support) (demand policy : Language) (log : List Obs)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (run : close.run subject.key subject.capture support before log after) :
      Step contract close subject branchRun outer
        ⟨.action .close, stack, ⟨ledger, before,
          GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩ [.close] log
        ⟨.value, stack,
          ⟨put ledger subject.key (closedEntry subject support
              (derivative .close demand) (derivative .close policy)), after,
            GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩

inductive Steps [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr) :
    Product Cert Key Capture World Support Reply → List GenericDemand.Event →
    Product Cert Key Capture World Support Reply → Prop where
  | refl (state) : Steps contract close subject branchRun outer state [] state
  | cons {first middle last events rest log}
      (step : Step contract close subject branchRun outer first events log middle)
      (tail : Steps contract close subject branchRun outer middle rest last) :
      Steps contract close subject branchRun outer first (events ++ rest) last

theorem step_projects_toy [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {before after events log} (step : Step contract close subject branchRun outer before events log after) :
    GenericDemand.Steps (fun _ ↦ True) before.expression before.stack events after.expression after.stack := by
  cases step with
  | prior prior => exact GenericDemandControl.step_projects_toy contract subject branchRun outer prior
  | administrativeClosed _ next _ nextStack _ _ _ _ _ _ eval =>
    exact .cons eval (.refl next nextStack)
  | closeCapture stack =>
    exact .cons (.completed .close stack trivial) (.refl _ _)

theorem steps_project_toy [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {before after events} (steps : Steps contract close subject branchRun outer before events after) :
    GenericDemand.Steps (fun _ ↦ True) before.expression before.stack events after.expression after.stack := by
  induction steps with
  | refl => exact .refl _ _
  | cons step rest ih =>
    exact toy_steps_append (step_projects_toy contract close subject branchRun outer step) ih

theorem tracks_step [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Product Cert Key Capture World Support Reply) (policy : Language)
    (history events : List GenericDemand.Event) (log : List Obs)
    (tracked : Tracks subject initial policy history before)
    (step : Step contract close subject branchRun outer before events log after) :
    Tracks subject initial policy (history ++ events) after := by
  cases step with
  | prior prior =>
    exact GenericGuardedProduct.tracks_step contract subject branchRun outer initial
      _ _ policy history _ tracked prior
  | administrativeClosed => simpa [Tracks] using tracked
  | closeCapture stack ledger before after support demand currentPolicy log lookup run =>
    have same := tracks_lookup subject initial _ policy history _ tracked lookup
    simp [readyEntry, languages] at same
    refine ⟨closedEntry subject support (derivative .close demand) (derivative .close currentPolicy),
      put_same _ _ _, rfl, ?_⟩
    simp [closedEntry, languages, List.map_append, encode, residual_append, residual, ← same.1, ← same.2]

theorem tracks_path [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (path : Steps contract close subject branchRun outer before events after) :
    ∀ history, Tracks subject initial policy history before →
      Tracks subject initial policy (history ++ events) after := by
  induction path with
  | refl => intro history tracked; simpa using tracked
  | @cons first middle last head tail log step rest ih =>
    intro history tracked
    have advanced := tracks_step contract close subject branchRun outer initial first middle policy
      history head log tracked step
    simpa [List.append_assoc] using ih (history ++ head) advanced

/-- A close guard follows from raw reachability, initial coverage, and a
    separately supplied current mode check. No guarded transition is used. -/
theorem reached_close_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (support : Support) (demand currentPolicy : Language)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (expression : current.expression = .action .close)
    (lookup : current.state.ledger subject.key = some (readyEntry subject support demand currentPolicy))
    (compatible : checkMode subject.mode currentPolicy = true) :
    ReadyGuard subject.mode demand currentPolicy ∧ ∃ tail, Use.close :: tail ∈ demand := by
  have tracked := tracks_path contract close subject branchRun outer initial initial current policy events path [] start
  have same := tracks_lookup subject initial current policy events _ (by simpa using tracked) lookup
  simp [readyEntry, languages] at same
  have toy := steps_project_toy contract close subject branchRun outer path
  rw [expression] at toy
  obtain ⟨tail, head⟩ := GenericDemand.action_has_head_independent_of_success .close current.stack
  have translated : Use.close :: tail.map encode ∈ translatedDemand (.action .close) current.stack := by
    apply (translated_correct _ _ _).mpr
    change GenericDemand.demand (.action .close) current.stack (.close :: (tail.map encode).map decode)
    rw [decode_encode_trace]
    exact head
  have reached := reached_demand_in_residual toy _ translated
  refine ⟨⟨?_, compatible⟩, tail.map encode, ?_⟩
  · simpa [same.1, same.2] using residual_mono (events.map encode) _ _ covered
  · simpa [same.1] using reached

/-- At the toy clause boundary, raw reachability derives the finish head and
    coverage for either consumed or closed stored policy state. -/
theorem reached_finish_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (entry : Entry GenericDemand.Expr Cert Key Capture Support Reply)
    (demand currentPolicy : Language)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (expression : current.expression = .value) (stack : current.stack = [])
    (lookup : current.state.ledger subject.key = some entry)
    (entryLanguages : languages entry.policy = (demand, currentPolicy)) :
    (∀ trace ∈ demand, trace ∈ currentPolicy) ∧ [Use.finish] ∈ demand := by
  have tracked := tracks_path contract close subject branchRun outer initial initial current policy events path [] start
  have same := tracks_lookup subject initial current policy events _ (by simpa using tracked) lookup
  rw [entryLanguages] at same
  have demandSame : demand = residual (events.map encode)
      (translatedDemand initial.expression initial.stack) := congrArg Prod.fst same
  have policySame : currentPolicy = residual (events.map encode) policy := congrArg Prod.snd same
  have toy := steps_project_toy contract close subject branchRun outer path
  rw [expression, stack] at toy
  have translated : [Use.finish] ∈ translatedDemand .value [] := by decide
  have reached := reached_demand_in_residual toy _ translated
  constructor
  · simpa [demandSame, policySame] using residual_mono (events.map encode) _ _ covered
  · simpa [demandSame] using reached

/-- Initial mode compatibility is preserved at a raw-reachable ready action. -/
theorem reached_ready_mode [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (support : Support) (demand currentPolicy : Language)
    (action : GenericDemand.Action)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (expression : current.expression = .action action)
    (lookup : current.state.ledger subject.key = some (readyEntry subject support demand currentPolicy)) :
    checkMode subject.mode currentPolicy = true := by
  have toy := steps_project_toy contract close subject branchRun outer path
  have tracked := tracks_path contract close subject branchRun outer initial initial current policy events path [] start
  have same := tracks_lookup subject initial current policy events _ (by simpa using tracked) lookup
  simp [readyEntry, languages] at same
  obtain ⟨tail, head⟩ := action_head action current.stack
  have currentHead : actionUse action :: tail ∈ translatedDemand current.expression current.stack := by
    rw [expression]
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

/-- A raw-reachable replay has the complete policy guard. -/
theorem reached_replay_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true) : ReplayGuard subject current := by
  intro support demand currentPolicy atReplay lookup
  have tracked := tracks_path contract close subject branchRun outer initial initial current policy events path [] start
  have same := tracks_lookup subject initial current policy events _ (by simpa using tracked) lookup
  simp [readyEntry, languages] at same
  have toy := steps_project_toy contract close subject branchRun outer path
  rw [atReplay] at toy
  obtain ⟨tail, head⟩ := reached_replay_head toy
  have mode := reached_ready_mode contract close subject branchRun outer initial current policy events
    support demand currentPolicy .replay start path covered compatible atReplay lookup
  refine ⟨⟨?_, mode⟩, tail, ?_⟩
  · simpa [same.1, same.2] using residual_mono (events.map encode) _ _ covered
  · simpa [same.1] using head

/-- A raw-reachable close has the complete policy guard. -/
theorem reached_close_guard_from_initial [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (support : Support) (demand currentPolicy : Language)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (expression : current.expression = .action .close)
    (lookup : current.state.ledger subject.key = some (readyEntry subject support demand currentPolicy)) :
    ReadyGuard subject.mode demand currentPolicy ∧ ∃ tail, Use.close :: tail ∈ demand := by
  have mode := reached_ready_mode contract close subject branchRun outer initial current policy events
    support demand currentPolicy .close start path covered compatible expression lookup
  exact reached_close_guard contract close subject branchRun outer initial current policy events
    support demand currentPolicy start path covered expression lookup mode

theorem steps_append [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {first middle last : Product Cert Key Capture World Support Reply} {head tail}
    (left : Steps contract close subject branchRun outer first head middle)
    (right : Steps contract close subject branchRun outer middle tail last) :
    Steps contract close subject branchRun outer first (head ++ tail) last := by
  induction left with
  | refl => exact right
  | cons step rest ih => simpa [List.append_assoc] using Steps.cons step (ih right)

/-- Each raw step after a raw-reachable prefix satisfies the guarded rule. -/
theorem reached_step_lifts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Product Cert Key Capture World Support Reply) (policy : Language)
    (history events : List GenericDemand.Event) (log : List Obs)
    (start : Tracks subject initial policy [] initial)
    (past : Steps contract close subject branchRun outer initial history before)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (step : Step contract close subject branchRun outer before events log after) :
    GenericProductCompletion.Step contract close subject branchRun outer
      (.active before) events log (.active after) := by
  cases step with
  | prior raw =>
    exact .prior raw (reached_replay_guard contract close subject branchRun outer initial _ policy
      history start past covered compatible)
  | administrativeClosed expression next stack nextStack ledger world support demand currentPolicy lookup eval =>
    exact .administrativeClosed expression next stack nextStack ledger world support demand currentPolicy lookup eval
  | closeCapture stack ledger before after support demand currentPolicy log lookup run =>
    have guard := reached_close_guard_from_initial contract close subject branchRun outer initial _ policy
      history support demand currentPolicy start past covered compatible rfl lookup
    exact .closeCapture stack ledger before after support demand currentPolicy log lookup guard.1 guard.2 run

/-- Every finite raw active path lifts to the guarded product, retaining some
    ordered cleanup log. Raw finish is not part of this relation. -/
theorem reached_path_lifts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (path : Steps contract close subject branchRun outer before events after) :
    ∀ history, Steps contract close subject branchRun outer initial history before →
      ∃ log, GenericProductCompletion.Steps contract close subject branchRun outer
        (.active before) events log (.active after) := by
  induction path with
  | refl => intro history past; exact ⟨[], .refl _⟩
  | @cons first middle last head tail log step rest ih =>
    intro history past
    have guarded := reached_step_lifts contract close subject branchRun outer initial first middle policy
      history head log start past covered compatible step
    have singleton : Steps contract close subject branchRun outer first head middle := by
      simpa using Steps.cons step (Steps.refl middle)
    have nextPrefix := steps_append contract close subject branchRun outer past singleton
    obtain ⟨tailLog, guardedTail⟩ := ih (history ++ head) nextPrefix
    exact ⟨log ++ tailLog, .cons guarded guardedTail⟩

theorem initial_path_lifts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial after : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (path : Steps contract close subject branchRun outer initial events after) :
    ∃ log, GenericProductCompletion.Steps contract close subject branchRun outer
      (.active initial) events log (.active after) :=
  reached_path_lifts contract close subject branchRun outer initial initial after policy events
    start covered compatible path [] (.refl initial)

end GenericRawCompletion

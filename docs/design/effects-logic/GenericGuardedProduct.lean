import GenericDemandControl

/-!
A history-indexed invariant and entry guard for the existing toy product.
The history records completed actions, not replay entry or branch completion.
This concerns the supplied one-key toy machine and its abstract component
relations: it is not an evaluator or an Ash preservation/simulation proof.
-/

namespace GenericGuardedProduct

open GenericLink GenericReplayBridge GenericReplayIdentity GenericDemandAdequacy GenericControlIntegration
open GenericDemandControl

variable {Cert Key Capture World Support Reply Answer Owner : Type}

def languages : PolicyState → Language × Language
  | .ready d p | .running d p | .moveRunning d p | .consumed d p | .closed d p => (d, p)
  | .done => ([], [])

def Tracks (subject : Subject Key Capture Cert) (initial : Machine Cert Key Capture World Support Reply)
    (policy : Language) (events : List GenericDemand.Event)
    (current : Machine Cert Key Capture World Support Reply) : Prop :=
  ∃ entry, current.state.ledger subject.key = some entry ∧ entry.subject = subject ∧
    languages entry.policy =
      (residual (events.map encode) (translatedDemand initial.expression initial.stack),
        residual (events.map encode) policy)

theorem tracks_lookup (subject : Subject Key Capture Cert)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (entry : Entry GenericDemand.Expr Cert Key Capture Support Reply)
    (tracked : Tracks subject initial policy events current)
    (lookup : current.state.ledger subject.key = some entry) :
    languages entry.policy =
      (residual (events.map encode) (translatedDemand initial.expression initial.stack),
        residual (events.map encode) policy) := by
  obtain ⟨other, found, _, agrees⟩ := tracked
  have equal : other = entry := Option.some.inj (found.symm.trans lookup)
  simpa [equal] using agrees

theorem tracks_step [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events label : List GenericDemand.Event)
    (tracked : Tracks subject initial policy events before)
    (step : Step contract subject branchRun outer before label after) :
    Tracks subject initial policy (events ++ label) after := by
  cases step with
  | administrative expression next stack nextStack ledger world support demand currentPolicy lookup eval =>
    simpa [Tracks] using tracked
  | administrativeConsumed expression next stack nextStack ledger world support demand currentPolicy lookup eval =>
    simpa [Tracks] using tracked
  | replayEnter stack ledger before after support pending demand currentPolicy reply branch lookup entered =>
    have same := tracks_lookup subject initial _ policy events _ tracked lookup
    refine ⟨runningEntry subject pending demand currentPolicy reply branch stack outer, put_same _ _ _, rfl, ?_⟩
    cases hm : subject.mode <;> simpa [readyEntry, runningEntry, awaiting, languages, hm] using same
  | branchDone stack ledger before after pending demand currentPolicy reply branch lookup run finished =>
    simpa [Tracks] using tracked
  | replayReturn stack ledger before after pending remaining demand currentPolicy reply answer branch lookup finished settled =>
    have same := tracks_lookup subject initial _ policy events _ tracked lookup
    refine ⟨returnedEntry subject remaining demand currentPolicy, put_same _ _ _, rfl, ?_⟩
    cases hm : subject.mode <;>
      simp [runningEntry, awaiting, languages, hm] at same <;>
      simp [returnedEntry, returned, languages, hm, List.map_append, encode, residual_append, residual, ← same.1, ← same.2]

theorem tracks_path_from [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (path : Steps contract subject branchRun outer before events after) :
    ∀ history, Tracks subject initial policy history before →
      Tracks subject initial policy (history ++ events) after := by
  induction path with
  | refl => intro history tracked; simpa using tracked
  | @cons first middle last head tail step rest ih =>
    intro history tracked
    have advanced := tracks_step contract subject branchRun outer initial first middle policy history head tracked step
    simpa [List.append_assoc] using ih (history ++ head) advanced

theorem tracks_path [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer initial events current) :
    Tracks subject initial policy events current := by
  simpa using tracks_path_from contract subject branchRun outer initial initial current policy events path [] start

/-- A replay at a ready slot is permitted only when the policy machine can enter.
    The check applies to the actual expression, keyed lookup and subject mode. -/
def EntryGuard (subject : Subject Key Capture Cert)
    (current : Machine Cert Key Capture World Support Reply) : Prop :=
  ∀ support demand policy,
    current.expression = .action .replay →
    current.state.ledger subject.key = some (readyEntry subject support demand policy) →
    PolicyStep (.ready demand policy) (awaiting subject.mode demand policy)

/-- This is a restriction of the existing product transition. It adds no
    component availability or branch progress assumptions. -/
inductive GuardedStep [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr) :
    Machine Cert Key Capture World Support Reply → List GenericDemand.Event →
      Machine Cert Key Capture World Support Reply → Prop where
  | guarded {before label after}
      (raw : Step contract subject branchRun outer before label after)
      (guard : EntryGuard subject before) :
      GuardedStep contract subject branchRun outer before label after

/-- The exact stored residual follows from the initial slot and the actual
    product path. At a ready replay, coverage and the mode check then derive
    the guard; the guard is not a premise. -/
theorem reached_entry_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode (residual (events.map encode) policy) = true) :
    EntryGuard subject current := by
  intro support demand currentPolicy atReplay lookup
  have track := tracks_path contract subject branchRun outer initial current policy events start path
  have same := tracks_lookup subject initial current policy events _ track lookup
  simp [readyEntry, languages] at same
  have toy := steps_project_toy contract subject branchRun outer path
  rw [atReplay] at toy
  obtain ⟨tail, head⟩ := reached_replay_head toy
  have coverage : Coverage (.ready demand currentPolicy) := by
    simpa [Coverage, same.1, same.2] using residual_mono (events.map encode) _ _ covered
  have mode : checkMode subject.mode currentPolicy = true := by simpa [same.2] using compatible
  apply policy_entry subject.mode demand currentPolicy tail coverage mode
  simpa [same.1] using head

/-- Guarded paths remain raw paths, so the history invariant is inherited. -/
inductive GuardedSteps [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr) :
    Machine Cert Key Capture World Support Reply → List GenericDemand.Event →
      Machine Cert Key Capture World Support Reply → Prop where
  | refl (state) : GuardedSteps contract subject branchRun outer state [] state
  | cons {first middle last head tail}
      (step : GuardedStep contract subject branchRun outer first head middle)
      (rest : GuardedSteps contract subject branchRun outer middle tail last) :
      GuardedSteps contract subject branchRun outer first (head ++ tail) last

theorem guarded_path_is_raw [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {initial current : Machine Cert Key Capture World Support Reply} {events : List GenericDemand.Event}
    (path : GuardedSteps contract subject branchRun outer initial events current) :
    Steps contract subject branchRun outer initial events current := by
  induction path with
  | refl => exact .refl _
  | cons step rest ih =>
    cases step with
    | guarded raw guard => exact .cons raw ih

theorem guarded_path_tracks [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : GuardedSteps contract subject branchRun outer initial events current) :
    Tracks subject initial policy events current :=
  tracks_path contract subject branchRun outer initial current policy events start
    (guarded_path_is_raw contract subject branchRun outer path)

theorem initial_tracks (subject : Subject Key Capture Cert)
    (initial : Machine Cert Key Capture World Support Reply) (support : Support) (policy : Language)
    (lookup : initial.state.ledger subject.key = some
      (readyEntry subject support (translatedDemand initial.expression initial.stack) policy)) :
    Tracks subject initial policy [] initial := by
  exact ⟨_, lookup, rfl, rfl⟩

theorem coverage_languages (state : PolicyState) :
    Coverage state ↔ ∀ trace ∈ (languages state).1, trace ∈ (languages state).2 := by
  cases state <;> simp [Coverage, languages]

/-- Every reached ledger slot retains coverage, including the intermediate
    running states. This proves only inclusion, not progress or availability. -/
theorem reached_slot_covered [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy) :
    ∃ entry, current.state.ledger subject.key = some entry ∧ Coverage entry.policy := by
  obtain ⟨entry, lookup, _, same⟩ :=
    tracks_path contract subject branchRun outer initial current policy events start path
  refine ⟨entry, lookup, (coverage_languages entry.policy).mpr ?_⟩
  simpa [same] using residual_mono (events.map encode) _ _ covered

/-- The product only emits a completed replay, never close or finish. -/
theorem product_label_shape [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {before after : Machine Cert Key Capture World Support Reply} {label : List GenericDemand.Event}
    (step : Step contract subject branchRun outer before label after) :
    label = [] ∨ label = [.replay] := by
  cases step <;> simp

/-- Retained compatibility survives every product path. This uses the fact
    that replay is the only event currently emitted, not a close theorem. -/
theorem retained_compatibility_from [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (before after : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (path : Steps contract subject branchRun outer before events after) :
    ∀ history, checkMode .retained (residual (history.map encode) policy) = true →
      checkMode .retained (residual ((history ++ events).map encode) policy) = true := by
  induction path with
  | refl => intro history compatible; simpa using compatible
  | @cons first middle last head tail step rest ih =>
    intro history compatible
    have shape := product_label_shape contract subject branchRun outer step
    have advance : checkMode .retained (residual ((history ++ head).map encode) policy) = true := by
      rcases shape with empty | replay
      · simpa [empty] using compatible
      · have next := retained_derivative_compatible (residual (history.map encode) policy) compatible
        simpa [replay, List.map_append, encode, residual_append, residual] using next
    simpa [List.append_assoc] using ih (history ++ head) advance

theorem retained_reached_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (retained : subject.mode = .retained)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode .retained policy = true) : EntryGuard subject current := by
  have currentMode : checkMode subject.mode (residual (events.map encode) policy) = true := by
    simpa [retained] using
      retained_compatibility_from contract subject branchRun outer initial current policy events path [] compatible
  exact reached_entry_guard contract subject branchRun outer initial current policy events start path covered currentMode

/-- A move-shaped complete trace cannot have a replay after any prefix. -/
theorem move_replay_prefix_empty (history tail : List Use)
    (shape : TraceShape .move (history ++ .replay :: tail)) : history = [] := by
  cases history with
  | nil => rfl
  | cons event rest =>
    cases event <;> cases rest <;> simp [TraceShape] at shape

/-- For a move subject, initial coverage and compatibility prevent a later
    ready replay: a demanded replay in the reached clause implies no replay
    event has completed yet. Consumed administrative work may still proceed. -/
theorem move_reached_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (move : subject.mode = .move)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode .move policy = true) : EntryGuard subject current := by
  intro support demand currentPolicy atReplay lookup
  have toy := steps_project_toy contract subject branchRun outer path
  rw [atReplay] at toy
  obtain ⟨tail, head⟩ := reached_replay_head toy
  have initialMember := (residual_membership (events.map encode)
    (translatedDemand initial.expression initial.stack) (.replay :: tail)).mp head
  have shape := (check_mode_correct .move policy).mp compatible
    ((events.map encode) ++ .replay :: tail) (covered _ initialMember)
  have mappedEmpty := move_replay_prefix_empty (events.map encode) tail shape
  have eventsEmpty : events = [] := by simpa using mappedEmpty
  have modeNow : checkMode subject.mode (residual (events.map encode) policy) = true := by
    simpa [eventsEmpty, move, residual] using compatible
  exact reached_entry_guard contract subject branchRun outer initial current policy events start path covered
    modeNow support demand currentPolicy atReplay lookup

/-- Either fixed mode supplies the guard at every reached toy-product state. -/
theorem reachable_entry_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true) : EntryGuard subject current := by
  cases hm : subject.mode with
  | move =>
    exact move_reached_guard contract subject hm branchRun outer initial current policy events start path covered
      (by simpa [hm] using compatible)
  | retained =>
    exact retained_reached_guard contract subject hm branchRun outer initial current policy events start path covered
      (by simpa [hm] using compatible)

theorem append_raw_paths [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {first middle last : Machine Cert Key Capture World Support Reply} {front back : List GenericDemand.Event}
    (left : Steps contract subject branchRun outer first front middle)
    (right : Steps contract subject branchRun outer middle back last) :
    Steps contract subject branchRun outer first (front ++ back) last := by
  induction left with
  | refl => simpa using right
  | cons step rest ih => simpa [List.append_assoc] using Steps.cons step (ih right)

/-- Starting from the initial synchronized and covered slot, every raw product
    execution already meets the new entry guard at each reached transition. -/
theorem reachable_raw_path_is_guarded [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial before after : Machine Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract subject branchRun outer before events after)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true) :
    ∀ history, Steps contract subject branchRun outer initial history before →
      GuardedSteps contract subject branchRun outer before events after := by
  induction path with
  | refl => intro history past; exact .refl _
  | @cons first middle last head tail step rest ih =>
    intro history past
    have guard := reachable_entry_guard contract subject branchRun outer initial first policy history
      start past covered compatible
    have next : Steps contract subject branchRun outer initial (history ++ head) middle := by
      simpa using append_raw_paths contract subject branchRun outer past (Steps.cons step (Steps.refl _))
    exact .cons (.guarded step guard) (ih (history ++ head) next)

def badDemand : Language := [[.close, .finish]]
def badLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ ↦ none) () (readyEntry unitSubject () badDemand badDemand)
def badBefore : Machine Unit Unit Unit Unit Unit Unit :=
  ⟨.action .replay, [], ⟨badLedger, (),
    GenericControlOwnership.clauseControl () .ready [] []⟩⟩
def badAfter : Machine Unit Unit Unit Unit Unit Unit :=
  ⟨.action .replay, [], ⟨put badLedger ()
    (runningEntry unitSubject () badDemand badDemand () unitBranch [] []), (),
    GenericControlOwnership.runningControl () unitBranch [] []⟩⟩

/-- A stale demand with no replay head can still enter using the old raw
    relation. The guarded relation rejects this particular transition. -/
theorem raw_entry_can_bypass_policy :
    Step unitKeyed unitSubject (fun _ _ _ ↦ True) [] badBefore [] badAfter ∧
    ¬ GuardedStep unitKeyed unitSubject (fun _ _ _ ↦ True) [] badBefore [] badAfter := by
  constructor
  · exact .replayEnter [] badLedger () () () () badDemand badDemand () unitBranch (put_same _ _ _) rfl
  · intro guarded
    cases guarded with
    | guarded raw guard =>
      have lookup : badBefore.state.ledger unitSubject.key =
          some (readyEntry unitSubject () badDemand badDemand) := by
        simp [badBefore, badLedger, unitSubject, put]
      have forbidden := guard () badDemand badDemand rfl lookup
      cases forbidden with
      | enter demanded => simp [badDemand] at demanded

end GenericGuardedProduct

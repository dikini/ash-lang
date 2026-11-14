import GenericGuardedProduct
import GenericProductCompletion

/-!
History-indexed tracking through the existing bounded completion product.
A finished slot has no stored policy language, so its invariant records that
both initial languages admit the completed trace, rather than equating the
slot to their residuals. Component availability, cleanup internals, answer
values, nested capture, Ash syntax and simulation remain outside this model.
-/

namespace GenericCompletionInvariant

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandAdequacy GenericGuardedProduct GenericProductCompletion

variable {Cert Key Capture World Support Reply Answer Owner Obs : Type}

def TracksCompletion (subject : Subject Key Capture Cert)
    (initial : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (current : Configuration Cert Key Capture World Support Reply) : Prop :=
  match current with
  | .active machine => Tracks subject initial policy events machine
  | .finished machine =>
    (∃ support, machine.state.ledger subject.key = some (doneEntry subject support)) ∧
    [] ∈ residual (events.map encode) (translatedDemand initial.expression initial.stack) ∧
    [] ∈ residual (events.map encode) policy

theorem tracks_completion_step [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial : Product Cert Key Capture World Support Reply) (policy : Language)
    (before after : Configuration Cert Key Capture World Support Reply)
    (events label : List GenericDemand.Event) (cleanup : List Obs)
    (tracked : TracksCompletion subject initial policy events before)
    (step : Step contract close subject branchRun outer before label cleanup after) :
    TracksCompletion subject initial policy (events ++ label) after := by
  cases step with
  | prior raw guard =>
    exact tracks_step contract subject branchRun outer initial _ _ policy events _ tracked raw
  | administrativeClosed expression next stack nextStack ledger world support demand currentPolicy lookup eval =>
    simpa [TracksCompletion, Tracks] using tracked
  | closeCapture stack ledger before after support demand currentPolicy log lookup guard head run =>
    have same := tracks_lookup subject initial _ policy events _ tracked lookup
    simp [readyEntry, languages] at same
    refine ⟨closedEntry subject support (derivative .close demand) (derivative .close currentPolicy),
      put_same _ _ _, rfl, ?_⟩
    simp [closedEntry, languages, List.map_append, encode, residual_append, residual, ← same.1, ← same.2]
  | finishMoved ledger world support demand currentPolicy lookup covered head discharged =>
    have same := tracks_lookup subject initial _ policy events _ tracked lookup
    simp [consumedEntry, languages] at same
    refine ⟨⟨support, put_same _ _ _⟩, ?_, ?_⟩
    · simpa [List.map_append, encode, residual_append, residual, ← same.1, mem_derivative] using head
    · have accepted := covered _ head
      simpa [List.map_append, encode, residual_append, residual, ← same.2, mem_derivative] using accepted
  | finishClosed ledger world support demand currentPolicy lookup covered head discharged =>
    have same := tracks_lookup subject initial _ policy events _ tracked lookup
    simp [closedEntry, languages] at same
    refine ⟨⟨support, put_same _ _ _⟩, ?_, ?_⟩
    · simpa [List.map_append, encode, residual_append, residual, ← same.1, mem_derivative] using head
    · have accepted := covered _ head
      simpa [List.map_append, encode, residual_append, residual, ← same.2, mem_derivative] using accepted

theorem tracks_completion_path_from [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial : Product Cert Key Capture World Support Reply) (policy : Language)
    (before after : Configuration Cert Key Capture World Support Reply)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (path : Steps contract close subject branchRun outer before events cleanup after) :
    ∀ history, TracksCompletion subject initial policy history before →
      TracksCompletion subject initial policy (history ++ events) after := by
  induction path with
  | refl => intro history tracked; simpa using tracked
  | @cons first middle last head tail log logs step rest ih =>
    intro history tracked
    have advance := tracks_completion_step contract close subject branchRun outer initial policy
      first middle history head log tracked step
    simpa [List.append_assoc] using ih (history ++ head) advance

theorem tracks_completion_path [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial : Product Cert Key Capture World Support Reply) (policy : Language)
    (current : Configuration Cert Key Capture World Support Reply)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup current) :
    TracksCompletion subject initial policy events current := by
  simpa using tracks_completion_path_from contract close subject branchRun outer initial policy
    (.active initial) current events cleanup path [] start

/-- A completed history is accepted by both the produced demand and the policy. -/
theorem completed_trace_accepted [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial final : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event) (cleanup : List Obs)
    (start : Tracks subject initial policy [] initial)
    (path : Steps contract close subject branchRun outer (.active initial) events cleanup (.finished final)) :
    (events.map encode) ∈ translatedDemand initial.expression initial.stack ∧
    (events.map encode) ∈ policy := by
  have tracked := tracks_completion_path contract close subject branchRun outer initial policy
    (.finished final) events cleanup start path
  obtain ⟨_, demand, permitted⟩ := tracked
  constructor <;> simpa using (residual_membership (events.map encode) _ []).mp (by assumption)

/-- The earlier guard carries only a PolicyStep. Completion demands coverage,
    mode compatibility and the actual replay-headed demand in addition. -/
theorem completion_guard_implies_policy_guard (subject : Subject Key Capture Cert)
    (machine : Product Cert Key Capture World Support Reply)
    (guard : ReplayGuard subject machine) : EntryGuard subject machine := by
  intro support demand policy expression lookup
  obtain ⟨⟨coverage, mode⟩, tail, head⟩ := guard support demand policy expression lookup
  exact policy_entry subject.mode demand policy tail coverage mode head

/-- From initial synchronized evidence, a replay-only product prefix establishes
    the stronger completion guard at every reached ready replay. This uses the
    actual toy clause path, not merely a head in an unrelated stored language. -/
theorem replay_prefix_completion_guard [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : GenericDemandControl.Steps contract subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true) : ReplayGuard subject current := by
  intro support demand currentPolicy atReplay lookup
  have tracked := tracks_path contract subject branchRun outer initial current policy events start path
  have same := tracks_lookup subject initial current policy events _ tracked lookup
  simp [readyEntry, languages] at same
  have toy := GenericDemandControl.steps_project_toy contract subject branchRun outer path
  rw [atReplay] at toy
  obtain ⟨tail, head⟩ := reached_replay_head toy
  have coverage : ∀ trace ∈ demand, trace ∈ currentPolicy := by
    simpa [same.1, same.2] using residual_mono (events.map encode) _ _ covered
  have mode : checkMode subject.mode currentPolicy = true := by
    cases hm : subject.mode with
    | retained =>
      have next := retained_compatibility_from contract subject branchRun outer initial current policy events
        path [] (by simpa [hm, residual] using compatible)
      simpa [same.2, hm] using next
    | move =>
      have initialMember := (residual_membership (events.map encode)
        (translatedDemand initial.expression initial.stack) (.replay :: tail)).mp head
      have shape := (check_mode_correct .move policy).mp (by simpa [hm] using compatible)
        ((events.map encode) ++ .replay :: tail) (covered _ initialMember)
      have mappedEmpty := move_replay_prefix_empty (events.map encode) tail shape
      have eventsEmpty : events = [] := by simpa using mappedEmpty
      simpa [same.2, eventsEmpty, hm, residual] using compatible
  exact ⟨⟨coverage, mode⟩, tail, by simpa [same.1] using head⟩

end GenericCompletionInvariant

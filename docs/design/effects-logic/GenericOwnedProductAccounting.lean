import GenericOwnedProductProvenance
import GenericProductCleanupAccounting

/-!
A completed product path using the owned cleanup contract has lifecycle
accounting and, with retained-compatible initial policy tracking, an accepted
use trace. These are finite-path safety results. Owner preservation through
replay, request-context extraction, progress, reference validity, and any
relation to the Ash interpreter remain separate assumptions or obligations.
-/

namespace GenericOwnedProductAccounting

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericGuardedProduct GenericProductCompletion
open GenericCleanupMicrosteps GenericOwnedCleanup GenericProductCleanupAccounting

variable {Owner Frame Capture Ref Evidence AuthorityState Key Support Request Effect : Type}
variable {Cert Reply Answer : Type}

theorem owned_step_counts [DecidableEq Owner] [DecidableEq Key]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence AuthorityState Key Support Request) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Request →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Request → Prop)
    (outer : List GenericDemand.Expr) {before after events log}
    (step : GenericProductCompletion.Step contract (closeContract ownerOf allowed) subject branchRun outer
      before events log after) :
    startCount log = closeCount events ∧ finishCount log = closeCount events := by
  cases step with
  | prior prior guard =>
    have shape := product_label_shape contract subject branchRun outer prior
    rcases shape with h | h <;> simp [h, closeCount, startCount, finishCount]
  | administrativeClosed => simp [closeCount, startCount, finishCount]
  | closeCapture stack ledger before after support demand policy log lookup guard head run =>
    have counts := close_owner_accounting ownerOf allowed subject.key subject.capture support before after log run
    simpa [closeCount] using counts.2.2.2
  | finishMoved => simp [closeCount, startCount, finishCount]
  | finishClosed => simp [closeCount, startCount, finishCount]

theorem owned_path_counts [DecidableEq Owner] [DecidableEq Key]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence AuthorityState Key Support Request) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Request →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Request → Prop)
    (outer : List GenericDemand.Expr) {before after events log}
    (path : GenericProductCompletion.Steps contract (closeContract ownerOf allowed) subject branchRun outer
      before events log after) :
    startCount log = closeCount events ∧ finishCount log = closeCount events := by
  induction path with
  | refl => simp [closeCount, startCount, finishCount]
  | cons first rest ih =>
    obtain ⟨firstStart, firstFinish⟩ := owned_step_counts ownerOf allowed contract subject branchRun outer first
    simp only [starts_append, finishes_append, close_count_append]
    exact ⟨by rw [firstStart, ih.1], by rw [firstFinish, ih.2]⟩

/-- The accepted completed use trace and lifecycle counts concern the same
    owned product path and the log supplied by that path. -/
theorem owned_completed_retained_accounting [DecidableEq Owner] [DecidableEq Key]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence AuthorityState Key Support Request) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Request →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Request → Prop)
    (outer : List GenericDemand.Expr)
    (initial final : Product Cert Key Capture
      (World Owner Frame Capture Ref Evidence AuthorityState Key Support Request) Support Reply)
    (policy : Language) (events : List GenericDemand.Event) (log : List (Observation Request Effect))
    (start : Tracks subject initial policy [] initial)
    (compatible : checkMode .retained policy = true)
    (path : GenericProductCompletion.Steps contract (closeContract ownerOf allowed) subject branchRun outer
      (.active initial) events log (.finished final)) :
    GenericRegularPolicy.accepts ((events.map encode).map GenericRegularCompletion.modeEvent) ∧
      closeCount events = 1 ∧ startCount log = 1 ∧ finishCount log = 1 := by
  have accepted := GenericRegularCompletion.completed_retained_trace_accepted contract
    (closeContract ownerOf allowed) subject branchRun outer initial final policy events log start compatible path
  have counts := owned_path_counts ownerOf allowed contract subject branchRun outer path
  have one := mode_good_one_close ((GenericRegularPolicy.automaton_correct _).mp accepted)
  rw [mapped_close_count] at one
  exact ⟨accepted, one, counts.1.trans one, counts.2.trans one⟩

/-- The policy, owned cleanup accounting and request records describe the
    same supplied completed path. Candidate contexts are supplied externally. -/
theorem owned_completion_accounting_and_provenance [DecidableEq Owner] [DecidableEq Key]
    (ownerOf : Support → Owner) (allowed : Observation Nat Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat →
      World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat → Prop)
    (outer : List GenericDemand.Expr)
    (candidatesAt : GenericCleanupInstrumentation.State Effect → List GenericCleanupContext.Candidate)
    (initial final : Product Cert Key Capture
      (World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat) Support Reply)
    (policy : Language) (events : List GenericDemand.Event) (log : List (Observation Nat Effect))
    (start : Tracks subject initial policy [] initial)
    (compatible : checkMode .retained policy = true)
    (path : GenericProductCompletion.Steps contract (closeContract ownerOf allowed) subject branchRun outer
      (.active initial) events log (.finished final)) :
    GenericRegularPolicy.accepts ((events.map encode).map GenericRegularCompletion.modeEvent) ∧
      closeCount events = 1 ∧ startCount log = 1 ∧ finishCount log = 1 ∧
      ∃ trace, GenericProductProvenance.recovered trace = log ∧
        (GenericRequestProvenance.record candidatesAt trace).map GenericRequestProvenance.Entry.effect =
          GenericProductProvenance.observationRequests log ∧
        GenericProvenanceLog.decode (GenericProvenanceLog.encode candidatesAt trace) =
          GenericProvenanceLog.visible candidatesAt trace ∧
        (∀ entry ∈ GenericRequestProvenance.record candidatesAt trace, ∃ state effect next,
          GenericCleanupInstrumentation.step state (.request effect) next ∧
          entry = ⟨effect, candidatesAt state, GenericCleanupContext.resolve effect (candidatesAt state)⟩) := by
  have accounting := owned_completed_retained_accounting ownerOf allowed contract subject branchRun outer
    initial final policy events log start compatible path
  have provenance := GenericOwnedProductProvenance.owned_product_request_correspondence ownerOf allowed
    contract subject branchRun outer candidatesAt initial final events log path
  exact ⟨accounting.1, accounting.2.1, accounting.2.2.1, accounting.2.2.2, provenance⟩

/-- The existing selected one-owner example also satisfies the joint
    theorem. The empty candidate list is an explicitly supplied context. -/
theorem selected_example_joint :
    ∃ final, GenericProductCompletion.Steps GenericOwnedCleanupExample.keyed
        (closeContract id (fun _ => True)) GenericOwnedCleanupExample.subject
        GenericOwnedCleanupExample.runBranch [] (.active GenericOwnedCleanupExample.initial)
        [.replay, .close, .finish] GenericOwnedCleanupExample.trace (.finished final) ∧
      GenericOwnedCleanupExample.world.authority.holder 4 = some (.capture 7) ∧
      final.state.world.authority.holder 4 = none ∧
      GenericRegularPolicy.accepts
        (([.replay, .close, .finish].map encode).map GenericRegularCompletion.modeEvent) ∧
      startCount GenericOwnedCleanupExample.trace = 1 ∧ finishCount GenericOwnedCleanupExample.trace = 1 ∧
      ∃ trace : GenericProductProvenance.Trace (GenericCleanupInstrumentation.State Nat) Nat,
        GenericProductProvenance.recovered trace = GenericOwnedCleanupExample.trace ∧
        (GenericRequestProvenance.record (fun _ => []) trace).map GenericRequestProvenance.Entry.effect =
          GenericProductProvenance.observationRequests GenericOwnedCleanupExample.trace := by
  obtain ⟨final, path, held, removed, _⟩ := GenericOwnedCleanupExample.selection_replay_cleanup_finish
  have start : Tracks GenericOwnedCleanupExample.subject GenericOwnedCleanupExample.initial
      GenericOwnedCleanupExample.demand [] GenericOwnedCleanupExample.initial := by
    apply initial_tracks GenericOwnedCleanupExample.subject GenericOwnedCleanupExample.initial 4
      GenericOwnedCleanupExample.demand
    change GenericOwnedCleanupExample.ledger GenericOwnedCleanupExample.subject.key =
      some (readyEntry GenericOwnedCleanupExample.subject 4 GenericOwnedCleanupExample.demand
        GenericOwnedCleanupExample.demand)
    exact put_same _ _ _
  have joint := owned_completion_accounting_and_provenance id (fun _ => True)
    GenericOwnedCleanupExample.keyed GenericOwnedCleanupExample.subject GenericOwnedCleanupExample.runBranch []
    (fun _ => []) GenericOwnedCleanupExample.initial final GenericOwnedCleanupExample.demand
    [.replay, .close, .finish] GenericOwnedCleanupExample.trace start (by decide) path
  obtain ⟨accepted, _, starts, finishes, trace, log, requests, _, _⟩ := joint
  exact ⟨final, path, held, removed, accepted, starts, finishes, trace, log, requests⟩

end GenericOwnedProductAccounting

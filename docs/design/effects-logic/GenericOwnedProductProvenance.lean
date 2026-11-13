import GenericOwnedCleanup
import GenericProductProvenance
import GenericOwnedCleanupExample

/-!
This adapter links the one-owner holder-map close with the same close's
microstep instrumentation. The product correspondence is relative to a
supplied context extractor; replay framing, global run continuity, real
handler selection and Ash simulation are not established.
-/

namespace GenericOwnedProductProvenance

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericProductCompletion GenericCleanupMicrosteps
open GenericProductProvenance GenericRequestProvenance GenericCleanupContext

variable {Owner Frame Capture Ref Evidence AuthorityState Key Support Effect : Type}
variable {Cert Reply Answer : Type}

/-- Instrumentation follows the embedded base close run of this exact owned
    close, rather than assuming an independent log for it. -/
theorem owned_close_instrumented [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Obs Effect → Prop) :
    Instruments (GenericOwnedCleanup.closeContract (Key := Key) (Capture := Capture)
      (Frame := Frame) (Ref := Ref) (Evidence := Evidence) (State := AuthorityState)
      (Request := Nat) ownerOf allowed) (GenericCleanupInstrumentation.step (Effect := Effect)) := by
  intro key capture support before log after run
  exact GenericCleanupInstrumentation.close_instrumented Key Capture Support allowed
    key capture support before.action log after.action run.2.2.1

/-- Every supplied completed owned-product path has an exact observation log
    and recorded request contexts for its own owned close contract. -/
theorem owned_product_request_correspondence [DecidableEq Owner] [DecidableEq Key]
    (ownerOf : Support → Owner) (allowed : Obs Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat)
      Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat →
      GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat → Prop)
    (outer : List GenericDemand.Expr)
    (candidatesAt : GenericCleanupInstrumentation.State Effect → List Candidate)
    (initial final : Product Cert Key Capture
      (GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat) Support Reply)
    (events : List GenericDemand.Event) (log : List (Obs Effect))
    (path : GenericProductCompletion.Steps contract (GenericOwnedCleanup.closeContract ownerOf allowed)
      subject branchRun outer (.active initial) events log (.finished final)) :
    ∃ trace, recovered trace = log ∧
      (record candidatesAt trace).map Entry.effect = observationRequests log ∧
      GenericProvenanceLog.decode (GenericProvenanceLog.encode candidatesAt trace) = GenericProvenanceLog.visible candidatesAt trace ∧
      (∀ entry ∈ record candidatesAt trace, ∃ state effect next,
        GenericCleanupInstrumentation.step state (.request effect) next ∧
        entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩) := by
  exact product_request_correspondence contract (GenericOwnedCleanup.closeContract ownerOf allowed)
    subject branchRun outer GenericCleanupInstrumentation.step candidatesAt
    (owned_close_instrumented ownerOf allowed) path


/-- Under the same explicitly framed replay prefix and completed micro-run,
    ownership accounting and request provenance hold for one completed path. -/
theorem owned_completion_with_provenance [DecidableEq Key] [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Obs Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat)
      Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat →
      GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat → Prop)
    (outer : List GenericDemand.Expr) (support : Support)
    (initial : Product Cert Key Capture
      (GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat) Support Reply)
    (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply)
    (before : GenericOwnedCleanup.World Owner Frame Capture Ref Evidence AuthorityState Key Support Nat)
    (demand policy : Language) (events : List GenericDemand.Event)
    (initialReady : GenericOwnedCleanup.OwnerReady ownerOf subject support initial.state.world)
    (framed : GenericOwnedCleanup.ReplayPreserves contract subject branchRun
      (GenericOwnedCleanup.OwnerReady ownerOf subject support))
    (priorPath : GenericOwnedCleanup.Prefix contract subject branchRun outer initial events
      ⟨.action .close, [], ⟨ledger, before,
        GenericControlOwnership.clauseControl subject.key .ready [] outer⟩⟩)
    (lookup : ledger subject.key = some (readyEntry subject support demand policy))
    (guard : ReadyGuard subject.mode demand policy)
    (finishHead : [Use.close, Use.finish] ∈ demand)
    (log : List (Obs Effect)) (micro : GenericCleanupCloseRefinement.AdmittedSteps allowed .armed log .done)
    (candidatesAt : GenericCleanupInstrumentation.State Effect → List Candidate) :
    let closed := put ledger subject.key (closedEntry subject support
      (derivative .close demand) (derivative .close policy))
    let finalLedger := put closed subject.key (doneEntry subject support)
    let after := GenericOwnedCleanup.afterClose ownerOf support before
    ∃ trace, GenericProductCompletion.Steps contract (GenericOwnedCleanup.closeContract ownerOf allowed)
        subject branchRun outer (.active initial) (events ++ [.close, .finish]) log
        (.finished ⟨.value, [], ⟨finalLedger, after, outer.map GenericControlOwnership.Item.frame⟩⟩) ∧
      before.authority.holder (ownerOf support) = some (.capture subject.capture) ∧
      after.authority.holder (ownerOf support) = none ∧
      (∀ other, other ≠ ownerOf support → after.authority.holder other = before.authority.holder other) ∧
      startCount log = 1 ∧ finishCount log = 1 ∧
      recovered trace = log ∧
      (record candidatesAt trace).map Entry.effect = observationRequests log ∧
      GenericProvenanceLog.decode (GenericProvenanceLog.encode candidatesAt trace) =
        GenericProvenanceLog.visible candidatesAt trace ∧
      (∀ entry ∈ record candidatesAt trace, ∃ state effect next,
        GenericCleanupInstrumentation.step state (.request effect) next ∧
        entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩) := by
  dsimp only
  have owned := GenericOwnedCleanup.owned_completed_product ownerOf allowed contract subject branchRun outer
    support initial ledger before demand policy events initialReady framed priorPath lookup guard finishHead log micro
  obtain ⟨trace, exactLog, requests, chronology, origin⟩ :=
    owned_product_request_correspondence ownerOf allowed contract subject branchRun outer candidatesAt
      initial _ (events ++ [.close, .finish]) log owned.1
  exact ⟨trace, owned.1, owned.2.1, owned.2.2.1, owned.2.2.2.1,
    owned.2.2.2.2.1, owned.2.2.2.2.2, exactLog, requests, chronology, origin⟩

end GenericOwnedProductProvenance

namespace GenericOwnedProductProvenanceExample

open GenericCleanupContext GenericRequestProvenance GenericProductProvenance
open GenericOwnedCleanupExample GenericOwnedProductProvenance

def candidates (_ : GenericCleanupInstrumentation.State Nat) : List Candidate := [localSame]

theorem record_constant (trace : Trace (GenericCleanupInstrumentation.State Nat) Nat) :
    record candidates trace = (requests trace).map (fun effect ↦
      ⟨effect, [localSame], resolve effect [localSame]⟩) := by
  induction trace with
  | nil => rfl
  | cons item tail ih =>
    rcases item with ⟨state, mark⟩
    cases mark <;> simp [record, requests, candidates, ih]

/-- The owner-removing execution and the request record concern the same
    product path. The candidate list is supplied by this toy extractor. -/
theorem selected_owner_and_request_on_same_completed_path :
    ∃ final located,
      GenericProductCompletion.Steps keyed (GenericOwnedCleanup.closeContract id (fun _ => True))
        subject runBranch [] (.active initial) [.replay, .close, .finish] trace (.finished final) ∧
      world.authority.holder 4 = some (.capture 7) ∧
      final.state.world.authority.holder 4 = none ∧
      final.state.world.authority.holder 9 = some (.capture 8) ∧
      recovered located = trace ∧
      record candidates located = [⟨7, [localSame], .usable 40⟩] ∧
      (∀ entry ∈ record candidates located, ∃ state effect next,
        GenericCleanupInstrumentation.step state (.request effect) next ∧
        entry = ⟨effect, candidates state, resolve effect (candidates state)⟩) := by
  obtain ⟨final, path, selected, removed, other⟩ := selection_replay_cleanup_finish
  obtain ⟨located, recoveredLog, requestLog, _, origins⟩ :=
    owned_product_request_correspondence id (fun _ => True) keyed subject runBranch [] candidates
      initial final [.replay, .close, .finish] trace path
  have req : requests located = [7] := by
    rw [← request_exact candidates located, requestLog]
    rfl
  refine ⟨final, located, path, selected, removed, other, recoveredLog, ?_, origins⟩
  rw [record_constant, req]
  rfl

end GenericOwnedProductProvenanceExample

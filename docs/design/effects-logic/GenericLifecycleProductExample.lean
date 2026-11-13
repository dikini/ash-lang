import GenericReplayLifecycle
import GenericProductCompletion

/-!
One toy product path temporarily transfers two owners to a retained replay
branch, returns them to the capture, then closes by transferring them outside.
The external recipient is represented only by one undifferentiated holder;
its acceptance and subsequent obligations are not modeled. References record
only owner identities. This is not an Ash execution or access-safety proof.
-/
namespace GenericLifecycleProductExample

open GenericReplayLifecycle GenericReplayBridge GenericReplayIdentity GenericLink
open GenericDemandControl GenericProductCompletion

abbrev W := GenericReplayLifecycle.World Nat Nat Nat Nat

def base : Contract GenericDemand.Expr Unit W Unit where
  certificate := fun _ => some ()
  sourceCertificate := fun _ _ => True
  sourceSegment := fun _ => [.value]
  translateFrame := fun _ frame => frame
  ready := fun _ _ => True
  pending := fun _ _ _ => True
  finished := fun _ _ _ => True
  consumed := fun _ _ => True
  framed := fun _ => True
  enter := fun _ _ before next _ after =>
    next = unitBranch ∧ after = relocate (.capture 5) (.branch 7) before
  settle := fun _ _ _ before _ after =>
    after = relocate (.branch 7) (.capture 5) before
  enterSound := by
    intro mode support before next pending after expected ready framed entered cert
    rcases entered with ⟨rfl, rfl⟩
    exact ⟨trivial, trivial, rfl, rfl, trivial⟩
  settleSound := by
    intro mode pending next before residual after finished framed settled
    cases mode <;> exact ⟨trivial, trivial⟩
  settleCertificate := by intros; trivial

def keyed : KeyedContract GenericDemand.Expr Unit Unit Unit W Unit Unit Unit Unit where
  base := base
  source := fun _ => unitBranch
  dependencies := fun _ => []
  live := fun _ _ => True
  enter := fun _ _ _ _ _ before next _ after =>
    next = unitBranch ∧ after = relocate (.capture 5) (.branch 7) before
  settle := fun _ _ _ _ _ _ _ before _ after =>
    after = relocate (.branch 7) (.capture 5) before
  enterBase := by intros; assumption
  settleBase := by intros; assumption
  resultDependencies := by
    intro subject reply answer pending next before residual after finished settled owner member
    cases member

def close : CloseContract Unit Unit Unit W Nat where
  run := fun _ _ _ before log after =>
    log = [7] ∧ after = relocate (.capture 5) .outside before
  discharged := fun _ _ _ world => ∀ owner, world.holder owner ≠ some (.capture 5)
  allowed := fun event => event = 7
  runDischarges := by
    intro key capture support before log after run
    rcases run with ⟨_, rfl⟩
    intro owner
    simp only [relocate]
    split <;> simp_all
  runAllowed := by
    intro _ _ _ _ log _ run event member
    rw [run.1] at member
    simpa using member

def subject : Subject Unit Unit Unit := ⟨(), (), (), .retained⟩
def demand : Language := [[.replay, .close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ => none) () (readyEntry subject () demand demand)
def running : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put ledger () (runningEntry subject () demand demand () unitBranch [.action .close] [])
def returned : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put running () (returnedEntry subject () demand demand)
def closed : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put returned () (closedEntry subject () [[.finish]] [[.finish]])
def initial : Machine Unit Unit Unit W Unit Unit :=
  ⟨.action .replay, [.action .close], ⟨ledger, GenericReplayLifecycle.initial,
    GenericControlOwnership.clauseControl () .ready [.action .close] []⟩⟩
def finalWorld : W := relocate (.capture 5) .outside retainedReturn
def final : Machine Unit Unit Unit W Unit Unit :=
  ⟨.value, [], ⟨put closed () (doneEntry subject ()), finalWorld, []⟩⟩
def branchRun : Branch GenericDemand.Expr → W → W → Prop := fun _ before after => after = before

theorem temporary_move_replay_close_finish :
    Steps keyed close subject branchRun [] (.active initial)
      [.replay, .close, .finish] [7] (.finished final) ∧
    entered.holder 1 = some (.branch 7) ∧ entered.holder 2 = some (.branch 7) ∧
    retainedReturn.holder 1 = some (.capture 5) ∧
    finalWorld.holder 1 = some .outside ∧ finalWorld.holder 2 = some .outside ∧
    finalWorld.holder 9 = GenericReplayLifecycle.initial.holder 9 ∧ ReferencesLive finalWorld := by
  have guard : ReadyGuard subject.mode demand demand := ⟨by intro t h; exact h, by decide⟩
  have head : ∃ tail, Use.replay :: tail ∈ demand := ⟨[.close, .finish], by decide⟩
  have lookup : ledger () = some (readyEntry subject () demand demand) := put_same _ _ _
  have runningReady : running () = some (runningEntry subject () demand demand () unitBranch [.action .close] []) := by
    simp [running, put]
  have returnedReady : returned () = some (readyEntry subject () [[.close, .finish]] [[.close, .finish]]) := by
    change put running () (returnedEntry subject () demand demand) () = _
    rw [put_same]
    rfl
  have steps : Steps keyed close subject branchRun [] (.active initial)
      [.replay, .close, .finish] [7] (.finished final) := by
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayEnter (contract := keyed) [.action .close] ledger GenericReplayLifecycle.initial entered
        () () demand demand () unitBranch lookup ⟨rfl, rfl⟩)
      (ready_replay_guard subject _ () demand demand lookup guard head))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.branchDone [.action .close] running entered entered () demand demand ()
        unitBranch runningReady rfl trivial)
      (running_replay_guard subject _ () demand demand () unitBranch [.action .close] [] runningReady))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayReturn [.action .close] running entered retainedReturn () () demand demand () ()
        unitBranch runningReady trivial rfl)
      (running_replay_guard subject _ () demand demand () unitBranch [.action .close] [] runningReady))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.administrative .value (.action .close) [.action .close] []
        returned retainedReturn () [[.close, .finish]] [[.close, .finish]] returnedReady (.returnLet _ _))
      (nonreplay_guard subject _ (by decide)))
    apply Steps.cons (Step.closeCapture (close := close) [] returned retainedReturn finalWorld ()
      [[.close, .finish]] [[.close, .finish]] [7] returnedReady
      ⟨by intro t h; exact h, by decide⟩ ⟨[.finish], by decide⟩ ⟨rfl, rfl⟩)
    apply Steps.cons (Step.finishClosed closed finalWorld () [[.finish]] [[.finish]] (put_same _ _ _)
      (by intro t h; exact h) (by decide)
      (close.runDischarges () () () retainedReturn [7] finalWorld ⟨rfl, rfl⟩))
    exact .refl _
  refine ⟨steps, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact relocate_refs_live _ _ _ retained_return_restores_owners.2.2.2

end GenericLifecycleProductExample

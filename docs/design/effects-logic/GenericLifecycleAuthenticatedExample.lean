import GenericReplayLifecycle
import GenericProductCompletion

/-!
One toy product path temporarily transfers two owners to a retained replay
branch, returns them to the capture, then closes by transferring them outside.
The external recipient is represented only by one undifferentiated holder;
its acceptance and subsequent obligations are not modeled. References record
only owner identities. This is not an Ash execution or access-safety proof.
-/
namespace GenericLifecycleAuthenticatedExample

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

def keyed : KeyedContract GenericDemand.Expr Unit Unit Nat W Unit Unit Unit Unit where
  base := base
  source := fun _ => unitBranch
  dependencies := fun _ => []
  live := fun _ _ => True
  enter := fun _ capture _ _ _ before next _ after =>
    capture = 5 ∧ next = unitBranch ∧ after = relocate (.capture capture) (.branch 7) before
  settle := fun _ capture _ _ _ _ _ before _ after =>
    capture = 5 ∧ after = relocate (.branch 7) (.capture capture) before
  enterBase := by
    intro subject reply support before next pending after entered
    rcases entered with ⟨same, branch, world⟩
    exact ⟨branch, by simpa [same] using world⟩
  settleBase := by
    intro subject reply answer pending branch before residual after settled
    rcases settled with ⟨same, world⟩
    change after = relocate (.branch 7) (.capture 5) before
    simpa [same] using world
  resultDependencies := by
    intro subject reply answer pending next before residual after finished settled owner member
    cases member

def close : CloseContract Unit Nat Unit W Nat where
  run := fun _ capture _ before log after =>
    capture = 5 ∧ log = [7] ∧ after = relocate (.capture capture) .outside before
  discharged := fun _ capture _ world => capture = 5 ∧ ∀ owner, world.holder owner ≠ some (.capture capture)
  allowed := fun event => event = 7
  runDischarges := by
    intro key capture support before log after run
    rcases run with ⟨rfl, _, rfl⟩
    refine ⟨rfl, ?_⟩
    intro owner
    simp only [relocate]
    split <;> simp_all
  runAllowed := by
    intro _ _ _ _ log _ run event member
    rw [run.2.1] at member
    simpa using member

def subject : Subject Unit Nat Unit := ⟨(), 5, (), .retained⟩
def demand : Language := [[.replay, .close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Unit Nat Unit Unit :=
  put (fun _ => none) () (readyEntry subject () demand demand)
def running : Ledger GenericDemand.Expr Unit Unit Nat Unit Unit :=
  put ledger () (runningEntry subject () demand demand () unitBranch [.action .close] [])
def returned : Ledger GenericDemand.Expr Unit Unit Nat Unit Unit :=
  put running () (returnedEntry subject () demand demand)
def closed : Ledger GenericDemand.Expr Unit Unit Nat Unit Unit :=
  put returned () (closedEntry subject () [[.finish]] [[.finish]])
def initial : Machine Unit Unit Nat W Unit Unit :=
  ⟨.action .replay, [.action .close], ⟨ledger, GenericReplayLifecycle.initial,
    GenericControlOwnership.clauseControl () .ready [.action .close] []⟩⟩
def finalWorld : W := relocate (.capture 5) .outside retainedReturn
def final : Machine Unit Unit Nat W Unit Unit :=
  ⟨.value, [], ⟨put closed () (doneEntry subject ()), finalWorld, []⟩⟩
def branchRun : Branch GenericDemand.Expr → W → W → Prop := fun _ before after => after = before

/-- A different captured identity cannot use this entry, settlement or close. -/
theorem different_capture_rejected (capture : Nat) (different : capture ≠ 5)
    (mode : Mode) (before after : W) (next : Branch GenericDemand.Expr) (log : List Nat) :
    ¬ keyed.enter () capture mode () () before next () after ∧
    ¬ keyed.settle () capture mode () () () next before () after ∧
    ¬ close.run () capture () before log after := by
  exact ⟨fun h => different h.1, fun h => different h.1, fun h => different h.1⟩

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
        () () demand demand () unitBranch lookup ⟨rfl, rfl, rfl⟩)
      (ready_replay_guard subject _ () demand demand lookup guard head))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.branchDone [.action .close] running entered entered () demand demand ()
        unitBranch runningReady rfl trivial)
      (running_replay_guard subject _ () demand demand () unitBranch [.action .close] [] runningReady))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayReturn (contract := keyed) [.action .close] running entered retainedReturn () () demand demand () ()
        unitBranch runningReady trivial ⟨rfl, rfl⟩)
      (running_replay_guard subject _ () demand demand () unitBranch [.action .close] [] runningReady))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.administrative .value (.action .close) [.action .close] []
        returned retainedReturn () [[.close, .finish]] [[.close, .finish]] returnedReady (.returnLet _ _))
      (nonreplay_guard subject _ (by decide)))
    apply Steps.cons (Step.closeCapture (close := close) [] returned retainedReturn finalWorld ()
      [[.close, .finish]] [[.close, .finish]] [7] returnedReady
      ⟨by intro t h; exact h, by decide⟩ ⟨[.finish], by decide⟩ ⟨rfl, rfl, rfl⟩)
    apply Steps.cons (Step.finishClosed closed finalWorld () [[.finish]] [[.finish]] (put_same _ _ _)
      (by intro t h; exact h) (by decide)
      (close.runDischarges () 5 () retainedReturn [7] finalWorld ⟨rfl, rfl, rfl⟩))
    exact .refl _
  refine ⟨steps, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact relocate_refs_live _ _ _ retained_return_restores_owners.2.2.2


/-- A pre-existing owner of the reused branch identity is outside the incoming
capture. The example contract nevertheless moves it into capture 5 on return. -/
def collision : W where
  holder := fun owner => if owner = 1 then some (.capture 5)
    else if owner = 9 then some (.branch 7) else none
  ref := fun _ => none

def collisionEntered : W := relocate (.capture 5) (.branch 7) collision
def collisionReturned : W := relocate (.branch 7) (.capture 5) collisionEntered

theorem reused_branch_identity_moves_unrelated_owner :
    collision.holder 9 = some (.branch 7) ∧
    keyed.enter () 5 .retained () () collision unitBranch () collisionEntered ∧
    keyed.settle () 5 .retained () () () unitBranch collisionEntered () collisionReturned ∧
    collisionReturned.holder 9 = some (.capture 5) := by
  exact ⟨by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, by decide⟩

end GenericLifecycleAuthenticatedExample

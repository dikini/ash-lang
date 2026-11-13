import GenericOwnedCleanup

/-! One modeled transfer, one retained replay, and one admitted cleanup
microtrace ending in product finish. Branch evaluation is an identity relation;
this is not an Ash execution or a proof of reference safety. -/
namespace GenericOwnedCleanupExample

open GenericReplayBridge GenericReplayIdentity GenericLink GenericProductCompletion
open GenericDemandControl GenericAuthorityBridge GenericCleanupMicrosteps
open GenericCleanupCloseRefinement GenericOwnedCleanup

abbrev W := GenericOwnedCleanup.World Nat Nat Nat Nat Nat Unit Nat Nat Nat

def branch : Branch GenericDemand.Expr := ⟨[], .value⟩
def base : Contract GenericDemand.Expr Unit W Nat where
  certificate := fun _ ↦ some ()
  sourceCertificate := fun _ _ ↦ True
  sourceSegment := fun _ ↦ [.value]
  translateFrame := fun _ frame ↦ frame
  ready := fun _ _ ↦ True
  pending := fun _ _ _ ↦ True
  finished := fun _ _ _ ↦ True
  consumed := fun _ _ ↦ True
  framed := fun _ ↦ True
  enter := fun _ _ before next _ after ↦ next = branch ∧ after = before
  settle := fun _ _ _ before _ after ↦ after = before
  enterSound := by
    intro mode support before next pending after expected ready framed entered cert
    rcases entered with ⟨rfl, rfl⟩
    exact ⟨trivial, trivial, rfl, rfl, trivial⟩
  settleSound := by
    intro mode pending next before residual after finished framed settled
    cases mode <;> exact ⟨trivial, trivial⟩
  settleCertificate := by
    intro mode pending next before residual after expected settled cert retained
    trivial

def keyed : KeyedContract GenericDemand.Expr Unit Nat Nat W Nat Unit Unit Nat where
  base := base
  source := fun _ ↦ branch
  dependencies := fun _ ↦ []
  live := fun _ _ ↦ True
  enter := fun _ _ _ _ _ before next _ after ↦ next = branch ∧ after = before
  settle := fun _ _ _ _ _ _ _ before _ after ↦ after = before
  enterBase := by intros; assumption
  settleBase := by intros; assumption
  resultDependencies := by
    intro subject reply answer pending next before residual after finished settled owner member
    cases member

def subject : Subject Nat Nat Unit := ⟨21, 7, (), .retained⟩
def inside : Nat → Bool := fun frame ↦ frame == 3
def world : W := ⟨selectedWorld exampleWorld inside 7, ⟨21, 7, 4, .armed⟩⟩
def runBranch : Branch GenericDemand.Expr → W → W → Prop := fun _ before after ↦ after = before

theorem initial_ready : OwnerReady id subject 4 world := by
  apply selection_owner_ready id subject 4 exampleWorld inside example_fresh
  · exact ⟨3, by rfl, by rfl⟩
  · intro other selected
    obtain ⟨frame, held, chosen⟩ := selected
    have frameEq : frame = 3 := by simpa [inside] using chosen
    subst frame
    simp only [exampleWorld] at held
    split at held
    · assumption
    · split at held <;> simp_all

def demand : Language := [[.replay, .close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put (fun _ ↦ none) subject.key (readyEntry subject 4 demand demand)
def running : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put ledger subject.key (runningEntry subject 4 demand demand () branch [.action .close] [])
def returned : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put running subject.key (returnedEntry subject 4 demand demand)
def initial : Machine Unit Nat Nat W Nat Unit :=
  ⟨.action .replay, [.action .close], ⟨ledger, world,
    GenericControlOwnership.clauseControl subject.key .ready [.action .close] []⟩⟩

theorem framed : ReplayPreserves keyed subject runBranch (OwnerReady id subject 4) where
  enter := by intro reply support before branch pending after entered valid; rw [entered.2]; exact valid
  branch := by intro branch before after run valid; rw [run]; exact valid
  settle := by intro reply answer pending branch before residual after settled valid; rw [settled]; exact valid

theorem replay_prefix : Prefix keyed subject runBranch [] initial [.replay]
    ⟨.action .close, [], ⟨returned, world,
      GenericControlOwnership.clauseControl subject.key .ready [] []⟩⟩ := by
  have guard : ReadyGuard subject.mode demand demand := ⟨by intro t h; exact h, by decide⟩
  have head : ∃ tail, Use.replay :: tail ∈ demand := ⟨[.close, .finish], by decide⟩
  have selected : ledger subject.key = some (readyEntry subject 4 demand demand) := put_same _ _ _
  have runningReady : running subject.key = some (runningEntry subject 4 demand demand () branch [.action .close] []) := by
    simp [running, put]
  have returnedReady : returned subject.key = some (readyEntry subject 4 [[.close, .finish]] [[.close, .finish]]) := by
    change put running subject.key (returnedEntry subject 4 demand demand) subject.key = _
    rw [put_same]
    rfl
  apply Prefix.cons (GenericDemandControl.Step.replayEnter (contract := keyed) [.action .close] ledger world world 4 4 demand demand ()
    branch selected ⟨rfl, rfl⟩)
    (ready_replay_guard subject _ 4 demand demand selected guard head)
  apply Prefix.cons (GenericDemandControl.Step.branchDone [.action .close] running world world 4 demand demand ()
    branch runningReady rfl trivial)
    (running_replay_guard subject _ 4 demand demand () branch [.action .close] [] runningReady)
  apply Prefix.cons (GenericDemandControl.Step.replayReturn [.action .close] running world world 4 4 demand demand () ()
    branch runningReady trivial rfl)
    (running_replay_guard subject _ 4 demand demand () branch [.action .close] [] runningReady)
  apply Prefix.cons (GenericDemandControl.Step.administrative .value (.action .close) [.action .close] []
    returned world 4 [[.close, .finish]] [[.close, .finish]] returnedReady (.returnLet _ _))
    (nonreplay_guard subject _ (by decide))
  exact .refl _

def trace : List (Observation Nat Nat) := [.start, .effect 5, .request 7, .reply 7, .finish]
theorem micro : AdmittedSteps (fun _ => True) .armed trace .done := by
  apply AdmittedSteps.cons Step.start trivial
  apply AdmittedSteps.cons (Step.effect 5) trivial
  apply AdmittedSteps.cons (Step.request 7) trivial
  apply AdmittedSteps.cons (Step.reply 7) trivial
  exact AdmittedSteps.cons Step.finish trivial (AdmittedSteps.refl _)

theorem selection_replay_cleanup_finish :
    ∃ final, GenericProductCompletion.Steps keyed (closeContract id (fun _ => True)) subject runBranch []
      (.active initial) [.replay, .close, .finish] trace (.finished final) ∧
      world.authority.holder 4 = some (.capture 7) ∧ final.state.world.authority.holder 4 = none ∧
      final.state.world.authority.holder 9 = some (.capture 8) := by
  have returnedReady : returned subject.key = some (readyEntry subject 4 [[.close, .finish]] [[.close, .finish]]) := by
    change put running subject.key (returnedEntry subject 4 demand demand) subject.key = _
    rw [put_same]
    rfl
  have completed := owned_completed_product id (fun _ => True) keyed subject runBranch [] 4 initial returned world
    [[.close, .finish]] [[.close, .finish]] [.replay] initial_ready framed replay_prefix returnedReady
    ⟨by intro t h; exact h, by decide⟩ (by decide) trace micro
  refine ⟨_, completed.1, completed.2.1, completed.2.2.1, ?_⟩
  have unchanged := completed.2.2.2.1 9 (by decide)
  rw [unchanged]
  rfl

/-- Removing a holder alone does not invalidate a pre-existing reference. -/
theorem removed_owner_leaves_dangling_reference :
    (afterClose id 4 world).authority.ref 0 = some 4 ∧
    ¬ GenericTransfer.Live (afterClose id 4 world).authority 4 := by
  constructor
  · rfl
  · intro ⟨holder, held⟩
    simp [afterClose, removeOwner] at held

end GenericOwnedCleanupExample

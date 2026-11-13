import GenericCleanupCloseRefinement

/-!
One bounded product close-and-finish execution uses the microstep-backed
one-owner close contract. The observation log includes an effect and an
outward request/reply. Branch contracts are trivial and no replay occurs.
The example does not prove an Ash simulation or atomic contextual equivalence.
-/

namespace GenericCleanupProductExample

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericProductCompletion GenericCleanupMicrosteps
open GenericCleanupCloseRefinement

abbrev W := World Nat Nat Nat Nat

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
  enter := fun _ _ _ next _ _ ↦ next = branch
  settle := fun _ _ _ _ _ _ ↦ True
  enterSound := by
    intro mode support before next pending after expected ready framed entered cert
    subst next
    exact ⟨trivial, trivial, rfl, rfl, trivial⟩
  settleSound := by
    intro mode pending next before residual after finished framed settled
    cases mode <;> exact ⟨trivial, trivial⟩
  settleCertificate := by
    intro mode pending next before residual after expected settled cert retained
    trivial

def keyed : KeyedContract GenericDemand.Expr Unit Nat Nat W Nat Unit Unit Unit where
  base := base
  source := fun _ ↦ branch
  dependencies := fun _ ↦ []
  live := fun _ _ ↦ True
  enter := fun _ _ _ _ _ _ next _ _ ↦ next = branch
  settle := fun _ _ _ _ _ _ _ _ _ _ ↦ True
  enterBase := by
    intro subject reply support before next pending after entered
    exact entered
  settleBase := by
    intro subject reply answer pending next before residual after settled
    exact settled
  resultDependencies := by
    intro subject reply answer pending next before residual after finished settled owner member
    cases member

def subject : Subject Nat Nat Unit := ⟨1, 2, (), .retained⟩
def policy : Language := [[.close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put (fun _ ↦ none) 1 (readyEntry subject 3 policy policy)
def closedLedger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put ledger 1 (closedEntry subject 3 [[.finish]] [[.finish]])
def finishedLedger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put closedLedger 1 (doneEntry subject 3)

def observe : List (Observation Nat Nat) :=
  [.start, .effect 5, .request 7, .reply 7, .finish]

def close := closeContract Nat Nat Nat Nat Nat (fun _ ↦ True)

theorem sample_close_run : close.run 1 2 3 sampleBefore observe sampleAfter := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply AdmittedSteps.cons Step.start trivial
  apply AdmittedSteps.cons (Step.effect 5) trivial
  apply AdmittedSteps.cons (Step.request 7) trivial
  apply AdmittedSteps.cons (Step.reply 7) trivial
  exact AdmittedSteps.cons Step.finish trivial (AdmittedSteps.refl _)

/-- A product close and finish use the same keyed owner as the micro-run. -/
theorem micro_backed_product_close_finish :
    GenericProductCompletion.Steps keyed close subject (fun _ _ _ ↦ True) []
      (.active ⟨.action .close, [], ⟨ledger, sampleBefore,
        GenericControlOwnership.clauseControl 1 .ready [] []⟩⟩)
      [.close, .finish] observe
      (.finished ⟨.value, [], ⟨finishedLedger, sampleAfter, []⟩⟩) := by
  have guard : ReadyGuard subject.mode policy policy :=
    ⟨by intro trace member; exact member, by decide⟩
  have head : ∃ tail, Use.close :: tail ∈ policy := ⟨[.finish], by decide⟩
  have selected : ledger subject.key = some (readyEntry subject 3 policy policy) := by
    exact put_same _ _ _
  have closed : closedLedger subject.key = some (closedEntry subject 3 [[.finish]] [[.finish]]) := by
    exact put_same _ _ _
  have discharged : close.discharged subject.key subject.capture 3 sampleAfter :=
    ⟨rfl, rfl, rfl, rfl⟩
  apply GenericProductCompletion.Steps.cons
    (GenericProductCompletion.Step.closeCapture [] ledger sampleBefore sampleAfter 3 policy policy observe
      selected guard head sample_close_run)
  apply GenericProductCompletion.Steps.cons
    (GenericProductCompletion.Step.finishClosed closedLedger sampleAfter 3 [[.finish]] [[.finish]]
      closed (by intro trace member; exact member) (by decide) discharged)
  exact .refl _

end GenericCleanupProductExample

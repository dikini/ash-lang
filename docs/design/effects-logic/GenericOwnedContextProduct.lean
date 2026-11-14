import GenericOwnedCleanup
import GenericCleanupControl
import GenericOwnedCleanupExample

/-!
A product adapter for two independently supplied cleanup descriptions. Both
runs have the same key, capture, support, and complete observation log. Their
agreement is a premise of close; neither run is derived from the other, and no
causal projection, interleaving equivalence, or Ash simulation is established.
-/

namespace GenericOwnedContextProduct

open GenericReplayBridge GenericReplayIdentity GenericProductCompletion
open GenericProductProvenance GenericRequestProvenance GenericCleanupMicrosteps

variable {Owner Frame Capture Ref Evidence State Key Support Cert Reply Answer : Type}

structure World (Owner Frame Capture Ref Evidence State Key Support : Type) where
  owned : GenericOwnedCleanup.World Owner Frame Capture Ref Evidence State Key Support Nat
  context : GenericCleanupControl.World Key Capture Support

def closeContract [DecidableEq Owner] (ownerOf : Support → Owner)
    (allowed : Obs Nat → Prop) :
    CloseContract Key Capture Support (World Owner Frame Capture Ref Evidence State Key Support)
      (Obs Nat) where
  run key capture support before log after :=
    (GenericOwnedCleanup.closeContract ownerOf allowed).run key capture support
      before.owned log after.owned ∧
    (GenericCleanupControl.closeContract Key Capture Support).run key capture support
      before.context log after.context
  discharged key capture support world :=
    (GenericOwnedCleanup.closeContract ownerOf allowed).discharged key capture support world.owned ∧
    (GenericCleanupControl.closeContract Key Capture Support).discharged key capture support world.context
  allowed := allowed
  runDischarges := by
    intro key capture support before log after runs
    exact ⟨(GenericOwnedCleanup.closeContract ownerOf allowed).runDischarges
      key capture support before.owned log after.owned runs.1,
      (GenericCleanupControl.closeContract Key Capture Support).runDischarges
      key capture support before.context log after.context runs.2⟩
  runAllowed := by
    intro key capture support before log after runs event member
    exact (GenericOwnedCleanup.closeContract ownerOf allowed).runAllowed
      key capture support before.owned log after.owned runs.1 event member

theorem close_instrumented [DecidableEq Owner] (ownerOf : Support → Owner)
    (allowed : Obs Nat → Prop) :
    Instruments (closeContract (Key := Key) (Capture := Capture) (Frame := Frame)
      (Ref := Ref) (Evidence := Evidence) (State := State) ownerOf allowed)
      GenericCleanupControl.Step := by
  intro key capture support before log after run
  exact GenericCleanupControl.close_instrumented Key Capture Support
    key capture support before.context log after.context run.2

theorem product_context [DecidableEq Key] [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Obs Nat → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence State Key Support) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Owner Frame Capture Ref Evidence State Key Support →
      World Owner Frame Capture Ref Evidence State Key Support → Prop)
    (outer : List GenericDemand.Expr) {before after events log}
    (path : Steps contract (closeContract ownerOf allowed) subject branchRun outer
      before events log after) :
    ∃ trace, recovered trace = log ∧
      (record GenericCleanupControl.candidatesAt trace).map Entry.effect = observationRequests log ∧
      (∀ entry ∈ record GenericCleanupControl.candidatesAt trace, ∃ state effect next,
        GenericCleanupControl.Step state (.request effect) next ∧
        entry = ⟨effect, GenericCleanupControl.candidatesAt state,
          GenericCleanupContext.resolve effect (GenericCleanupControl.candidatesAt state)⟩) ∧
      (∀ entry ∈ record GenericCleanupControl.candidatesAt trace,
        GenericCleanupControl.NotBlocked entry.resolution) := by
  obtain ⟨trace, exactLog, requests, _, origin⟩ :=
    product_request_correspondence contract (closeContract ownerOf allowed) subject branchRun
      outer GenericCleanupControl.Step GenericCleanupControl.candidatesAt
      (close_instrumented ownerOf allowed) path
  refine ⟨trace, exactLog, requests, origin, ?_⟩
  intro entry member
  obtain ⟨state, effect, next, micro, same⟩ := origin entry member
  subst entry
  exact GenericCleanupControl.request_admitted micro

theorem close_owner_accounting [DecidableEq Owner] (ownerOf : Support → Owner)
    (allowed : Obs Nat → Prop) (key : Key) (capture : Capture) (support : Support)
    (before after : World Owner Frame Capture Ref Evidence State Key Support) (log : List (Obs Nat))
    (run : (closeContract ownerOf allowed).run key capture support before log after) :
    before.owned.authority.holder (ownerOf support) = some (.capture capture) ∧
    after.owned.authority.holder (ownerOf support) = none ∧
    (∀ other, other ≠ ownerOf support →
      after.owned.authority.holder other = before.owned.authority.holder other) ∧
    startCount log = 1 ∧ finishCount log = 1 :=
  GenericOwnedCleanup.close_owner_accounting ownerOf allowed key capture support
    before.owned after.owned log run.1

end GenericOwnedContextProduct

namespace GenericOwnedContextProductExample

open GenericOwnedContextProduct GenericCleanupContext GenericCleanupControl
open GenericRequestProvenance GenericProductProvenance

abbrev W := GenericOwnedContextProduct.World Nat Nat Nat Nat Nat Unit Nat Nat

def armed : GenericCleanupControl.Control := ⟨.armed, [localSame], [removedSource], [outsideSame]⟩
def running : GenericCleanupControl.Control := { armed with phase := .running }
def waiting : GenericCleanupControl.Control := { running with phase := .suspended 7 (.usable 40) }
def done : GenericCleanupControl.Control := { running with phase := .done }
def before : W := ⟨GenericOwnedCleanupExample.world, ⟨21, 7, 4, armed⟩⟩
def after : W := ⟨GenericOwnedCleanup.afterClose id 4 GenericOwnedCleanupExample.world, ⟨21, 7, 4, done⟩⟩
def located : Trace GenericCleanupControl.Control Nat :=
  [(armed, .emit .start), (running, .emit (.effect 5)), (running, .request 7),
    (waiting, .emit (.reply 7)), (running, .emit .finish)]

theorem contextual_run : Run GenericCleanupControl.Step armed done located := by
  apply Run.cons (middle := running)
  · exact GenericCleanupControl.Step.start armed rfl
  apply Run.cons (middle := running)
  · exact GenericCleanupControl.Step.effect running rfl 5
  apply Run.cons (middle := waiting)
  · apply GenericCleanupControl.Step.request running rfl 7
    exact .usable 40
  apply Run.cons (middle := running)
  · exact GenericCleanupControl.Step.reply waiting 7 (.usable 40) rfl
  apply Run.cons (middle := done)
  · exact GenericCleanupControl.Step.finish running rfl
  exact Run.nil _

theorem combined_close :
    (GenericOwnedContextProduct.closeContract id (fun _ ↦ True)).run
      21 7 4 before GenericOwnedCleanupExample.trace after := by
  constructor
  · exact GenericOwnedCleanup.ready_micro_run id (fun _ ↦ True) GenericOwnedCleanupExample.subject 4
      GenericOwnedCleanupExample.world GenericOwnedCleanupExample.initial_ready
      GenericOwnedCleanupExample.trace GenericOwnedCleanupExample.micro
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, located, contextual_run, rfl⟩

example : before.owned.authority.holder 4 = some (.capture 7) ∧
    after.owned.authority.holder 4 = none ∧
    (record candidatesAt located).map Entry.effect = [7] := by
  refine ⟨?_, ?_, by decide⟩
  · exact (close_owner_accounting id (fun _ ↦ True) 21 7 4 before after
      GenericOwnedCleanupExample.trace combined_close).1
  · exact (close_owner_accounting id (fun _ ↦ True) 21 7 4 before after
      GenericOwnedCleanupExample.trace combined_close).2.1

end GenericOwnedContextProductExample

namespace GenericOwnedContextProduct

open GenericReplayBridge GenericReplayIdentity GenericProductCompletion GenericLink
open GenericProductProvenance GenericRequestProvenance GenericCleanupMicrosteps

variable {Owner Frame Capture Ref Evidence State Key Support Cert Reply Answer : Type}

theorem joint_close_step [DecidableEq Key] [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Obs Nat → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence State Key Support) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Owner Frame Capture Ref Evidence State Key Support →
      World Owner Frame Capture Ref Evidence State Key Support → Prop)
    (outer stack : List GenericDemand.Expr)
    (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply)
    (before after : World Owner Frame Capture Ref Evidence State Key Support)
    (support : Support) (demand policy : Language) (log : List (Obs Nat))
    (lookup : ledger subject.key = some (readyEntry subject support demand policy))
    (guard : ReadyGuard subject.mode demand policy)
    (head : ∃ tail, .close :: tail ∈ demand)
    (run : (closeContract ownerOf allowed).run subject.key subject.capture support before log after) :
    let first := Configuration.active ⟨.action .close, stack, ⟨ledger, before,
      GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩
    let last := Configuration.active ⟨.value, stack,
      ⟨put ledger subject.key (closedEntry subject support
        (derivative .close demand) (derivative .close policy)), after,
        GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩
    Step contract (closeContract ownerOf allowed) subject branchRun outer first [.close] log last ∧
    before.owned.authority.holder (ownerOf support) = some (.capture subject.capture) ∧
    after.owned.authority.holder (ownerOf support) = none ∧
    (∀ other, other ≠ ownerOf support →
      after.owned.authority.holder other = before.owned.authority.holder other) ∧
    startCount log = 1 ∧ finishCount log = 1 ∧
    ∃ trace, recovered trace = log ∧
      (record GenericCleanupControl.candidatesAt trace).map Entry.effect = observationRequests log ∧
      (∀ entry ∈ record GenericCleanupControl.candidatesAt trace, ∃ state effect next,
        GenericCleanupControl.Step state (.request effect) next ∧
        entry = ⟨effect, GenericCleanupControl.candidatesAt state,
          GenericCleanupContext.resolve effect (GenericCleanupControl.candidatesAt state)⟩) ∧
      (∀ entry ∈ record GenericCleanupControl.candidatesAt trace,
        GenericCleanupControl.NotBlocked entry.resolution) := by
  dsimp only
  have transition := Step.closeCapture (contract := contract) (close := closeContract ownerOf allowed)
    (subject := subject) (branchRun := branchRun) (outer := outer)
    stack ledger before after support demand policy log lookup guard head run
  have path := Steps.cons transition (Steps.refl _)
  have contextual := product_context ownerOf allowed contract subject branchRun outer path
  simp only [List.append_nil] at contextual
  have accounting := close_owner_accounting ownerOf allowed subject.key subject.capture support before after log run
  exact ⟨transition, accounting.1, accounting.2.1, accounting.2.2.1,
    accounting.2.2.2.1, accounting.2.2.2.2, contextual⟩

end GenericOwnedContextProduct

namespace GenericOwnedContextProductExample

open GenericOwnedContextProduct GenericLink GenericReplayBridge GenericReplayIdentity
open GenericProductCompletion GenericControlIntegration GenericCleanupContext
open GenericCleanupControl GenericRequestProvenance GenericProductProvenance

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

def keyed : KeyedContract GenericDemand.Expr Unit Nat Nat W Nat Unit Unit Nat where
  base := base
  source := fun _ ↦ branch
  dependencies := fun _ ↦ []
  live := fun _ _ ↦ True
  enter := fun _ _ _ _ _ _ next _ _ ↦ next = branch
  settle := fun _ _ _ _ _ _ _ _ _ _ ↦ True
  enterBase := by intros; assumption
  settleBase := by intros; assumption
  resultDependencies := by
    intro subject reply answer pending next before residual after finished settled owner member
    cases member

def subject : Subject Nat Nat Unit := ⟨21, 7, (), .retained⟩
def policy : Language := [[.close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put (fun _ ↦ none) subject.key (readyEntry subject 4 policy policy)
def closedLedger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put ledger subject.key (closedEntry subject 4 [[.finish]] [[.finish]])
def finishedLedger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put closedLedger subject.key (doneEntry subject 4)

theorem completed_product : GenericProductCompletion.Steps keyed
    (GenericOwnedContextProduct.closeContract id (fun _ ↦ True)) subject (fun _ _ _ ↦ True) []
    (.active ⟨.action .close, [], ⟨ledger, before,
      GenericControlOwnership.clauseControl subject.key .ready [] []⟩⟩)
    [.close, .finish] GenericOwnedCleanupExample.trace
    (.finished ⟨.value, [], ⟨finishedLedger, after, []⟩⟩) := by
  have guard : ReadyGuard subject.mode policy policy :=
    ⟨by intro trace member; exact member, by decide⟩
  have head : ∃ tail, Use.close :: tail ∈ policy := ⟨[.finish], by decide⟩
  have selected : ledger subject.key = some (readyEntry subject 4 policy policy) := put_same _ _ _
  have closed : closedLedger subject.key = some (closedEntry subject 4 [[.finish]] [[.finish]]) :=
    put_same _ _ _
  have discharged := (GenericOwnedContextProduct.closeContract id (fun _ ↦ True)).runDischarges
    subject.key subject.capture 4 before GenericOwnedCleanupExample.trace after combined_close
  apply GenericProductCompletion.Steps.cons
    (GenericProductCompletion.Step.closeCapture [] ledger before after 4 policy policy
      GenericOwnedCleanupExample.trace selected guard head combined_close)
  apply GenericProductCompletion.Steps.cons
    (GenericProductCompletion.Step.finishClosed closedLedger after 4 [[.finish]] [[.finish]]
      closed (by intro trace member; exact member) (by decide) discharged)
  exact .refl _

/-- Removing the action-local candidate exposes the removed nearest boundary. -/
def blocked : GenericCleanupControl.Control := ⟨.running, [], [removedSource], [outsideSame]⟩
example : ∀ next, ¬ GenericCleanupControl.Step blocked (.request 7) next := by
  intro next
  exact GenericCleanupControl.no_removed_request [] [outsideSame] removedSource rfl (by simp) rfl rfl

end GenericOwnedContextProductExample

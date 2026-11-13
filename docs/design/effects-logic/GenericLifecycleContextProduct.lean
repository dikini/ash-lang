import GenericLifecycleAuthenticatedExample
import GenericOwnedContextProduct

/-!
A supplied paired product path: keyed temporary lending, settlement, then a
contextual cleanup close and finish. The close combines holder relocation and
a contextual run; the holder relocation has no log and no causal coupling to
that run is established. Outside
receipt, access and lifetime safety, freshness, effect-row checking, and Ash
simulation are not established.
-/
namespace GenericLifecycleContextProduct

open GenericReplayBridge GenericReplayIdentity GenericLink GenericDemandControl
open GenericProductCompletion GenericReplayLifecycle GenericCleanupControl
open GenericCleanupContext GenericRequestProvenance GenericProductProvenance

structure World where
  resources : GenericReplayLifecycle.World Nat Nat Nat Nat
  context : GenericCleanupControl.World Nat Nat Unit

def branch : Branch GenericDemand.Expr := ⟨[], .value⟩

def enterWorld (w : World) : World :=
  { w with resources := relocate (.capture 5) (.branch 7) w.resources }

def returnWorld (w : World) : World :=
  { w with resources := relocate (.branch 7) (.capture 5) w.resources }

def base : Contract GenericDemand.Expr Unit World Unit where
  certificate := fun _ => some ()
  sourceCertificate := fun _ _ => True
  sourceSegment := fun _ => [.value]
  translateFrame := fun _ frame => frame
  ready := fun _ _ => True
  pending := fun _ _ _ => True
  finished := fun _ _ _ => True
  consumed := fun _ _ => True
  framed := fun _ => True
  enter := fun _ _ before next _ after => next = branch ∧ after = enterWorld before
  settle := fun _ _ _ before _ after => after = returnWorld before
  enterSound := by
    intro mode support before next pending after expected ready framed entered cert
    rcases entered with ⟨rfl, rfl⟩
    exact ⟨trivial, trivial, rfl, rfl, trivial⟩
  settleSound := by
    intro mode pending next before residual after finished framed settled
    cases mode <;> exact ⟨trivial, trivial⟩
  settleCertificate := by intros; trivial

def keyed : KeyedContract GenericDemand.Expr Unit Nat Nat World Unit Unit Unit Unit where
  base := base
  source := fun _ => branch
  dependencies := fun _ => []
  live := fun _ _ => True
  enter := fun _ capture _ _ _ before next _ after =>
    capture = 5 ∧ next = branch ∧ after = enterWorld before
  settle := fun _ capture _ _ _ _ _ before _ after =>
    capture = 5 ∧ after = returnWorld before
  enterBase := by
    intro subject reply support before next pending after entered
    exact entered.2
  settleBase := by
    intro subject reply answer pending next before residual after settled
    exact settled.2
  resultDependencies := by
    intro subject reply answer pending next before residual after finished settled owner member
    cases member

def close : CloseContract Nat Nat Unit World (Obs Nat) where
  run key capture support before log after :=
    capture = 5 ∧ (GenericCleanupControl.closeContract Nat Nat Unit).run
      key capture support before.context log after.context ∧
    after.resources = relocate (.capture capture) .outside before.resources
  discharged key capture support w := capture = 5 ∧
    (GenericCleanupControl.closeContract Nat Nat Unit).discharged key capture support w.context ∧
    ∀ owner, w.resources.holder owner ≠ some (.capture capture)
  allowed := fun _ => True
  runDischarges := by
    intro key capture support before log after run
    refine ⟨run.1, (GenericCleanupControl.closeContract Nat Nat Unit).runDischarges
      key capture support before.context log after.context run.2.1, ?_⟩
    intro owner
    rw [run.2.2]
    simp only [relocate]
    split <;> simp_all
  runAllowed := by intros; trivial

theorem close_instrumented : Instruments close GenericCleanupControl.Step := by
  intro key capture support before log after run
  exact GenericCleanupControl.close_instrumented Nat Nat Unit
    key capture support before.context log after.context run.2.1

theorem path_context {before after events log}
    (subject : Subject Nat Nat Unit)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (path : Steps keyed close subject branchRun [] before events log after) :
    ∃ trace, recovered trace = log ∧
      (record candidatesAt trace).map Entry.effect = observationRequests log ∧
      (∀ entry ∈ record candidatesAt trace, ∃ state effect next,
        GenericCleanupControl.Step state (.request effect) next ∧
        entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩) ∧
      (∀ entry ∈ record candidatesAt trace, NotBlocked entry.resolution) := by
  obtain ⟨trace, exactLog, requests, _, origin⟩ :=
    product_request_correspondence keyed close subject branchRun []
      GenericCleanupControl.Step candidatesAt close_instrumented path
  refine ⟨trace, exactLog, requests, origin, ?_⟩
  intro entry member
  obtain ⟨state, effect, next, micro, same⟩ := origin entry member
  subst entry
  exact request_admitted micro

open GenericOwnedContextProductExample

def subject : Subject Nat Nat Unit := ⟨21, 5, (), .retained⟩
def demand : Language := [[.replay, .close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Nat Nat Unit Unit :=
  put (fun _ => none) 21 (readyEntry subject () demand demand)
def runningLedger : Ledger GenericDemand.Expr Unit Nat Nat Unit Unit :=
  put ledger 21 (runningEntry subject () demand demand () branch [.action .close] [])
def returnedLedger : Ledger GenericDemand.Expr Unit Nat Nat Unit Unit :=
  put runningLedger 21 (returnedEntry subject () demand demand)
def closedLedger : Ledger GenericDemand.Expr Unit Nat Nat Unit Unit :=
  put returnedLedger 21 (closedEntry subject () [[.finish]] [[.finish]])
def before : World := ⟨GenericReplayLifecycle.initial, ⟨21, 5, (), armed⟩⟩
def during : World := enterWorld before
def returned : World := returnWorld during
def after : World := ⟨relocate (.capture 5) .outside returned.resources, ⟨21, 5, (), done⟩⟩
def initial : Machine Unit Nat Nat World Unit Unit :=
  ⟨.action .replay, [.action .close], ⟨ledger, before,
    GenericControlOwnership.clauseControl 21 .ready [.action .close] []⟩⟩
def final : Machine Unit Nat Nat World Unit Unit :=
  ⟨.value, [], ⟨put closedLedger 21 (doneEntry subject ()), after, []⟩⟩
def branchRun : Branch GenericDemand.Expr → World → World → Prop := fun _ before after => after = before

def log : List (Obs Nat) := [.start, .effect 5, .request 7, .reply 7, .finish]

theorem close_run : close.run 21 5 () returned log after := by
  refine ⟨rfl, ?_, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, located, contextual_run, rfl⟩

theorem completed_path : Steps keyed close subject branchRun [] (.active initial)
    [.replay, .close, .finish] log (.finished final) := by
  have guard : ReadyGuard subject.mode demand demand := ⟨by intro t h; exact h, by decide⟩
  have head : ∃ tail, Use.replay :: tail ∈ demand := ⟨[.close, .finish], by decide⟩
  have lookup : ledger 21 = some (readyEntry subject () demand demand) := put_same _ _ _
  have runningReady : runningLedger 21 = some (runningEntry subject () demand demand () branch [.action .close] []) := by
    simp [runningLedger, put]
  have returnedReady : returnedLedger 21 = some (readyEntry subject () [[.close, .finish]] [[.close, .finish]]) := by
    change put runningLedger 21 (returnedEntry subject () demand demand) 21 = _
    rw [put_same]
    rfl
  have closedReady : closedLedger subject.key = some (closedEntry subject () [[.finish]] [[.finish]]) :=
    put_same _ _ _
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.replayEnter (contract := keyed) [.action .close] ledger before during
      () () demand demand () branch lookup ⟨rfl, rfl, rfl⟩)
    (ready_replay_guard subject _ () demand demand lookup guard head))
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.branchDone [.action .close] runningLedger during during () demand demand ()
      branch runningReady rfl trivial)
    (running_replay_guard subject _ () demand demand () branch [.action .close] [] runningReady))
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.replayReturn (contract := keyed) [.action .close] runningLedger during returned () () demand demand () ()
      branch runningReady trivial ⟨rfl, rfl⟩)
    (running_replay_guard subject _ () demand demand () branch [.action .close] [] runningReady))
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.administrative .value (.action .close) [.action .close] []
      returnedLedger returned () [[.close, .finish]] [[.close, .finish]] returnedReady (.returnLet _ _))
    (nonreplay_guard subject _ (by decide)))
  apply Steps.cons (Step.closeCapture (close := close) [] returnedLedger returned after ()
    [[.close, .finish]] [[.close, .finish]] log returnedReady
    ⟨by intro t h; exact h, by decide⟩ ⟨[.finish], by decide⟩ close_run)
  apply Steps.cons (Step.finishClosed (subject := subject) closedLedger after () [[.finish]] [[.finish]] closedReady
    (by intro t h; exact h) (by decide) (close.runDischarges 21 5 () returned log after close_run))
  exact .refl _

theorem completed_path_evidence :
    during.resources.holder 1 = some (.branch 7) ∧
    during.resources.holder 2 = some (.branch 7) ∧
    returned.resources.holder 1 = some (.capture 5) ∧
    after.resources.holder 1 = some .outside ∧
    after.resources.holder 2 = some .outside ∧
    after.resources.holder 9 = GenericReplayLifecycle.initial.holder 9 ∧
    ReferencesLive after.resources ∧
    ∃ trace, recovered trace = log ∧
      (record candidatesAt trace).map Entry.effect = observationRequests log ∧
      (∀ entry ∈ record candidatesAt trace, NotBlocked entry.resolution) := by
  obtain ⟨trace, exactLog, requests, _, notBlocked⟩ := path_context subject branchRun completed_path
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, trace, exactLog, requests, notBlocked⟩
  exact relocate_refs_live _ _ _ retained_return_restores_owners.2.2.2

end GenericLifecycleContextProduct

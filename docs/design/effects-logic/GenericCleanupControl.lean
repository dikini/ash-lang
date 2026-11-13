import GenericProductProvenance

/-!
A bounded interpreter-context experiment. Each request reads the ordered
candidate stack from its actual cleanup control state. Local handlers may be
pushed and popped while running; captured closing boundaries and surviving
outer candidates are supplied as the initial structural context. A removed
nearest match blocks an admitted request. An unresolved request may suspend
and later resume if an external reply is supplied. Neither construction of
Ash's closing context nor the external reply is derived here.

The product adapter summarizes a supplied completed run atomically. It does
not establish that an Ash interpreter implements this transition system, nor
that other computations cannot observe the intermediate suspension.
-/

namespace GenericCleanupControl

open GenericCleanupContext GenericRequestProvenance GenericProductProvenance
open GenericCleanupMicrosteps GenericProductCompletion

inductive Phase where
  | armed | running | suspended (request : Nat) (selected : Resolution) | done
  deriving DecidableEq, Repr

structure Control where
  phase : Phase
  localHandlers : List Candidate
  closingBoundaries : List Candidate
  survivingOuter : List Candidate
  deriving DecidableEq, Repr

def candidatesAt (state : Control) : List Candidate :=
  state.localHandlers ++ state.closingBoundaries ++ state.survivingOuter

inductive NotBlocked : Resolution → Prop where
  | usable (identity) : NotBlocked (.usable identity)
  | unresolved : NotBlocked .unresolved

/-- Requests emit no separate effect event; their request label remains observable. -/
inductive Step : Control → Label (Obs Nat) → Control → Prop where
  | start (s) (phase : s.phase = .armed) :
      Step s (.emit .start) { s with phase := .running }
  | effect (s) (phase : s.phase = .running) (event : Nat) :
      Step s (.emit (.effect event)) s
  | push (s) (phase : s.phase = .running) (handler : Candidate)
      (usable : handler.status = .usable) :
      Step s .silent { s with localHandlers := handler :: s.localHandlers }
  | pop (s) (phase : s.phase = .running) (handler : Candidate) (rest : List Candidate)
      (top : s.localHandlers = handler :: rest) :
      Step s .silent { s with localHandlers := rest }
  | request (s) (phase : s.phase = .running) (effect : Nat)
      (admitted : NotBlocked (resolve effect (candidatesAt s))) :
      Step s (.request effect)
        { s with phase := .suspended effect (resolve effect (candidatesAt s)) }
  | reply (s) (request : Nat) (selected : Resolution)
      (phase : s.phase = .suspended request selected) :
      Step s (.emit (.reply request)) { s with phase := .running }
  | finish (s) (phase : s.phase = .running) :
      Step s (.emit .finish) { s with phase := .done }

theorem step_labels {before after : Control} {mark : Label (Obs Nat)}
    (step : Step before mark after) : labelOK mark := by
  cases step <;> trivial

theorem step_context_stable {before after : Control} {mark : Label (Obs Nat)}
    (step : Step before mark after) :
    before.closingBoundaries = after.closingBoundaries ∧
      before.survivingOuter = after.survivingOuter := by
  cases step <;> exact ⟨rfl, rfl⟩

theorem run_context_stable {before after : Control} {trace : Trace Control Nat}
    (run : Run Step before after trace) :
    before.closingBoundaries = after.closingBoundaries ∧
      before.survivingOuter = after.survivingOuter := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | cons micro tail ih =>
    have stable := step_context_stable micro
    exact ⟨stable.1.trans ih.1, stable.2.trans ih.2⟩

theorem run_labels {before after : Control} {trace : Trace Control Nat}
    (run : Run Step before after trace) : ∀ item ∈ trace, labelOK item.2 := by
  induction run with
  | nil => simp
  | cons micro tail ih =>
    intro item member
    rcases List.mem_cons.mp member with same | later
    · subst item; exact step_labels micro
    · exact ih item later

theorem request_admitted {before after : Control} {effect : Nat}
    (step : Step before (.request effect) after) :
    NotBlocked (resolve effect (candidatesAt before)) := by
  cases step with
  | request _ _ admitted => exact admitted

theorem no_removed_request {before after : Control} {effect : Nat}
    (prior outer : List Candidate) (removed : Candidate)
    (contextEq : candidatesAt before = prior ++ removed :: outer)
    (misses : ∀ c ∈ prior, c.effect ≠ effect)
    (same : removed.effect = effect) (absent : removed.status = .removed) :
    ¬ Step before (.request effect) after := by
  intro micro
  have admitted := request_admitted micro
  rw [contextEq, nearest_removed_blocks effect prior outer removed misses same absent] at admitted
  cases admitted

theorem every_recorded_request_not_blocked {before after : Control}
    {trace : Trace Control Nat} (run : Run Step before after trace)
    {entry : Entry} (member : entry ∈ record candidatesAt trace) :
    NotBlocked entry.resolution := by
  obtain ⟨state, effect, next, micro, same⟩ := recorded_step candidatesAt run member
  subst entry
  exact request_admitted micro

theorem suspended_only_reply {s after : Control} {mark : Label (Obs Nat)}
    {request : Nat} {selected : Resolution} (phase : s.phase = .suspended request selected)
    (micro : Step s mark after) : mark = .emit (.reply request) ∧ after.phase = .running := by
  cases micro <;> simp_all

/-- The surrounding world retains the key and structural control. -/
structure World (Key Capture Support : Type) where
  key : Key
  capture : Capture
  support : Support
  control : Control

/-- A close is a supplied complete contextual cleanup run, with its entire
ordered trace retained. Local-handler silent steps do not produce observations. -/
def closeContract (Key Capture Support : Type) :
    CloseContract Key Capture Support (World Key Capture Support) (Obs Nat) where
  run key capture support before log after :=
    before.key = key ∧ before.capture = capture ∧ before.support = support ∧
    before.control.phase = .armed ∧ after.key = key ∧ after.capture = capture ∧
    after.support = support ∧ after.control.phase = .done ∧
    ∃ trace, Run Step before.control after.control trace ∧ recovered trace = log
  discharged key capture support world :=
    world.key = key ∧ world.capture = capture ∧ world.support = support ∧
    world.control.phase = .done
  allowed := fun _ ↦ True
  runDischarges := by
    intro key capture support before log after run
    exact ⟨run.2.2.2.2.1, run.2.2.2.2.2.1, run.2.2.2.2.2.2.1, run.2.2.2.2.2.2.2.1⟩
  runAllowed := by intros; trivial

theorem close_instrumented (Key Capture Support : Type) :
    Instruments (closeContract Key Capture Support) Step := by
  intro key capture support before log after run
  obtain ⟨trace, path, exactLog⟩ := run.2.2.2.2.2.2.2.2
  exact ⟨before.control, after.control, trace, path, exactLog, run_labels path⟩

/-- Product provenance now uses the candidate stack in each actual cleanup
control state. It still assumes a supplied product path and complete runs. -/
theorem product_context_correspondence [DecidableEq Key]
    (contract : GenericReplayIdentity.KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support) Support Reply Answer Owner)
    (subject : GenericReplayIdentity.Subject Key Capture Cert)
    (branchRun : GenericReplayBridge.Branch GenericDemand.Expr → World Key Capture Support →
      World Key Capture Support → Prop) (outer : List GenericDemand.Expr)
    {before after events log}
    (path : Steps contract (closeContract Key Capture Support) subject branchRun outer
      before events log after) :
    ∃ trace, recovered trace = log ∧
      (record candidatesAt trace).map Entry.effect = observationRequests log ∧
      (∀ entry ∈ record candidatesAt trace, ∃ state effect next,
        Step state (.request effect) next ∧
        entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩) ∧
      (∀ entry ∈ record candidatesAt trace, NotBlocked entry.resolution) := by
  obtain ⟨trace, exactLog, requests, _, origin⟩ :=
    product_request_correspondence contract (closeContract Key Capture Support) subject branchRun
      outer Step candidatesAt (close_instrumented Key Capture Support) path
  refine ⟨trace, exactLog, requests, origin, ?_⟩
  intro entry member
  obtain ⟨state, effect, next, micro, same⟩ := origin entry member
  subst entry
  exact request_admitted micro

end GenericCleanupControl

namespace GenericCleanupControlExample

open GenericCleanupContext GenericRequestProvenance GenericProductProvenance
open GenericCleanupControl

def base : Control := ⟨.running, [], [removedSource], [outsideSame]⟩
def localInstalled : Control := { base with localHandlers := [localSame] }
def waiting : Control := { localInstalled with phase := .suspended 7 (.usable 40) }
def resumed : Control := { waiting with phase := .running }

def located : Trace Control Nat :=
  [(base, .silent), (localInstalled, .request 7), (waiting, .emit (.reply 7)),
    (resumed, .silent)]

/-- The action-local handler catches the first request; the following pop
exposes the removed boundary again. -/
theorem local_request_then_pop : Run Step base base located := by
  apply Run.cons (middle := localInstalled)
  · exact Step.push base rfl localSame rfl
  apply Run.cons (middle := waiting)
  · apply Step.request localInstalled rfl 7
    exact .usable 40
  apply Run.cons (middle := resumed)
  · exact Step.reply waiting 7 (.usable 40) rfl
  apply Run.cons (middle := base)
  · exact Step.pop resumed rfl localSame [] rfl
  exact Run.nil base

example : record candidatesAt located =
    [⟨7, [localSame, removedSource, outsideSame], .usable 40⟩] := by decide

example : ∀ next, ¬ Step base (.request 7) next := by
  intro next
  exact no_removed_request [] [outsideSame] removedSource rfl (by simp) rfl rfl

/-- The silent request remains in request records despite emitting no event. -/
example : events ([(localInstalled, .request 7)] : Trace Control Nat) = ([] : List (Obs Nat)) ∧
    (record candidatesAt ([(localInstalled, .request 7)] : Trace Control Nat)).map Entry.effect = [7] := by decide

/-- No candidate inside this modeled context means outward suspension, not
proof that an external interpreter or reply exists. -/
def outward : Control := ⟨.running, [], [], []⟩
def outwardWaiting : Control := { outward with phase := .suspended 9 .unresolved }

example : Step outward (.request 9) outwardWaiting := by
  apply Step.request outward rfl 9
  exact .unresolved

end GenericCleanupControlExample

namespace GenericCleanupControlProductExample

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericProductCompletion GenericCleanupMicrosteps
open GenericCleanupContext GenericCleanupControl GenericRequestProvenance GenericProductProvenance

abbrev W := World Nat Nat Nat

def branch : Branch GenericDemand.Expr := ⟨[], .value⟩

def baseContract : Contract GenericDemand.Expr Unit W Nat where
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
  base := baseContract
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

def subject : Subject Nat Nat Unit := ⟨1, 2, (), .retained⟩
def policy : Language := [[.close, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put (fun _ ↦ none) 1 (readyEntry subject 3 policy policy)
def closedLedger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put ledger 1 (closedEntry subject 3 [[.finish]] [[.finish]])
def finishedLedger : Ledger GenericDemand.Expr Unit Nat Nat Nat Unit :=
  put closedLedger 1 (doneEntry subject 3)

def armed : Control := ⟨.armed, [localSame], [removedSource], [outsideSame]⟩
def running : Control := { armed with phase := .running }
def waiting : Control := { running with phase := .suspended 7 (.usable 40) }
def done : Control := { running with phase := .done }
def before : W := ⟨1, 2, 3, armed⟩
def after : W := ⟨1, 2, 3, done⟩
def observe : List (Obs Nat) := [.start, .request 7, .reply 7, .finish]
def located : Trace Control Nat :=
  [(armed, .emit .start), (running, .request 7),
    (waiting, .emit (.reply 7)), (running, .emit .finish)]

theorem cleanup_run : Run GenericCleanupControl.Step armed done located := by
  apply Run.cons (middle := running)
  · exact GenericCleanupControl.Step.start armed rfl
  apply Run.cons (middle := waiting)
  · apply GenericCleanupControl.Step.request running rfl 7
    exact .usable 40
  apply Run.cons (middle := running)
  · exact GenericCleanupControl.Step.reply waiting 7 (.usable 40) rfl
  apply Run.cons (middle := done)
  · exact GenericCleanupControl.Step.finish running rfl
  exact Run.nil done

theorem close_run : (closeContract Nat Nat Nat).run 1 2 3 before observe after := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, located, cleanup_run, rfl⟩

theorem product_path : GenericProductCompletion.Steps keyed (closeContract Nat Nat Nat)
    subject (fun _ _ _ ↦ True) []
    (.active ⟨.action .close, [], ⟨ledger, before,
      GenericControlOwnership.clauseControl 1 .ready [] []⟩⟩)
    [.close, .finish] observe
    (.finished ⟨.value, [], ⟨finishedLedger, after, []⟩⟩) := by
  have guard : ReadyGuard subject.mode policy policy :=
    ⟨by intro trace member; exact member, by decide⟩
  have head : ∃ tail, Use.close :: tail ∈ policy := ⟨[.finish], by decide⟩
  have selected : ledger subject.key = some (readyEntry subject 3 policy policy) := by
    exact put_same _ _ _
  have closed : closedLedger subject.key = some (closedEntry subject 3 [[.finish]] [[.finish]]) := by
    exact put_same _ _ _
  have discharged : (closeContract Nat Nat Nat).discharged subject.key subject.capture 3 after :=
    ⟨rfl, rfl, rfl, rfl⟩
  apply GenericProductCompletion.Steps.cons
    (GenericProductCompletion.Step.closeCapture [] ledger before after 3 policy policy observe
      selected guard head close_run)
  apply GenericProductCompletion.Steps.cons
    (GenericProductCompletion.Step.finishClosed closedLedger after 3 [[.finish]] [[.finish]]
      closed (by intro trace member; exact member) (by decide) discharged)
  exact .refl _

example : record candidatesAt located =
    [⟨7, [localSame, removedSource, outsideSame], .usable 40⟩] := by decide

end GenericCleanupControlProductExample

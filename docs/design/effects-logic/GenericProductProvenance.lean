import GenericProductCompletion
import GenericCleanupMicrosteps
import GenericCleanupCloseRefinement
import GenericCleanupProductExample
import GenericProvenanceLog

/-!
An explicit instrumentation hypothesis relates each product close to a finite
instrumented micro-run. Non-close product activity need not be part of that
micro-run, so a path yields a concatenation of separately witnessed runs, not
one invented globally contiguous run. Request labels retain the state before
each step. The experiment assumes the close refinement, step relation and
context extractor; it does not derive them from Ash or establish interactive
atomicity.
-/

namespace GenericProductProvenance

open GenericLink GenericControlIntegration GenericReplayBridge GenericReplayIdentity
open GenericDemandControl GenericProductCompletion GenericRequestProvenance
open GenericCleanupMicrosteps GenericCleanupContext GenericProvenanceLog

variable {Cert Key Capture World Support Reply Answer Owner State Effect : Type}

abbrev Obs (Effect : Type) := Observation Nat Effect
abbrev Trace (State Effect : Type) := List (Located State (Obs Effect))

/-- A request is a request label, never an emitted event disguised as one. -/
def labelOK : Label (Obs Effect) → Prop
  | .emit (.request _) => False
  | _ => True

/-- Recover every close observation, including replies and silent-effect requests. -/
def recovered : Trace State Effect → List (Obs Effect)
  | [] => []
  | (_, .silent) :: rest => recovered rest
  | (_, .request effect) :: rest => .request effect :: recovered rest
  | (_, .emit obs) :: rest => obs :: recovered rest

def observationRequests : List (Obs Effect) → List Nat
  | [] => []
  | .request effect :: rest => effect :: observationRequests rest
  | _ :: rest => observationRequests rest

def valid (step : State → Label (Obs Effect) → State → Prop)
    (trace : Trace State Effect) : Prop :=
  (∀ item ∈ trace, labelOK item.2) ∧
  (∀ state effect, (state, .request effect) ∈ trace →
    ∃ next, step state (.request effect) next)

theorem run_valid (step : State → Label (Obs Effect) → State → Prop)
    {first last : State} {trace : Trace State Effect}
    (run : Run step first last trace) (labels : ∀ item ∈ trace, labelOK item.2) :
    valid step trace := by
  refine ⟨labels, ?_⟩
  intro state effect member
  exact request_origin run member

theorem valid_append (step : State → Label (Obs Effect) → State → Prop)
    {left right : Trace State Effect} (vl : valid step left) (vr : valid step right) :
    valid step (left ++ right) := by
  constructor
  · intro item member
    rcases List.mem_append.mp member with h | h
    · exact vl.1 item h
    · exact vr.1 item h
  · intro state effect member
    rcases List.mem_append.mp member with h | h
    · exact vl.2 state effect h
    · exact vr.2 state effect h

theorem recovered_append (left right : Trace State Effect) :
    recovered (left ++ right) = recovered left ++ recovered right := by
  induction left with
  | nil => rfl
  | cons item tail ih =>
    rcases item with ⟨state, label⟩
    cases label <;> simp [recovered, ih]

theorem requests_recovered (trace : Trace State Effect)
    (labels : ∀ item ∈ trace, labelOK item.2) :
    observationRequests (recovered trace) = requests trace := by
  induction trace with
  | nil => rfl
  | cons item tail ih =>
    rcases item with ⟨state, label⟩
    have rest : ∀ item ∈ tail, labelOK item.2 := by
      intro item member
      exact labels item (by simp [member])
    have good := labels (state, label) (by simp)
    cases label with
    | silent => simpa [recovered, observationRequests, requests] using ih rest
    | request effect => simpa [recovered, observationRequests, requests] using ih rest
    | emit obs =>
      have tailEq := ih rest
      cases obs <;> simp_all [labelOK, recovered, observationRequests, requests]

/-- The instrumentation relates this exact keyed close to a real supplied run.
It requires all close observations to be recovered in order and prevents a
request from being hidden in an event label. -/
def Instruments (close : CloseContract Key Capture Support World (Obs Effect))
    (step : State → Label (Obs Effect) → State → Prop) : Prop :=
  ∀ key capture support before log after,
    close.run key capture support before log after →
      ∃ first last trace, Run step first last trace ∧ recovered trace = log ∧
        ∀ item ∈ trace, labelOK item.2

theorem step_instrumented [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World (Obs Effect))
    (subject : Subject Key Capture Cert) (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) (step : State → Label (Obs Effect) → State → Prop)
    (instrument : Instruments close step) {before after events log}
    (transition : GenericProductCompletion.Step contract close subject branchRun outer
      before events log after) :
    ∃ trace, recovered trace = log ∧ valid step trace := by
  cases transition with
  | closeCapture _ _ _ _ _ _ _ _ _ _ _ run =>
    obtain ⟨_, _, trace, executed, exactLog, labels⟩ := instrument _ _ _ _ _ _ run
    exact ⟨trace, exactLog, run_valid step executed labels⟩
  | prior => exact ⟨[], rfl, by simp [valid]⟩
  | administrativeClosed => exact ⟨[], rfl, by simp [valid]⟩
  | finishMoved => exact ⟨[], rfl, by simp [valid]⟩
  | finishClosed => exact ⟨[], rfl, by simp [valid]⟩

theorem path_instrumented [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World (Obs Effect))
    (subject : Subject Key Capture Cert) (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) (step : State → Label (Obs Effect) → State → Prop)
    (instrument : Instruments close step) {before after events log}
    (path : GenericProductCompletion.Steps contract close subject branchRun outer
      before events log after) :
    ∃ trace, recovered trace = log ∧ valid step trace := by
  induction path with
  | refl => exact ⟨[], rfl, by simp [valid]⟩
  | cons transition rest ih =>
    obtain ⟨left, leq, vl⟩ := step_instrumented contract close subject branchRun outer step instrument transition
    obtain ⟨right, req, vr⟩ := ih
    exact ⟨left ++ right, by rw [recovered_append, leq, req], valid_append step vl vr⟩

/-- For the supplied instrumentation, completed product cleanup observations
have exact request identity, order and multiplicity, and each recorded context
comes from the actual pre-state of a modeled microstep. -/
theorem product_request_correspondence [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World (Obs Effect))
    (subject : Subject Key Capture Cert) (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) (step : State → Label (Obs Effect) → State → Prop)
    (candidatesAt : State → List Candidate) (instrument : Instruments close step)
    {before after events log}
    (path : GenericProductCompletion.Steps contract close subject branchRun outer
      before events log after) :
    ∃ trace, recovered trace = log ∧
      (record candidatesAt trace).map Entry.effect = observationRequests log ∧
      decode (encode candidatesAt trace) = visible candidatesAt trace ∧
      (∀ entry ∈ record candidatesAt trace, ∃ state effect next,
        step state (.request effect) next ∧
        entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩) := by
  obtain ⟨trace, exactLog, good⟩ := path_instrumented contract close subject branchRun outer step instrument path
  refine ⟨trace, exactLog, ?_, exact_chronology candidatesAt trace, ?_⟩
  · rw [request_exact, ← requests_recovered trace good.1, exactLog]
  · intro entry member
    obtain ⟨state, effect, actual, same⟩ := record_origin candidatesAt member
    obtain ⟨next, micro⟩ := good.2 state effect actual
    exact ⟨state, effect, next, micro, same⟩

end GenericProductProvenance


namespace GenericCleanupInstrumentation

open GenericProductProvenance GenericCleanupMicrosteps GenericCleanupCloseRefinement
open GenericRequestProvenance

variable {Effect : Type}

/-- History is part of this toy pre-state, allowing the supplied context
extractor to vary at distinct requests. It is not an Ash interpreter state. -/
abbrev State (Effect : Type) := Phase Nat × List (Obs Effect)

def label : Obs Effect → Label (Obs Effect)
  | .request effect => .request effect
  | observation => .emit observation

def step (before : State Effect) (mark : Label (Obs Effect)) (after : State Effect) : Prop :=
  ∃ observation, GenericCleanupMicrosteps.Step before.1 observation after.1 ∧
    mark = label observation ∧ after.2 = before.2 ++ [observation]

theorem label_valid (observation : Obs Effect) : labelOK (label observation) := by
  cases observation <;> trivial

/-- Convert an existing admitted cleanup run, preserving its exact
observations and the pre-step history at each request. -/
theorem instrument_run (allowed : Obs Effect → Prop)
    {before after : Phase Nat} {observations : List (Obs Effect)}
    (path : AdmittedSteps allowed before observations after) (history : List (Obs Effect)) :
    ∃ trace, Run step (before, history) (after, history ++ observations) trace ∧
      recovered trace = observations ∧ ∀ item ∈ trace, labelOK item.2 := by
  induction path generalizing history with
  | refl phase =>
    exact ⟨[], by simpa using Run.nil (phase, history), rfl, by simp⟩
  | @cons first observation middle observations last micro admitted rest ih =>
    obtain ⟨trace, run, same, labels⟩ := ih (history ++ [observation])
    let start : State Effect := (first, history)
    let next : State Effect := (middle, history ++ [observation])
    have micro' : step start (label observation) next := ⟨observation, micro, rfl, rfl⟩
    have run' : Run step next (last, history ++ observation :: observations) trace := by
      simpa [List.append_assoc] using run
    refine ⟨(start, label observation) :: trace, Run.cons micro' run', ?_, ?_⟩
    · cases observation <;> simp [label, recovered, same]
    · intro item member
      simp only [List.mem_cons] at member
      rcases member with rfl | later
      · exact label_valid observation
      · exact labels item later

/-- The earlier microstep-backed close satisfies the explicit instrumentation
premise. This derives provenance from that model's own admitted path; the
state-to-candidates map and its relationship to an interpreter remain supplied. -/
theorem close_instrumented (Key Capture Support : Type) (allowed : Obs Effect → Prop) :
    Instruments (closeContract Key Capture Support Nat Effect allowed) (step (Effect := Effect)) := by
  intro key capture support before log after run
  obtain ⟨_, _, _, _, _, path⟩ := run
  obtain ⟨trace, executed, same, labels⟩ := instrument_run allowed path []
  exact ⟨_, _, trace, executed, same, labels⟩

end GenericCleanupInstrumentation


namespace GenericProductProvenanceExample

open GenericProductProvenance GenericCleanupInstrumentation GenericCleanupMicrosteps
open GenericCleanupProductExample GenericCleanupContext GenericRequestProvenance

abbrev S := GenericCleanupInstrumentation.State Nat

def sampleTrace : Trace S Nat :=
  [ ((.armed, []), .emit .start),
    ((.running, [.start]), .emit (.effect 5)),
    ((.running, [.start, .effect 5]), .request 7),
    ((.suspended 7, [.start, .effect 5, .request 7]), .emit (.reply 7)),
    ((.running, [.start, .effect 5, .request 7, .reply 7]), .emit .finish) ]

def sampleCandidates (state : S) : List Candidate :=
  if state.2 = [.start, .effect 5] then [removedSource, outsideSame] else [localSame]

theorem sample_run : Run step (.armed, []) (.done, observe) sampleTrace := by
  apply Run.cons (middle := (.running, [.start]))
  · exact ⟨.start, GenericCleanupMicrosteps.Step.start, rfl, rfl⟩
  apply Run.cons (middle := (.running, [.start, .effect 5]))
  · exact ⟨.effect 5, GenericCleanupMicrosteps.Step.effect 5, rfl, rfl⟩
  apply Run.cons (middle := (.suspended 7, [.start, .effect 5, .request 7]))
  · exact ⟨.request 7, GenericCleanupMicrosteps.Step.request 7, rfl, rfl⟩
  apply Run.cons (middle := (.running, [.start, .effect 5, .request 7, .reply 7]))
  · exact ⟨.reply 7, GenericCleanupMicrosteps.Step.reply 7, rfl, rfl⟩
  apply Run.cons (middle := (.done, observe))
  · exact ⟨.finish, GenericCleanupMicrosteps.Step.finish, rfl, rfl⟩
  exact Run.nil _

theorem sample_observations : recovered sampleTrace = observe := rfl

theorem sample_context : record sampleCandidates sampleTrace =
    [⟨7, [removedSource, outsideSame], .blocked 10⟩] := by decide

/-- The permissive close contract admits a product completion even when the
supplied request context would reject this particular observed request. A
context admissibility check is a further premise, not a derived product guard. -/
theorem completed_but_context_rejects :
    GenericProductCompletion.Steps keyed close subject (fun _ _ _ ↦ True) []
      (.active ⟨.action .close, [], ⟨ledger, GenericCleanupCloseRefinement.sampleBefore,
        GenericControlOwnership.clauseControl 1 .ready [] []⟩⟩)
      [.close, .finish] observe
      (.finished ⟨.value, [], ⟨finishedLedger, GenericCleanupCloseRefinement.sampleAfter, []⟩⟩) ∧
    Run step (.armed, []) (.done, observe) sampleTrace ∧
    recovered sampleTrace = observe ∧ ¬ admissible (record sampleCandidates sampleTrace) := by
  refine ⟨micro_backed_product_close_finish, sample_run, sample_observations, ?_⟩
  rw [sample_context]
  intro checked
  obtain ⟨identity, impossible⟩ := checked ⟨7, [removedSource, outsideSame], .blocked 10⟩ (by simp)
  cases impossible

end GenericProductProvenanceExample

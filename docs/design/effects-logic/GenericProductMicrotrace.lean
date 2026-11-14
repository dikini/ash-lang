import GenericCleanupCloseRefinement

/-!
A product-path audit of the one-owner microstep close adapter. Each recorded
close is tied to the actual keyed product step where it occurred; its complete
microtrace is included, in order, in the product cleanup log. The audit does
not refine the atomic step into an interactive machine, or constrain arbitrary
branch-world transitions. Existence of each completed micro-run is assumed.
-/

namespace GenericProductMicrotrace

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericProductCompletion GenericCleanupMicrosteps GenericCleanupCloseRefinement

variable {Cert Key Capture Support Reply Answer Owner Request Effect : Type}

structure CloseRecord (Key Capture Support Request Effect : Type) where
  support : Support
  before : World Key Capture Support Request
  trace : List (Observation Request Effect)
  after : World Key Capture Support Request

/-- This records the decomposition in actual product-step order, including
    every non-close step, rather than merely choosing subsequences of a log. -/
inductive Audit [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop)
    (outer : List GenericDemand.Expr) :
    Configuration Cert Key Capture (World Key Capture Support Request) Support Reply →
    List GenericDemand.Event → List (Observation Request Effect) →
    List (CloseRecord Key Capture Support Request Effect) →
    Configuration Cert Key Capture (World Key Capture Support Request) Support Reply → Prop where
  | refl (state) : Audit contract allowed subject branchRun outer state [] [] [] state
  | silent {first middle last events tail log records}
      (step : Step contract (closeContract Key Capture Support Request Effect allowed)
        subject branchRun outer first events [] middle)
      (rest : Audit contract allowed subject branchRun outer middle tail log records last) :
      Audit contract allowed subject branchRun outer first (events ++ tail) log records last
  | close (stack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply)
      (before after : World Key Capture Support Request)
      (support : Support) (demand policy : Language)
      (trace : List (Observation Request Effect))
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (guard : ReadyGuard subject.mode demand policy)
      (head : ∃ tail, Use.close :: tail ∈ demand)
      (run : (closeContract Key Capture Support Request Effect allowed).run
        subject.key subject.capture support before trace after)
      {last tail log records}
      (rest : Audit contract allowed subject branchRun outer
        (.active ⟨.value, stack,
          ⟨put ledger subject.key (closedEntry subject support
            (derivative .close demand) (derivative .close policy)), after,
            GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩)
        tail log records last) :
      Audit contract allowed subject branchRun outer
        (.active ⟨.action .close, stack, ⟨ledger, before,
          GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩)
        ([.close] ++ tail) (trace ++ log) (⟨support, before, trace, after⟩ :: records) last

/-- Every supplied product path has an audit with the same transitions and log. -/
theorem audit_path [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop) (outer : List GenericDemand.Expr)
    {first last events log}
    (path : Steps contract (closeContract Key Capture Support Request Effect allowed)
      subject branchRun outer first events log last) :
    ∃ records, Audit contract allowed subject branchRun outer first events log records last := by
  induction path with
  | refl state => exact ⟨[], .refl state⟩
  | cons step rest ih =>
    obtain ⟨records, audit⟩ := ih
    cases step with
    | prior step guard => exact ⟨records, .silent (.prior step guard) audit⟩
    | administrativeClosed expression next stack nextStack ledger world support demand policy lookup eval =>
      exact ⟨records, .silent (.administrativeClosed expression next stack nextStack ledger world support demand policy lookup eval) audit⟩
    | closeCapture stack ledger before after support demand policy trace lookup guard head run =>
      exact ⟨_, .close stack ledger before after support demand policy _ lookup guard head run audit⟩
    | finishMoved ledger world support demand policy lookup covered head discharged =>
      exact ⟨records, .silent (.finishMoved ledger world support demand policy lookup covered head discharged) audit⟩
    | finishClosed ledger world support demand policy lookup covered head discharged =>
      exact ⟨records, .silent (.finishClosed ledger world support demand policy lookup covered head discharged) audit⟩

/-- The product log is exactly the in-order concatenation of the audited
    microtraces; every record is an actual run for the keyed subject. -/
theorem audit_records [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop) (outer : List GenericDemand.Expr)
    {first last events log records}
    (audit : Audit contract allowed subject branchRun outer first events log records last) :
    log = records.flatMap CloseRecord.trace ∧
      ∀ record ∈ records, (closeContract Key Capture Support Request Effect allowed).run
        subject.key subject.capture record.support record.before record.trace record.after := by
  induction audit with
  | refl => simp
  | silent _ _ ih => exact ih
  | close stack ledger before after support demand policy trace lookup guard head run rest ih =>
    constructor
    · simp only [List.flatMap_cons, ih.1]
    · intro record member
      rcases List.mem_cons.mp member with same | later
      · subst record; exact run
      · exact ih.2 record later

/-- Each recorded completed close discharges its owner, preserves all admitted
    observations and retains the completion obligation at each unfinished prefix. -/
theorem recorded_close_properties
    (allowed : Observation Request Effect → Prop) (subject : Subject Key Capture Cert)
    (record : CloseRecord Key Capture Support Request Effect)
    (run : (closeContract Key Capture Support Request Effect allowed).run
      subject.key subject.capture record.support record.before record.trace record.after) :
    (closeContract Key Capture Support Request Effect allowed).discharged
      subject.key subject.capture record.support record.after ∧
    startCount record.trace = 1 ∧ finishCount record.trace = 1 ∧
    (∀ observation ∈ record.trace, allowed observation) ∧
    (∀ history suffix, record.trace = history ++ suffix →
      startCount history = 1 → finishCount history = 0 →
      ∃ middle, AdmittedSteps allowed (.armed : Phase Request) history middle ∧
        AdmittedSteps allowed middle suffix .done ∧ required middle) := by
  refine ⟨(closeContract Key Capture Support Request Effect allowed).runDischarges _ _ _ _ _ _ run, ?_, ?_, ?_, ?_⟩
  · exact (close_run_accounting allowed _ _ _ _ _ _ run).1
  · exact (close_run_accounting allowed _ _ _ _ _ _ run).2
  · exact (closeContract Key Capture Support Request Effect allowed).runAllowed _ _ _ _ _ _ run
  · intro history suffix eq started unfinished
    rw [eq] at run
    exact close_run_prefix_required allowed _ _ _ _ _ _ _ run started unfinished


/-- A finished product trace carries an ordered witness for every close log
    segment, including its keyed discharge and each unfinished prefix. -/
theorem completed_product_audit [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Key Capture Support Request) Support Reply Answer Owner)
    (allowed : Observation Request Effect → Prop) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World Key Capture Support Request →
      World Key Capture Support Request → Prop) (outer : List GenericDemand.Expr)
    (initial final : Product Cert Key Capture (World Key Capture Support Request) Support Reply)
    (events : List GenericDemand.Event) (log : List (Observation Request Effect))
    (path : Steps contract (closeContract Key Capture Support Request Effect allowed)
      subject branchRun outer (.active initial) events log (.finished final)) :
    ∃ records, Audit contract allowed subject branchRun outer (.active initial) events log records
        (.finished final) ∧
      log = records.flatMap CloseRecord.trace ∧
      ∀ record ∈ records,
        (closeContract Key Capture Support Request Effect allowed).run
          subject.key subject.capture record.support record.before record.trace record.after ∧
        (closeContract Key Capture Support Request Effect allowed).discharged
          subject.key subject.capture record.support record.after ∧
        startCount record.trace = 1 ∧ finishCount record.trace = 1 ∧
        (∀ observation ∈ record.trace, allowed observation) ∧
        (∀ history suffix, record.trace = history ++ suffix →
          startCount history = 1 → finishCount history = 0 →
          ∃ middle, AdmittedSteps allowed (.armed : Phase Request) history middle ∧
            AdmittedSteps allowed middle suffix .done ∧ required middle) := by
  obtain ⟨records, audit⟩ := audit_path contract allowed subject branchRun outer path
  have recordsCorrect := audit_records contract allowed subject branchRun outer audit
  refine ⟨records, audit, recordsCorrect.1, ?_⟩
  intro record member
  have run := recordsCorrect.2 record member
  exact ⟨run, recorded_close_properties allowed subject record run⟩

end GenericProductMicrotrace

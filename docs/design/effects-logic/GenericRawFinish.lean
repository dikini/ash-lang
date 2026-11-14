import GenericRawCompletion

/-!
An unguarded terminal boundary after a raw active completion path. Finish
retains the keyed phase, control, and supplied discharge predicate, but removes
the demand and policy guards. This is an abstract model, not Ash simulation.
-/

namespace GenericRawFinish

open GenericLink GenericReplayBridge GenericReplayIdentity GenericControlIntegration
open GenericDemandControl GenericGuardedProduct GenericProductCompletion

variable {Cert Key Capture World Support Reply Answer Owner Obs : Type}

inductive Finish [DecidableEq Key]
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (outer : List GenericDemand.Expr) :
    Product Cert Key Capture World Support Reply → Product Cert Key Capture World Support Reply → Prop where
  | moved (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (consumedEntry subject support demand policy))
      (discharged : close.discharged subject.key subject.capture support world) :
      Finish close subject outer
        ⟨.value, [], ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed [] outer⟩⟩
        ⟨.value, [], ⟨put ledger subject.key (doneEntry subject support), world,
          outer.map GenericControlOwnership.Item.frame⟩⟩
  | closed (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (closedEntry subject support demand policy))
      (discharged : close.discharged subject.key subject.capture support world) :
      Finish close subject outer
        ⟨.value, [], ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed [] outer⟩⟩
        ⟨.value, [], ⟨put ledger subject.key (doneEntry subject support), world,
          outer.map GenericControlOwnership.Item.frame⟩⟩

/-- Raw finish at a reachable empty boundary satisfies the guarded finish rule. -/
theorem reachable_finish_lifts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current final : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : GenericRawCompletion.Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (finish : Finish close subject outer current final) :
    GenericProductCompletion.Step contract close subject branchRun outer
      (.active current) [.finish] [] (.finished final) := by
  cases finish with
  | moved ledger world support demand currentPolicy lookup discharged =>
    have guards := GenericRawCompletion.reached_finish_guard contract close subject branchRun outer
      initial _ policy events (consumedEntry subject support demand currentPolicy) demand currentPolicy
      start path covered rfl rfl lookup rfl
    exact .finishMoved ledger world support demand currentPolicy lookup guards.1 guards.2 discharged
  | closed ledger world support demand currentPolicy lookup discharged =>
    have guards := GenericRawCompletion.reached_finish_guard contract close subject branchRun outer
      initial _ policy events (closedEntry subject support demand currentPolicy) demand currentPolicy
      start path covered rfl rfl lookup rfl
    exact .finishClosed ledger world support demand currentPolicy lookup guards.1 guards.2 discharged

theorem append_steps [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    {first middle final : Configuration Cert Key Capture World Support Reply} {events tail log tailLog}
    (path : GenericProductCompletion.Steps contract close subject branchRun outer first events log middle)
    (finish : GenericProductCompletion.Steps contract close subject branchRun outer middle tail tailLog final) :
    GenericProductCompletion.Steps contract close subject branchRun outer
      first (events ++ tail) (log ++ tailLog) final := by
  induction path with
  | refl state => exact finish
  | cons step rest ih =>
    simpa [List.append_assoc] using GenericProductCompletion.Steps.cons step (ih finish)

/-- A raw active path followed by raw finish lifts to a guarded completed path. -/
theorem raw_complete_path_lifts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current final : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : GenericRawCompletion.Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (finish : Finish close subject outer current final) :
    ∃ log, GenericProductCompletion.Steps contract close subject branchRun outer
      (.active initial) (events ++ [.finish]) log (.finished final) := by
  obtain ⟨log, lifted⟩ := GenericRawCompletion.initial_path_lifts contract close subject branchRun outer
    initial current policy events start covered compatible path
  have last := reachable_finish_lifts contract close subject branchRun outer initial current final policy
    events start path covered finish
  have terminal := GenericProductCompletion.Steps.cons last (GenericProductCompletion.Steps.refl _)
  refine ⟨log, ?_⟩
  simpa using append_steps contract close subject branchRun outer lifted terminal

/-- The completed raw use trace belongs to the initial demand and policy. -/
theorem raw_completed_trace_accepted [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs) (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop) (outer : List GenericDemand.Expr)
    (initial current final : Product Cert Key Capture World Support Reply) (policy : Language)
    (events : List GenericDemand.Event)
    (start : Tracks subject initial policy [] initial)
    (path : GenericRawCompletion.Steps contract close subject branchRun outer initial events current)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode policy = true)
    (finish : Finish close subject outer current final) :
    ((events ++ [GenericDemand.Event.finish]).map encode) ∈ translatedDemand initial.expression initial.stack ∧
      ((events ++ [GenericDemand.Event.finish]).map encode) ∈ policy := by
  obtain ⟨log, lifted⟩ := raw_complete_path_lifts contract close subject branchRun outer initial current final
    policy events start path covered compatible finish
  exact GenericCompletionInvariant.completed_trace_accepted contract close subject branchRun outer
    initial final policy (events ++ [.finish]) log start lifted

end GenericRawFinish

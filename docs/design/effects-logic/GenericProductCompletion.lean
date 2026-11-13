import GenericDemandControl

/-!
A guarded extension of the toy demand/control product. Close is an atomic,
externally supplied keyed operation with an explicit cleanup-event log. Finish
removes the clause marker only at a consumed entry whose obligations are
supplied as discharged. The result remains a toy model: component availability,
authentic owner transfer, branch effects and answers, nested capture, cleanup
suspension and Ash simulation are not established here.
-/

namespace GenericProductCompletion

open GenericLink GenericControlIntegration GenericReplayBridge GenericReplayIdentity
open GenericDemandControl

variable {Cert Key Capture World Support Reply Answer Owner Obs : Type}

/-- The operation is indexed by actual subject and support; its laws are assumptions. -/
structure CloseContract (Key Capture Support World Obs : Type) where
  run : Key → Capture → Support → World → List Obs → World → Prop
  discharged : Key → Capture → Support → World → Prop
  allowed : Obs → Prop
  runDischarges : ∀ key capture support before log after,
    run key capture support before log after → discharged key capture support after
  runAllowed : ∀ key capture support before log after,
    run key capture support before log after → ∀ event ∈ log, allowed event

abbrev Product := GenericDemandControl.Machine

inductive Configuration (Cert Key Capture World Support Reply : Type) where
  | active (machine : Product Cert Key Capture World Support Reply)
  | finished (machine : Product Cert Key Capture World Support Reply)

/-- A demand/policy pair covers every syntactic demand and the selected mode. -/
def ReadyGuard (mode : Mode) (demand policy : Language) : Prop :=
  (∀ trace ∈ demand, trace ∈ policy) ∧ checkMode mode policy = true

/-- Only a ready slot at a replay expression needs this entry guard. -/
def ReplayGuard (subject : Subject Key Capture Cert)
    (machine : Product Cert Key Capture World Support Reply) : Prop :=
  ∀ support demand policy,
    machine.expression = .action .replay →
    machine.state.ledger subject.key = some (readyEntry subject support demand policy) →
    ReadyGuard subject.mode demand policy ∧ ∃ tail, .replay :: tail ∈ demand

def consumedEntry (subject : Subject Key Capture Cert) (support : Support)
    (demand policy : Language) : Entry GenericDemand.Expr Cert Key Capture Support Reply :=
  ⟨subject, support, .consumed demand policy, .consumed⟩

def closedEntry (subject : Subject Key Capture Cert) (support : Support)
    (demand policy : Language) : Entry GenericDemand.Expr Cert Key Capture Support Reply :=
  ⟨subject, support, .closed demand policy, .consumed⟩

def doneEntry (subject : Subject Key Capture Cert) (support : Support) :
    Entry GenericDemand.Expr Cert Key Capture Support Reply :=
  ⟨subject, support, .done, .consumed⟩

theorem ready_replay_guard (subject : Subject Key Capture Cert)
    (machine : Product Cert Key Capture World Support Reply) (support : Support)
    (demand policy : Language)
    (lookup : machine.state.ledger subject.key = some (readyEntry subject support demand policy))
    (guard : ReadyGuard subject.mode demand policy) (head : ∃ tail, Use.replay :: tail ∈ demand) :
    ReplayGuard subject machine := by
  intro support' demand' policy' _ selected
  have entries := Option.some.inj (lookup.symm.trans selected)
  have policies := congrArg (fun e : Entry GenericDemand.Expr Cert Key Capture Support Reply ↦ e.policy) entries
  change PolicyState.ready demand policy = PolicyState.ready demand' policy' at policies
  cases policies
  exact ⟨guard, head⟩

theorem nonreplay_guard (subject : Subject Key Capture Cert)
    (machine : Product Cert Key Capture World Support Reply)
    (notReplay : machine.expression ≠ .action .replay) : ReplayGuard subject machine := by
  intro _ _ _ expression _
  exact (notReplay expression).elim

theorem running_replay_guard (subject : Subject Key Capture Cert)
    (machine : Product Cert Key Capture World Support Reply) (pending : Support)
    (demand policy : Language) (reply : Reply) (branch : Branch GenericDemand.Expr)
    (stack outer : List GenericDemand.Expr)
    (lookup : machine.state.ledger subject.key =
      some (runningEntry subject pending demand policy reply branch stack outer)) :
    ReplayGuard subject machine := by
  intro support' demand' policy' _ selected
  exact (running_not_ready machine.state.ledger subject pending support' demand policy demand' policy'
    reply branch stack outer lookup selected).elim

/-- Cleanup events are distinct from the toy completed-use event trace. -/
inductive Step [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) :
    Configuration Cert Key Capture World Support Reply → List GenericDemand.Event → List Obs →
    Configuration Cert Key Capture World Support Reply → Prop where
  | prior {before after : Product Cert Key Capture World Support Reply} {events}
      (step : GenericDemandControl.Step contract subject branchRun outer before events after)
      (guard : ReplayGuard subject before) :
      Step contract close subject branchRun outer (.active before) events [] (.active after)
  | administrativeClosed (expression next : GenericDemand.Expr)
      (stack nextStack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (closedEntry subject support demand policy))
      (eval : GenericDemand.Step (fun _ ↦ True) expression stack none next nextStack) :
      Step contract close subject branchRun outer
        (.active ⟨expression, stack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩) [] []
        (.active ⟨next, nextStack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed nextStack outer⟩⟩)
  | closeCapture (stack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (before after : World)
      (support : Support) (demand policy : Language) (log : List Obs)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (guard : ReadyGuard subject.mode demand policy)
      (head : ∃ tail, .close :: tail ∈ demand)
      (run : close.run subject.key subject.capture support before log after) :
      Step contract close subject branchRun outer
        (.active ⟨.action .close, stack, ⟨ledger, before,
          GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩) [.close] log
        (.active ⟨.value, stack,
          ⟨put ledger subject.key (closedEntry subject support
              (derivative .close demand) (derivative .close policy)), after,
            GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩)
  | finishMoved (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (consumedEntry subject support demand policy))
      (covered : ∀ trace ∈ demand, trace ∈ policy)
      (head : [.finish] ∈ demand)
      (discharged : close.discharged subject.key subject.capture support world) :
      Step contract close subject branchRun outer
        (.active ⟨.value, [], ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed [] outer⟩⟩) [.finish] []
        (.finished ⟨.value, [], ⟨put ledger subject.key (doneEntry subject support), world,
          outer.map GenericControlOwnership.Item.frame⟩⟩)
  | finishClosed (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (closedEntry subject support demand policy))
      (covered : ∀ trace ∈ demand, trace ∈ policy)
      (head : [.finish] ∈ demand)
      (discharged : close.discharged subject.key subject.capture support world) :
      Step contract close subject branchRun outer
        (.active ⟨.value, [], ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed [] outer⟩⟩) [.finish] []
        (.finished ⟨.value, [], ⟨put ledger subject.key (doneEntry subject support), world,
          outer.map GenericControlOwnership.Item.frame⟩⟩)

theorem close_log_allowed (close : CloseContract Key Capture Support World Obs)
    {key capture support before log after}
    (run : close.run key capture support before log after) :
    ∀ event ∈ log, close.allowed event := close.runAllowed key capture support before log after run

theorem close_derivative_coverage (demand policy : Language)
    (covered : ∀ trace ∈ demand, trace ∈ policy) :
    ∀ trace ∈ derivative .close demand, trace ∈ derivative .close policy :=
  derivative_mono .close demand policy covered

theorem finish_policy_permitted (demand policy : Language)
    (covered : ∀ trace ∈ demand, trace ∈ policy) (head : [.finish] ∈ demand) :
    [.finish] ∈ policy := covered _ head

theorem step_cleanup_log_allowed [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs)
    (subject : Subject Key Capture Cert) (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) {before after} {events log}
    (step : Step contract close subject branchRun outer before events log after) :
    ∀ event ∈ log, close.allowed event := by
  cases step with
  | closeCapture stack ledger before after support demand policy log lookup guard head run =>
      exact close.runAllowed subject.key subject.capture support before log after run
  | prior => simp
  | administrativeClosed => simp
  | finishMoved => simp
  | finishClosed => simp

inductive Steps [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) :
    Configuration Cert Key Capture World Support Reply → List GenericDemand.Event → List Obs →
    Configuration Cert Key Capture World Support Reply → Prop where
  | refl (state) : Steps contract close subject branchRun outer state [] [] state
  | cons {first middle last} {head tail cleanup cleanupRest}
      (step : Step contract close subject branchRun outer first head cleanup middle)
      (rest : Steps contract close subject branchRun outer middle tail cleanupRest last) :
      Steps contract close subject branchRun outer first (head ++ tail) (cleanup ++ cleanupRest) last

theorem path_cleanup_log_allowed [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs)
    (subject : Subject Key Capture Cert) (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) {before after} {events log}
    (steps : Steps contract close subject branchRun outer before events log after) :
    ∀ event ∈ log, close.allowed event := by
  induction steps with
  | refl => simp
  | cons step rest ih =>
    intro event member
    rcases List.mem_append.mp member with first | later
    · exact step_cleanup_log_allowed contract close subject branchRun outer step event first
    · exact ih event later

/-- Finished configurations cannot transition in this local relation. -/
theorem finished_terminal [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (close : CloseContract Key Capture Support World Obs)
    (subject : Subject Key Capture Cert) (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) (machine : Product Cert Key Capture World Support Reply) :
    ¬ ∃ events log after, Step contract close subject branchRun outer (.finished machine) events log after := by
  intro ⟨_, _, _, impossible⟩
  cases impossible

def unitClose : CloseContract Unit Unit Unit Unit Nat where
  run := fun _ _ _ _ log _ ↦ log = [7]
  discharged := fun _ _ _ _ ↦ True
  allowed := fun event ↦ event = 7
  runDischarges := by intros; trivial
  runAllowed := by
    intro _ _ _ _ log _ run event member
    subst log
    simpa using member

def closeDemand : Language := [[.close, .finish]]
def unitCloseLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ ↦ none) () (readyEntry unitSubject () closeDemand closeDemand)
def afterCloseLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put unitCloseLedger () (closedEntry unitSubject () [[.finish]] [[.finish]])
def afterFinishLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put afterCloseLedger () (doneEntry unitSubject ())

/-- A nonempty cleanup log, a saved clause frame after close, and final boundary. -/
theorem unit_close_then_saved_work_then_finish :
    Steps unitKeyed unitClose unitSubject (fun _ _ _ ↦ True) []
      (.active ⟨.action .close, [.value], ⟨unitCloseLedger, (),
        GenericControlOwnership.clauseControl () .ready [.value] []⟩⟩)
      [.close, .finish] [7]
      (.finished ⟨.value, [], ⟨afterFinishLedger, (), []⟩⟩) := by
  have guard : ReadyGuard unitSubject.mode closeDemand closeDemand :=
    ⟨by intro trace member; exact member, by decide⟩
  have head : ∃ tail, Use.close :: tail ∈ closeDemand := ⟨[.finish], by decide⟩
  apply Steps.cons (Step.closeCapture [.value] unitCloseLedger () () () closeDemand closeDemand [7]
    (put_same _ _ _) guard head rfl)
  apply Steps.cons (Step.administrativeClosed .value .value [.value] [] afterCloseLedger () ()
    [[.finish]] [[.finish]] (put_same _ _ _) (.returnLet .value []))
  apply Steps.cons (Step.finishClosed afterCloseLedger () () [[.finish]] [[.finish]]
    (put_same _ _ _) (by intro trace member; exact member) (by decide) trivial)
  exact .refl _

/-- The two replays, cleanup and finish share one guarded product execution. -/
theorem unit_two_replays_close_finish :
    ∃ final, Steps unitKeyed unitClose unitSubject (fun _ _ _ ↦ True) []
      (.active unitTwoInitial) [.replay, .replay, .close, .finish] [7] (.finished final) ∧
      final.state.ledger () = some (doneEntry unitSubject ()) ∧ final.state.control = [] := by
  let demand₁ := derivative .replay unitTwoDemand
  let policy₁ := derivative .replay exactTwo
  let running₀ := put unitTwoLedger ()
    (runningEntry unitSubject () unitTwoDemand exactTwo () unitBranch
      [.action .replay, .action .close] [])
  let ready₁ := put running₀ () (returnedEntry unitSubject () unitTwoDemand exactTwo)
  let running₁ := put ready₁ ()
    (runningEntry unitSubject () demand₁ policy₁ () unitBranch [.action .close] [])
  let ready₂ := put running₁ () (returnedEntry unitSubject () demand₁ policy₁)
  let closed := put ready₂ () (closedEntry unitSubject () [[.finish]] [[.finish]])
  let final : Product Unit Unit Unit Unit Unit Unit :=
    ⟨.value, [], ⟨put closed () (doneEntry unitSubject ()), (), []⟩⟩
  have guard₀ : ReadyGuard unitSubject.mode unitTwoDemand exactTwo :=
    ⟨unit_two_full_guards.1, unit_two_full_guards.2.1⟩
  have guard₁ : ReadyGuard unitSubject.mode demand₁ policy₁ :=
    ⟨unit_two_full_guards.2.2.1, unit_two_full_guards.2.2.2⟩
  have head₀ : ∃ tail, Use.replay :: tail ∈ unitTwoDemand :=
    ⟨[.replay, .close, .finish], by decide⟩
  have head₁ : ∃ tail, Use.replay :: tail ∈ demand₁ := ⟨[.close, .finish], by decide⟩
  have lookup₀ : unitTwoLedger () = some (readyEntry unitSubject () unitTwoDemand exactTwo) :=
    put_same _ _ _
  have lookup₁ : ready₁ () = some (readyEntry unitSubject () demand₁ policy₁) := by
    dsimp [ready₁]
    rw [put_same]
    rfl
  have lookup₂ : ready₂ () = some (readyEntry unitSubject () closeDemand closeDemand) := by
    dsimp [ready₂, demand₁, policy₁, closeDemand]
    rw [put_same]
    rfl
  have closeGuard : ReadyGuard unitSubject.mode closeDemand closeDemand :=
    ⟨by intro trace member; exact member, by decide⟩
  have closeHead : ∃ tail, Use.close :: tail ∈ closeDemand := ⟨[.finish], by decide⟩
  refine ⟨final, ?_, ?_, rfl⟩
  · apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayEnter [.action .replay, .action .close] unitTwoLedger
        () () () () unitTwoDemand exactTwo () unitBranch lookup₀ rfl)
      (ready_replay_guard unitSubject _ () unitTwoDemand exactTwo lookup₀ guard₀ head₀))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.branchDone [.action .replay, .action .close] running₀ () () ()
        unitTwoDemand exactTwo () unitBranch (put_same _ _ _) trivial trivial)
      (running_replay_guard unitSubject _ () unitTwoDemand exactTwo () unitBranch
        [.action .replay, .action .close] [] (by dsimp [running₀]; exact put_same _ _ _)))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayReturn [.action .replay, .action .close] running₀
        () () () () unitTwoDemand exactTwo () () unitBranch (put_same _ _ _) trivial trivial)
      (running_replay_guard unitSubject _ () unitTwoDemand exactTwo () unitBranch
        [.action .replay, .action .close] [] (by dsimp [running₀]; exact put_same _ _ _)))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.administrative .value (.action .replay)
        [.action .replay, .action .close] [.action .close] ready₁ () () demand₁ policy₁
        lookup₁ (.returnLet _ _)) (nonreplay_guard unitSubject _ (by decide)))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayEnter [.action .close] ready₁ () () () () demand₁ policy₁ ()
        unitBranch lookup₁ rfl)
      (ready_replay_guard unitSubject _ () demand₁ policy₁ lookup₁ guard₁ head₁))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.branchDone [.action .close] running₁ () () () demand₁ policy₁ ()
        unitBranch (put_same _ _ _) trivial trivial)
      (running_replay_guard unitSubject _ () demand₁ policy₁ () unitBranch [.action .close] []
        (by dsimp [running₁]; exact put_same _ _ _)))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.replayReturn [.action .close] running₁ () () () () demand₁ policy₁
        () () unitBranch (put_same _ _ _) trivial trivial)
      (running_replay_guard unitSubject _ () demand₁ policy₁ () unitBranch [.action .close] []
        (by dsimp [running₁]; exact put_same _ _ _)))
    apply Steps.cons (Step.prior
      (GenericDemandControl.Step.administrative .value (.action .close) [.action .close] []
        ready₂ () () closeDemand closeDemand lookup₂ (.returnLet _ _))
      (nonreplay_guard unitSubject _ (by decide)))
    apply Steps.cons (Step.closeCapture [] ready₂ () () () closeDemand closeDemand [7]
      lookup₂ closeGuard closeHead rfl)
    apply Steps.cons (Step.finishClosed closed () () [[.finish]] [[.finish]] (put_same _ _ _)
      (by intro trace member; exact member) (by decide) trivial)
    exact .refl _
  · dsimp [final]
    exact put_same _ _ _

end GenericProductCompletion

import GenericProductCompletion

/-!
A stale stored demand passes the completion product's local replay guard.
This resource-free toy instance checks the guard, its mismatch with the saved
clause, and an actual path through move replay and saved-clause work. It does
not claim the stale state is reachable from the synchronized initial state of
GenericGuardedProduct, nor make a claim about current Ash.
-/
namespace GenericCompletionCounterexample

open GenericLink GenericControlIntegration GenericReplayBridge GenericReplayIdentity
open GenericDemandControl GenericProductCompletion

def staleDemand : Language := [[.replay, .finish]]
def ledger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ ↦ none) () (readyEntry unitMoveSubject () staleDemand staleDemand)
def initial : Product Unit Unit Unit Unit Unit Unit :=
  ⟨.action .replay, [.action .close], ⟨ledger, (),
    GenericControlOwnership.clauseControl () .ready [.action .close] []⟩⟩
def runningLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put ledger () (runningEntry unitMoveSubject () staleDemand staleDemand () unitBranch [.action .close] [])
def consumedLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put runningLedger () (returnedEntry unitMoveSubject () staleDemand staleDemand)
def stuck : Product Unit Unit Unit Unit Unit Unit :=
  ⟨.action .close, [], ⟨consumedLedger, (),
    GenericControlOwnership.clauseControl () .consumed [] []⟩⟩

theorem stale_local_guard : ReplayGuard unitMoveSubject initial := by
  apply ready_replay_guard unitMoveSubject initial () staleDemand staleDemand
    (by dsimp [initial, ledger]; exact put_same _ _ _)
  · exact ⟨by intro trace member; exact member, by decide⟩
  · exact ⟨[.finish], by decide⟩

theorem stale_does_not_cover_clause :
    [Use.replay, .close, .finish] ∈ translatedDemand initial.expression initial.stack ∧
    [Use.replay, .close, .finish] ∉ staleDemand := by
  constructor <;> decide

/-- The original completion constructors allow a replay and expose saved close. -/
theorem stale_guard_reaches_close :
    Steps unitKeyed unitClose unitMoveSubject (fun _ _ _ ↦ True) []
      (.active initial) [.replay] [] (.active stuck) := by
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.replayEnter [.action .close] ledger () () () () staleDemand staleDemand ()
      unitBranch (put_same _ _ _) rfl) stale_local_guard)
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.branchDone [.action .close] runningLedger () () () staleDemand staleDemand ()
      unitBranch (put_same _ _ _) trivial trivial)
    (running_replay_guard unitMoveSubject _ () staleDemand staleDemand () unitBranch [.action .close] []
      (by dsimp [runningLedger]; exact put_same _ _ _)))
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.replayReturn [.action .close] runningLedger () () () () staleDemand staleDemand
      () () unitBranch (put_same _ _ _) trivial trivial)
    (running_replay_guard unitMoveSubject _ () staleDemand staleDemand () unitBranch [.action .close] []
      (by dsimp [runningLedger]; exact put_same _ _ _)))
  apply Steps.cons (Step.prior
    (GenericDemandControl.Step.administrativeConsumed .value (.action .close) [.action .close] []
      consumedLedger () () [[.finish]] [[.finish]] (put_same _ _ _) (.returnLet _ _))
    (nonreplay_guard unitMoveSubject _ (by decide)))
  exact .refl _

theorem stale_reached_close_is_stuck :
    ¬ ∃ events log after,
      Step unitKeyed unitClose unitMoveSubject (fun _ _ _ ↦ True) []
        (.active stuck) events log after := by
  intro ⟨events, log, after, step⟩
  cases step with
  | prior old guard =>
    cases old with
    | administrativeConsumed expression next stack nextStack ledger world support demand policy lookup eval =>
      cases eval
  | administrativeClosed expression next stack nextStack ledger world support demand policy lookup eval =>
      cases eval

end GenericCompletionCounterexample

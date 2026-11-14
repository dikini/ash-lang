import GenericDemandControl
import GenericLedgerReachability

/-!
The product control model and the ledger reachability model share a ledger.
This connects their finite preservation results; it does not construct a
selection-time clause frame or prove authority, branch execution, policy
guards, close, finish, or Ash simulation.
-/

namespace GenericProductLedger

open GenericReplayIdentity GenericLedgerSelection GenericDemandControl

variable {Cert Key Capture World Support Reply Answer Owner : Type}

theorem product_step_preserves_live [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : GenericReplayBridge.Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr)
    {before after : Machine Cert Key Capture World Support Reply} {events : List GenericDemand.Event}
    (step : Step contract subject branchRun outer before events after)
    (valid : LiveWellFormed before.state.ledger) : LiveWellFormed after.state.ledger := by
  cases step with
  | administrative => exact valid
  | administrativeConsumed => exact valid
  | replayEnter stack ledger before after support pending demand policy reply branch lookup entered =>
    exact live_entry_preserves contract subject demand policy reply ledger _ before after
      (.start support pending branch stack outer lookup entered) valid
  | branchDone => exact valid
  | replayReturn stack ledger before after pending residual demand policy reply answer branch lookup finished settled =>
    exact live_return_preserves contract subject demand policy reply answer ledger _ before after
      (.settle pending residual branch stack outer lookup finished settled) valid

theorem product_path_preserves_live [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : GenericReplayBridge.Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr)
    {before after : Machine Cert Key Capture World Support Reply} {events : List GenericDemand.Event}
    (steps : Steps contract subject branchRun outer before events after) :
    LiveWellFormed before.state.ledger → LiveWellFormed after.state.ledger := by
  induction steps with
  | refl => intro valid; exact valid
  | cons step rest ih =>
    intro valid
    exact ih (product_step_preserves_live contract subject branchRun outer step valid)

/-- The same ledger and world can be followed from guarded ledger selection
    into a product-control path, provided that product start is supplied. -/
theorem ledger_reachable_then_product [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (selectTransfer : World → Subject Key Capture Cert → World → Prop)
    (subject : Subject Key Capture Cert)
    (branchRun : GenericReplayBridge.Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) (initialWorld : World)
    {before after : Machine Cert Key Capture World Support Reply} {events : List GenericDemand.Event}
    (reachable : GenericLedgerReachability.Reachable contract selectTransfer
      (GenericLedgerReachability.emptyState initialWorld) (before.state.ledger, before.state.world))
    (steps : Steps contract subject branchRun outer before events after) :
    LiveWellFormed after.state.ledger := by
  have initial := GenericLedgerReachability.reachable_wellFormed contract selectTransfer initialWorld
    (before.state.ledger, before.state.world) reachable
  exact product_path_preserves_live contract subject branchRun outer steps initial

end GenericProductLedger

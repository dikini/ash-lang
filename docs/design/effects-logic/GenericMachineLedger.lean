import GenericControlOwnership
import GenericLedgerSelection

/-!
Links the local clause-control transitions to the ledger invariants. It does
not prove selection, branch evaluation, demand soundness or Ash simulation.
-/

namespace GenericMachineLedger

open GenericControlOwnership GenericReplayIdentity GenericLedgerInvariant
open GenericLedgerSelection

variable {Frame Cert Key Capture World Support Reply Answer Owner : Type}

/-- Both candidate ledger invariants survive the same modeled control step. -/
theorem control_step_preserves_ledgers [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    {before after : State Frame Cert Key Capture World Support Reply}
    (step : Step contract subject before after)
    (allEntries : WellFormed before.ledger)
    (liveEntries : LiveWellFormed before.ledger) :
    WellFormed after.ledger ∧ LiveWellFormed after.ledger := by
  cases step with
  | enter ledger before after support pending demand policy reply branch clausePrefix outer lookup entered =>
    exact ⟨replacement_preserves ledger subject.key _ _ lookup rfl allEntries,
      live_replacement_preserves ledger subject.key _ _ lookup rfl (by intro _; trivial) liveEntries⟩
  | resumeReturn ledger before after pending residual demand policy reply answer branch clausePrefix outer lookup finished settled =>
    exact ⟨replacement_preserves ledger subject.key _ _ lookup rfl allEntries,
      live_replacement_preserves ledger subject.key _ _ lookup rfl (by intro _; trivial) liveEntries⟩

end GenericMachineLedger

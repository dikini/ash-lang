import GenericReplayIdentity

/-!
Global ledger invariants for the abstract replay identity model. The model
assumes that Capture equality identifies an owned capture authority. No claim
is made that actual Ash extraction, fresh-key allocation, external references,
or a real runtime implement this identity model.
-/

namespace GenericLedgerInvariant

open GenericReplayIdentity

variable {Frame Cert Key Capture World Support Reply Answer Owner : Type}

def WellKeyed (ledger : Ledger Frame Cert Key Capture Support Reply) : Prop :=
  ∀ key entry, ledger key = some entry → entry.subject.key = key

def UniqueCapture (ledger : Ledger Frame Cert Key Capture Support Reply) : Prop :=
  ∀ first second left right, ledger first = some left → ledger second = some right →
    left.subject.capture = right.subject.capture → first = second

def WellFormed (ledger : Ledger Frame Cert Key Capture Support Reply) : Prop :=
  WellKeyed ledger ∧ UniqueCapture ledger

/-- Replacing an entry with the same subject preserves both global properties. -/
theorem replacement_preserves [DecidableEq Key]
    (ledger : Ledger Frame Cert Key Capture Support Reply) (key : Key)
    (old new : Entry Frame Cert Key Capture Support Reply)
    (oldLookup : ledger key = some old) (sameSubject : old.subject = new.subject)
    (valid : WellFormed ledger) : WellFormed (put ledger key new) := by
  have corresponds : ∀ position item, put ledger key new position = some item →
      ∃ previous, ledger position = some previous ∧ previous.subject = item.subject := by
    intro position item present
    by_cases same : position = key
    · subst position
      rw [put_same] at present
      have eq : new = item := Option.some.inj present
      subst item
      exact ⟨old, oldLookup, sameSubject⟩
    · have prior : ledger position = some item := by
        rw [put_other ledger key position new same] at present
        exact present
      exact ⟨item, prior, rfl⟩
  constructor
  · intro position item present
    obtain ⟨previous, prior, subject⟩ := corresponds position item present
    rw [← subject]
    exact valid.1 position previous prior
  · intro first second left right leftLookup rightLookup capture
    obtain ⟨oldLeft, oldLeftLookup, leftSubject⟩ := corresponds first left leftLookup
    obtain ⟨oldRight, oldRightLookup, rightSubject⟩ := corresponds second right rightLookup
    apply valid.2 first second oldLeft oldRight oldLeftLookup oldRightLookup
    calc
      oldLeft.subject.capture = left.subject.capture := congrArg Subject.capture leftSubject
      _ = right.subject.capture := capture
      _ = oldRight.subject.capture := (congrArg Subject.capture rightSubject).symm

/-- Raw entry preserves an already valid ledger; this does not make it certified. -/
theorem entry_preserves [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : GenericLink.Language) (reply : Reply)
    (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (step : EntryStep contract subject demand policy reply ledger before after next)
    (valid : WellFormed ledger) : WellFormed next := by
  cases step with
  | start support pending branch clausePrefix outer lookup _ =>
    exact replacement_preserves ledger subject.key _ _ lookup rfl valid

/-- Raw settlement has the same ledger framing property. -/
theorem return_preserves [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : GenericLink.Language) (reply : Reply)
    (answer : Answer) (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (step : ReturnStep contract subject demand policy reply answer ledger before after next)
    (valid : WellFormed ledger) : WellFormed next := by
  cases step with
  | settle pending residual branch clausePrefix outer lookup _ _ =>
    exact replacement_preserves ledger subject.key _ _ lookup rfl valid

end GenericLedgerInvariant

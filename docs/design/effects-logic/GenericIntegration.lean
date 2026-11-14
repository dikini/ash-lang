import GenericTransfer
import GenericTransport

/-!
A checked adapter between the actual ownership reassignment of GenericTransfer
and the certificate model of GenericTransport. Access predicates are supplied
separately: this adapter neither constructs a permission policy nor proves
lifetime, frame completeness, cleanup or component operational laws.

From docs/design/retained-control, compile dependencies and check this file:

  mkdir -p /tmp/ash-generic-integration
  lean -R ../effects-logic -o /tmp/ash-generic-integration/GenericTransfer.olean ../effects-logic/GenericTransfer.lean
  lean -R ../effects-logic -o /tmp/ash-generic-integration/GenericTransport.olean ../effects-logic/GenericTransport.lean
  LEAN_PATH=/tmp/ash-generic-integration lean -R ../effects-logic -DwarningAsError=true ../effects-logic/GenericIntegration.lean
-/

namespace GenericIntegration

open GenericTransfer GenericTransport

def encodeHolder {Frame Cap : Type} : GenericTransfer.Holder Frame Cap → GenericTransport.Holder Frame Cap
  | .frame f => .frame f
  | .capture k => .capture k
  | .outside => .outside

/-- The holder translation preserves identity rather than merging source loci. -/
theorem encodeHolder_injective {Frame Cap : Type} :
    Function.Injective (encodeHolder : GenericTransfer.Holder Frame Cap → GenericTransport.Holder Frame Cap) := by
  intro a b same
  cases a <;> cases b <;> simp_all [encodeHolder]

/-- The two independently stated transfers agree on every possible slot. -/
theorem moved_agrees {Frame Cap : Type} (selected : Frame → Bool) (k : Cap)
    (slot : Option (GenericTransfer.Holder Frame Cap)) :
    (GenericTransfer.moved selected k slot).map encodeHolder =
      (slot.map encodeHolder).map (GenericTransport.rebase selected k) := by
  cases slot with
  | none => rfl
  | some holder =>
    cases holder with
    | frame f => cases h : selected f <;> simp [GenericTransfer.moved, GenericTransport.rebase, encodeHolder, h]
    | capture id => rfl
    | outside => rfl

def adapt {Owner Frame Cap Ref Evidence State Ledger Principal : Type}
    (w : GenericTransfer.World Owner Frame Cap Ref Evidence State Ledger)
    (access : Principal → Owner → Prop) : GenericTransport.World Owner Frame Cap State Principal where
  holder := fun o ↦ (w.holder o).map encodeHolder
  state := w.state
  access := access

/-- Adapting the real transfer and then adding post-access gives exactly the
certificate-world capture of the adapted source. -/
theorem adapt_transfer {Owner Frame Cap Ref Evidence State Ledger Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : GenericTransfer.World Owner Frame Cap Ref Evidence State Ledger)
    (preAccess postAccess : Principal → Owner → Prop) :
    adapt (GenericTransfer.transfer selected k w) postAccess =
      GenericTransport.capture selected k postAccess (adapt w preAccess) := by
  change GenericTransport.World.mk
      (fun o ↦ (GenericTransfer.moved selected k (w.holder o)).map encodeHolder) w.state postAccess =
    GenericTransport.World.mk
      (fun o ↦ ((w.holder o).map encodeHolder).map (GenericTransport.rebase selected k)) w.state postAccess
  congr 1
  funext o
  exact moved_agrees selected k (w.holder o)

/-- A finite pre-certificate and scoped permission-transport contract establish
its rebased validity for the actual GenericTransfer post-world. -/
theorem transfer_certificate {Owner Frame Cap Ref Evidence State Ledger Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : GenericTransfer.World Owner Frame Cap Ref Evidence State Ledger)
    (preAccess postAccess : Principal → Owner → Prop) (principalMap : Principal → Principal)
    (claims : List (GenericTransport.Claim Owner Frame Cap State Principal))
    (valid : GenericTransport.Certificate (adapt w preAccess) claims)
    (rights : GenericTransport.AccessTransport (adapt w preAccess)
      (adapt (GenericTransfer.transfer selected k w) postAccess) principalMap claims) :
    GenericTransport.Certificate (adapt (GenericTransfer.transfer selected k w) postAccess)
      (claims.map (GenericTransport.Claim.rebase selected k principalMap)) := by
  rw [adapt_transfer] at rights ⊢
  exact GenericTransport.certificate_transport selected k postAccess principalMap
    (adapt w preAccess) claims valid rights

/-- Transfer satisfies a relational component invariant only when supplied its
separate rebase-stability law; it cannot be inferred from ownership alone. -/
theorem transfer_stable_component {Owner Frame Cap Ref Evidence State Ledger Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : GenericTransfer.World Owner Frame Cap Ref Evidence State Ledger)
    (preAccess postAccess : Principal → Owner → Prop)
    (spec : (Owner → Option State) → (Owner → Option (GenericTransport.Holder Frame Cap)) → Prop)
    (law : GenericTransport.RebaseStable selected k spec)
    (valid : spec (adapt w preAccess).state (adapt w preAccess).holder) :
    spec (adapt (GenericTransfer.transfer selected k w) postAccess).state
      (adapt (GenericTransfer.transfer selected k w) postAccess).holder := by
  rw [adapt_transfer]
  exact GenericTransport.stable_invariant_transport selected k postAccess (adapt w preAccess) spec law valid

/-- A fresh capture's adapted authority identifies exactly owners transferred
from selected source frames. This reuses GenericTransfer.capture_origin. -/
theorem adapted_capture_origin {Owner Frame Cap Ref Evidence State Ledger Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : GenericTransfer.World Owner Frame Cap Ref Evidence State Ledger)
    (postAccess : Principal → Owner → Prop) (fresh : GenericTransfer.Fresh k w) (o : Owner) :
    (adapt (GenericTransfer.transfer selected k w) postAccess).holder o = some (.capture k) ↔
      ∃ f, w.holder o = some (.frame f) ∧ selected f = true := by
  rw [← GenericTransfer.capture_origin selected k w fresh o]
  change ((GenericTransfer.transfer selected k w).holder o).map encodeHolder = some (.capture k) ↔
    (GenericTransfer.transfer selected k w).holder o = some (.capture k)
  cases h : (GenericTransfer.transfer selected k w).holder o with
  | none => simp
  | some holder => cases holder <;> simp [encodeHolder]

/-- Thus an authenticated certificate claim at a fresh capture cannot name an
owner that did not originate in a selected frame. -/
theorem certified_capture_origin {Owner Frame Cap Ref Evidence State Ledger Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : GenericTransfer.World Owner Frame Cap Ref Evidence State Ledger)
    (postAccess : Principal → Owner → Prop) (fresh : GenericTransfer.Fresh k w)
    (claims : List (GenericTransport.Claim Owner Frame Cap State Principal))
    (valid : GenericTransport.Certificate (adapt (GenericTransfer.transfer selected k w) postAccess) claims)
    (c : GenericTransport.Claim Owner Frame Cap State Principal)
    (member : c ∈ claims) (atCapture : c.authority = .capture k) :
    ∃ f, w.holder c.subject = some (.frame f) ∧ selected f = true := by
  apply (adapted_capture_origin selected k w postAccess fresh c.subject).mp
  simpa [GenericTransport.Claim.valid, atCapture] using (valid c member).1

end GenericIntegration

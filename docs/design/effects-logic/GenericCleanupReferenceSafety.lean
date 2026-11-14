import GenericOwnedCleanup

/-!
Reference obligations for the one-owner holder-map close experiment. A map
entry is treated as a live reference, and validity here means only that its
target has some holder. This is not an access, alias, escape or lifetime
model for Ash. The invalidation operation is a candidate world update, not an
implementation or a proof that discarding a reference is semantically allowed.
-/

namespace GenericCleanupReferenceSafety

open GenericTransfer GenericAuthorityBridge GenericOwnedCleanup
open GenericCleanupMicrosteps GenericProductCompletion

variable {Owner Frame Capture Ref Evidence State Key Support Request Effect : Type}

def NoReferencesTo (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner : Owner) : Prop :=
  ∀ ref, w.ref ref ≠ some owner

/-- If all existing references target live owners, removing just a holder
    preserves that property exactly when no reference points at that owner. -/
theorem remove_preserves_references_iff [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner : Owner) (valid : ReferencesLive w) :
    ReferencesLive (removeOwner w owner) ↔ NoReferencesTo w owner := by
  constructor
  · intro after ref points
    have live := after ref owner points
    obtain ⟨holder, held⟩ := live
    simp [removeOwner] at held
  · intro absent ref target points
    have other : target ≠ owner := by
      intro same
      subst target
      exact absent ref points
    obtain ⟨holder, held⟩ := valid ref target points
    exact ⟨holder, by simpa [removeOwner, other] using held⟩

/-- The existing owned close inherits the same exact reference condition. -/
theorem close_references_iff [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (key : Key) (capture : Capture) (support : Support)
    (before after : GenericOwnedCleanup.World Owner Frame Capture Ref Evidence State Key Support Request)
    (trace : List (Observation Request Effect))
    (valid : ReferencesLive before.authority)
    (run : (GenericOwnedCleanup.closeContract ownerOf allowed).run key capture support before trace after) :
    ReferencesLive after.authority ↔ NoReferencesTo before.authority (ownerOf support) := by
  rw [run.2.2.2]
  exact remove_preserves_references_iff before.authority (ownerOf support) valid

/-- A candidate cleanup explicitly invalidates all references to the retired
    owner. Whether callers can observe or use those references is not modeled. -/
def retireAndInvalidate [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner : Owner) : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State :=
  { removeOwner w owner with
    ref := fun ref ↦ if w.ref ref = some owner then none else w.ref ref }

theorem retire_invalidates_target [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner : Owner) (ref : Ref) (points : w.ref ref = some owner) :
    (retireAndInvalidate w owner).ref ref = none := by
  simp [retireAndInvalidate, points]

theorem retire_preserves_other_references [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner other : Owner) (ref : Ref) (different : other ≠ owner)
    (points : w.ref ref = some other) :
    (retireAndInvalidate w owner).ref ref = some other := by
  simp [retireAndInvalidate, points, different]

theorem retire_preserves_live_references [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner : Owner) (valid : ReferencesLive w) :
    ReferencesLive (retireAndInvalidate w owner) := by
  intro ref target points
  by_cases removed : w.ref ref = some owner
  · simp [retireAndInvalidate, removed] at points
  · have original : w.ref ref = some target := by
      simpa [retireAndInvalidate, removed] using points
    have different : target ≠ owner := by
      intro same
      subst target
      exact removed original
    obtain ⟨holder, held⟩ := valid ref target original
    exact ⟨holder, by simpa [retireAndInvalidate, removeOwner, different] using held⟩

end GenericCleanupReferenceSafety

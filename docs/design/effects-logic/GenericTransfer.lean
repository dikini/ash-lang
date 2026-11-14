import Lean

/-!
An ownership-map model for the candidate capture-transfer contract.
Authority is a partial function: each owner has at most one authoritative
holder. Transfer reassigns owners held by selected frames, preserving owner
identities, opaque state, references and the ledger. This assumes the selected
frames and authority map faithfully describe all live ownership. It does not
establish semantic access rights, lifetimes, cleanup, component framing,
source-level support extraction or Ash semantics.
-/

namespace GenericTransfer

inductive Holder (Frame Cap : Type) where
  | frame (id : Frame)
  | capture (id : Cap)
  | outside
  deriving DecidableEq, Repr

structure World (Owner Frame Cap Ref Evidence State Ledger : Type) where
  holder : Owner → Option (Holder Frame Cap)
  state : Owner → Option State
  ref : Ref → Option Owner
  evidence : Evidence → Option Cap
  ledger : Cap → Option Ledger

def moved {Frame Cap : Type} (inside : Frame → Bool) (k : Cap) :
    Option (Holder Frame Cap) → Option (Holder Frame Cap)
  | some (.frame frame) => if inside frame then some (.capture k) else some (.frame frame)
  | other => other

def transfer {Owner Frame Cap Ref Evidence State Ledger : Type} (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) :
    World Owner Frame Cap Ref Evidence State Ledger :=
  { w with holder := fun owner ↦ moved inside k (w.holder owner) }

def Fresh {Owner Frame Cap Ref Evidence State Ledger : Type} (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) : Prop :=
  w.ledger k = none ∧ (∀ owner, w.holder owner ≠ some (.capture k)) ∧
    (∀ evidence, w.evidence evidence ≠ some k)

def Live {Owner Frame Cap Ref Evidence State Ledger : Type}
    (w : World Owner Frame Cap Ref Evidence State Ledger) (owner : Owner) : Prop :=
  ∃ holder, w.holder owner = some holder

def ReferencesLive {Owner Frame Cap Ref Evidence State Ledger : Type}
    (w : World Owner Frame Cap Ref Evidence State Ledger) : Prop :=
  ∀ ref owner, w.ref ref = some owner → Live w owner

theorem moved_live_iff {Frame Cap : Type} (inside : Frame → Bool) (k : Cap)
    (slot : Option (Holder Frame Cap)) :
    (∃ holder, moved inside k slot = some holder) ↔ ∃ holder, slot = some holder := by
  cases slot with
  | none => simp [moved]
  | some holder =>
    cases holder with
    | frame frame => cases h : inside frame <;> simp [moved, h]
    | capture id => simp [moved]
    | outside => simp [moved]

theorem transfer_preserves_live {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) (owner : Owner) :
    Live (transfer inside k w) owner ↔ Live w owner := by
  exact moved_live_iff inside k (w.holder owner)

theorem transfer_preserves_references {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) (valid : ReferencesLive w) :
    ReferencesLive (transfer inside k w) := by
  intro ref owner points
  apply (transfer_preserves_live inside k w owner).mpr
  exact valid ref owner points

theorem transfer_unchanged_fields {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) :
    (transfer inside k w).state = w.state ∧ (transfer inside k w).ref = w.ref ∧
      (transfer inside k w).evidence = w.evidence ∧ (transfer inside k w).ledger = w.ledger := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem captured_frame_moves {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) {owner : Owner} {frame : Frame}
    (held : w.holder owner = some (.frame frame)) (selected : inside frame = true) :
    (transfer inside k w).holder owner = some (.capture k) := by
  simp [transfer, moved, held, selected]

theorem unselected_frame_unchanged {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) {owner : Owner} {frame : Frame}
    (held : w.holder owner = some (.frame frame)) (outside : inside frame = false) :
    (transfer inside k w).holder owner = w.holder owner := by
  simp [transfer, moved, held, outside]

theorem outside_holder_unchanged {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) {owner : Owner}
    (held : w.holder owner = some .outside) :
    (transfer inside k w).holder owner = w.holder owner := by
  simp [transfer, moved, held]

theorem capture_origin {Owner Frame Cap Ref Evidence State Ledger : Type}
    (inside : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap Ref Evidence State Ledger) (fresh : Fresh k w) (owner : Owner) :
    (transfer inside k w).holder owner = some (.capture k) ↔
      ∃ frame, w.holder owner = some (.frame frame) ∧ inside frame = true := by
  cases h : w.holder owner with
  | none => simp [transfer, moved, h]
  | some holder =>
    cases holder with
    | frame frame => cases selected : inside frame <;> simp [transfer, moved, h, selected]
    | capture id =>
      have noOld : (some (.capture id) : Option (Holder Frame Cap)) ≠ some (.capture k) := by
        simpa [h] using fresh.2.1 owner
      simp [transfer, moved, h, noOld]
    | outside => simp [transfer, moved, h]

def install {Owner Frame Cap Ref Evidence State Ledger : Type} [DecidableEq Cap]
    (k : Cap) (entry : Ledger) (w : World Owner Frame Cap Ref Evidence State Ledger) :
    World Owner Frame Cap Ref Evidence State Ledger :=
  { w with ledger := fun key ↦ if key = k then some entry else w.ledger key }

theorem install_fresh_and_frame {Owner Frame Cap Ref Evidence State Ledger : Type}
    [DecidableEq Cap] (k : Cap) (entry : Ledger)
    (w : World Owner Frame Cap Ref Evidence State Ledger) (fresh : Fresh k w) :
    w.ledger k = none ∧ (install k entry w).ledger k = some entry ∧
      ∀ other, other ≠ k → (install k entry w).ledger other = w.ledger other := by
  refine ⟨fresh.1, ?_, ?_⟩
  · simp [install]
  · intro other different
    simp [install, different]

/- An absent ledger alone does not imply a fresh capability identity. -/
def staleWorld : World Nat Nat Nat Nat Nat Unit Unit where
  holder := fun owner ↦ if owner = 0 then some (.capture 7) else none
  state := fun _ ↦ none
  ref := fun _ ↦ none
  evidence := fun _ ↦ none
  ledger := fun _ ↦ none

theorem absent_ledger_does_not_exclude_prior_authority :
    staleWorld.ledger 7 = none ∧ staleWorld.holder 0 = some (.capture 7) := by decide

theorem absent_ledger_is_not_fresh : ¬ Fresh 7 staleWorld := by
  intro fresh
  exact fresh.2.1 0 (by decide)

/- A stale evidence alias matters even when no owner is held by the old identity. -/
def staleEvidenceWorld : World Nat Nat Nat Nat Nat Unit Unit where
  holder := fun _ ↦ none
  state := fun _ ↦ none
  ref := fun _ ↦ none
  evidence := fun evidence ↦ if evidence = 0 then some 7 else none
  ledger := fun _ ↦ none

theorem no_ledger_or_authority_still_allows_stale_evidence :
    staleEvidenceWorld.ledger 7 = none ∧
    (∀ owner, staleEvidenceWorld.holder owner ≠ some (.capture 7)) ∧
    staleEvidenceWorld.evidence 0 = some 7 := by
  simp [staleEvidenceWorld]

theorem stale_evidence_is_not_fresh : ¬ Fresh 7 staleEvidenceWorld := by
  intro fresh
  exact fresh.2.2 0 (by decide)

theorem stale_evidence_observes_new_ledger :
    (install 7 () (transfer (fun _ ↦ false) 7 staleEvidenceWorld)).evidence 0 = some 7 ∧
    (install 7 () (transfer (fun _ ↦ false) 7 staleEvidenceWorld)).ledger 7 = some () := by
  decide

/- A live identity is weaker than an access or lifetime guarantee. -/
def accessWorld : World Nat Nat Nat Nat Nat Unit Unit where
  holder := fun owner ↦ if owner = 0 then some (.frame 1) else none
  state := fun _ ↦ none
  ref := fun ref ↦ if ref = 0 then some 0 else none
  evidence := fun _ ↦ none
  ledger := fun _ ↦ none

theorem transfer_preserves_identity_but_not_old_frame_authority :
    accessWorld.ref 0 = (transfer (fun f ↦ f = 1) 7 accessWorld).ref 0 ∧
    accessWorld.holder 0 = some (.frame 1) ∧
    (transfer (fun f ↦ f = 1) 7 accessWorld).holder 0 ≠ some (.frame 1) := by decide

end GenericTransfer

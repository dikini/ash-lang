import Lean

/-!
A small transfer instance for the exploratory replay lifecycle. Owner identity
is exclusive and references contain only an owner identity. The example does
not model access rights, lifetimes, owner duplication, sharing, branch effects,
or an Ash machine. It shows only that a retained capture need not keep its
owner while a branch runs, and that both a retained return and a moved return
can preserve identity liveness and frame unrelated holders.
-/

namespace GenericReplayLifecycle

inductive Holder (Cap Branch : Type) where
  | capture (id : Cap)
  | branch (id : Branch)
  | outside
  deriving DecidableEq, Repr

structure World (Owner Ref Cap Branch : Type) where
  holder : Owner → Option (Holder Cap Branch)
  ref : Ref → Option Owner

def Live {Owner Ref Cap Branch : Type} (w : World Owner Ref Cap Branch)
    (owner : Owner) : Prop := ∃ h, w.holder owner = some h

def ReferencesLive {Owner Ref Cap Branch : Type} (w : World Owner Ref Cap Branch) : Prop :=
  ∀ r o, w.ref r = some o → Live w o

def relocate {Owner Ref Cap Branch : Type} [DecidableEq Cap] [DecidableEq Branch]
    (source target : Holder Cap Branch) (w : World Owner Ref Cap Branch) :
    World Owner Ref Cap Branch :=
  { w with holder := fun o => if w.holder o = some source then some target else w.holder o }

theorem relocate_live_iff {Owner Ref Cap Branch : Type} [DecidableEq Cap] [DecidableEq Branch]
    (source target : Holder Cap Branch) (w : World Owner Ref Cap Branch) (o : Owner) :
    Live (relocate source target w) o ↔ Live w o := by
  unfold Live relocate
  simp only
  by_cases h : w.holder o = some source <;> simp [h]

theorem relocate_refs_live {Owner Ref Cap Branch : Type} [DecidableEq Cap] [DecidableEq Branch]
    (source target : Holder Cap Branch) (w : World Owner Ref Cap Branch)
    (valid : ReferencesLive w) : ReferencesLive (relocate source target w) := by
  intro r o h
  apply (relocate_live_iff source target w o).mpr
  exact valid r o h

theorem relocate_frame {Owner Ref Cap Branch : Type} [DecidableEq Cap] [DecidableEq Branch]
    (source target : Holder Cap Branch) (w : World Owner Ref Cap Branch) (o : Owner)
    (different : w.holder o ≠ some source) :
    (relocate source target w).holder o = w.holder o := by
  simp [relocate, different]

def initial : World Nat Nat Nat Nat where
  holder := fun o => if o = 1 ∨ o = 2 then some (.capture 5)
    else if o = 9 then some .outside else none
  ref := fun r => if r = 0 then some 1 else if r = 1 then some 1
    else if r = 2 then some 2 else none

def entered := relocate (.capture 5) (.branch 7) initial

def retainedReturn := relocate (.branch 7) (.capture 5) entered

def movedReturn := relocate (.branch 7) .outside entered

def templateRefUsable (w : World Nat Nat Nat Nat) : Prop :=
  ∃ o, w.ref 0 = some o ∧ w.holder o = some (.capture 5)

theorem initial_refs_live : ReferencesLive initial := by
  intro r o h
  unfold initial at h
  simp only at h
  split at h
  · simp_all [Live, initial]
  · split at h
    · simp_all [Live, initial]
    · split at h
      · simp_all [Live, initial]
      · simp at h

theorem temporary_transfer_and_aliases :
    entered.holder 1 = some (.branch 7) ∧ entered.holder 2 = some (.branch 7) ∧
    entered.holder 9 = initial.holder 9 ∧ entered.ref 0 = some 1 ∧
    entered.ref 1 = some 1 ∧ ReferencesLive entered := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact relocate_refs_live _ _ _ initial_refs_live

/- This toy access predicate requires the original template holder. The same
   live reference can lose that access while its owner is lent to a branch. -/
theorem liveness_does_not_preserve_template_access :
    templateRefUsable initial ∧ ReferencesLive entered ∧ ¬ templateRefUsable entered := by
  refine ⟨⟨1, by decide, by decide⟩, temporary_transfer_and_aliases.2.2.2.2.2, ?_⟩
  intro h
  obtain ⟨o, ref, held⟩ := h
  have same : o = 1 := by simpa [entered, relocate, initial] using ref.symm
  subst o
  contradiction

theorem retained_return_restores_owners :
    retainedReturn.holder 1 = some (.capture 5) ∧
    retainedReturn.holder 2 = some (.capture 5) ∧
    retainedReturn.holder 9 = initial.holder 9 ∧ ReferencesLive retainedReturn := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact relocate_refs_live _ _ _ temporary_transfer_and_aliases.2.2.2.2.2

theorem moved_return_does_not_restore_template :
    movedReturn.holder 1 = some .outside ∧ movedReturn.holder 2 = some .outside ∧
    movedReturn.holder 9 = initial.holder 9 ∧ ReferencesLive movedReturn := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact relocate_refs_live _ _ _ temporary_transfer_and_aliases.2.2.2.2.2

end GenericReplayLifecycle

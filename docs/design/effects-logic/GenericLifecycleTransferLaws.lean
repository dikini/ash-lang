import GenericReplayLifecycle

/-!
Parametric laws for an exclusive-holder lending instance. The branch may change
the world, subject to explicitly supplied liveness, reference, and outside
frame guarantees. These laws do not establish that an actual branch satisfies
those premises or that references have access permission or valid lifetimes.
-/
namespace GenericLifecycleTransferLaws

open GenericReplayLifecycle

variable {Owner Ref Cap Branch : Type} [DecidableEq Cap] [DecidableEq Branch]

omit [DecidableEq Cap] [DecidableEq Branch] in
theorem owner_has_at_most_one_holder (w : World Owner Ref Cap Branch)
    (owner : Owner) (h1 h2 : Holder Cap Branch)
    (first : w.holder owner = some h1) (second : w.holder owner = some h2) : h1 = h2 := by
  exact Option.some.inj (first.symm.trans second)

theorem outside_is_framed (source target : Holder Cap Branch)
    (different : source ≠ .outside) (w : World Owner Ref Cap Branch) (owner : Owner)
    (held : w.holder owner = some .outside) :
    (relocate source target w).holder owner = some .outside := by
  have notSource : w.holder owner ≠ some source := by
    rw [held]
    intro equality
    have holders : Holder.outside = source := Option.some.inj equality
    exact different holders.symm
  rw [relocate_frame source target w owner notSource, held]

/-- A tracked owner reaches the outside recipient if the completed branch
    actually still holds it. Other owners require their own accounting. -/
theorem branch_owner_transferred_after_return_close
    (capture : Cap) (branch : Branch) (afterBranch : World Owner Ref Cap Branch)
    (owner : Owner) (held : afterBranch.holder owner = some (.branch branch)) :
    (relocate (.capture capture) .outside
      (relocate (.branch branch) (.capture capture) afterBranch)).holder owner = some .outside := by
  simp [relocate, held]

theorem captured_owners_transferred_after_return_close
    (capture : Cap) (branch : Branch) (initial afterBranch : World Owner Ref Cap Branch)
    (tracked : ∀ owner, initial.holder owner = some (.capture capture) →
      afterBranch.holder owner = some (.branch branch)) :
    ∀ owner, initial.holder owner = some (.capture capture) →
      (relocate (.capture capture) .outside
        (relocate (.branch branch) (.capture capture) afterBranch)).holder owner = some .outside := by
  intro owner captured
  exact branch_owner_transferred_after_return_close capture branch afterBranch owner (tracked owner captured)

/-- Frame and weak reference liveness through an arbitrary safe branch. -/
theorem lending_return_close
    (capture : Cap) (branch : Branch) (initial afterBranch : World Owner Ref Cap Branch)
    (initialLive : ReferencesLive initial)
    (branchLive : ReferencesLive (relocate (.capture capture) (.branch branch) initial) →
      ReferencesLive afterBranch)
    (branchRefs : afterBranch.ref = initial.ref)
    (branchFrame : ∀ owner, initial.holder owner = some .outside →
      afterBranch.holder owner = initial.holder owner) :
    let returned := relocate (.branch branch) (.capture capture) afterBranch
    let closed := relocate (.capture capture) .outside returned
    ReferencesLive closed ∧ closed.ref = initial.ref ∧
      (∀ owner, initial.holder owner = some .outside → closed.holder owner = some .outside) ∧
      (∀ owner h1 h2, closed.holder owner = some h1 → closed.holder owner = some h2 → h1 = h2) := by
  dsimp
  refine ⟨relocate_refs_live _ _ _ (relocate_refs_live _ _ _
    (branchLive (relocate_refs_live _ _ _ initialLive))), ?_, ?_, ?_⟩
  · exact branchRefs
  · intro owner held
    have afterHeld : afterBranch.holder owner = some .outside := by rw [branchFrame owner held, held]
    have returnedHeld := outside_is_framed (.branch branch) (.capture capture) (by intro h; cases h) afterBranch owner afterHeld
    exact outside_is_framed (.capture capture) .outside (by intro h; cases h)
      (relocate (.branch branch) (.capture capture) afterBranch) owner returnedHeld
  · intro owner h1 h2 first second
    exact owner_has_at_most_one_holder _ owner h1 h2 first second

end GenericLifecycleTransferLaws

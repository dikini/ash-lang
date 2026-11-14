/-
Finite nearest-selection model for DN-0064.

This is experimental evidence for correspondence.md, not Ash product semantics
or a proof about the compiler's implementation of handler selection.
-/

import Lean

namespace AshSelection

inductive Selection {α : Type} (accept : α → Bool) : List α → List α → α → List α → Prop where
  | here (frame : α) (tail : List α) (hit : accept frame = true) :
      Selection accept (frame :: tail) [] frame tail
  | pass (frame : α) (stack before : List α) (picked : α) (after : List α)
      (miss : accept frame = false) (rest : Selection accept stack before picked after) :
      Selection accept (frame :: stack) (frame :: before) picked after

def Spec {α : Type} (accept : α → Bool) (stack before : List α) (picked : α)
    (after : List α) : Prop :=
  stack = before ++ picked :: after ∧ accept picked = true ∧
    ∀ frame ∈ before, accept frame = false

theorem sound {α : Type} {accept : α → Bool} {stack before : List α} {picked : α}
    {after : List α} (selection : Selection accept stack before picked after) :
    Spec accept stack before picked after := by
  induction selection with
  | here frame tail hit => simp [Spec, hit]
  | pass frame stack before picked after miss rest ih =>
      simp only [Spec] at ih ⊢
      rcases ih with ⟨shape, found, skipped⟩
      subst stack
      constructor
      · rfl
      constructor
      · exact found
      intro item member
      simp only [List.mem_cons] at member
      rcases member with same | later
      · subst item
        exact miss
      · exact skipped item later

theorem complete {α : Type} {accept : α → Bool} {stack before : List α} {picked : α}
    {after : List α} (specification : Spec accept stack before picked after) :
    Selection accept stack before picked after := by
  rcases specification with ⟨shape, found, skipped⟩
  subst stack
  induction before with
  | nil => exact Selection.here picked after found
  | cons frame rest ih =>
      apply Selection.pass
      · exact skipped frame (by simp)
      · apply ih
        intro item member
        exact skipped item (by simp [member])

theorem exists_of_member {α : Type} {accept : α → Bool} {stack : List α}
    (witness : ∃ frame ∈ stack, accept frame = true) :
    ∃ before picked after, Selection accept stack before picked after := by
  induction stack with
  | nil => simp at witness
  | cons frame tail ih =>
      cases hit : accept frame with
      | true => exact ⟨[], frame, tail, Selection.here frame tail hit⟩
      | false =>
          have in_tail : ∃ item ∈ tail, accept item = true := by
            rcases witness with ⟨item, member, found⟩
            simp only [List.mem_cons] at member
            rcases member with same | later
            · subst item
              simp_all
            · exact ⟨item, later, found⟩
          obtain ⟨before, picked, after, selected⟩ := ih in_tail
          exact ⟨frame :: before, picked, after,
            Selection.pass frame tail before picked after hit selected⟩

theorem none_when_no_match {α : Type} {accept : α → Bool} {stack : List α}
    (none : ∀ frame ∈ stack, accept frame = false) :
    ¬ ∃ before picked after, Selection accept stack before picked after := by
  intro ⟨before, picked, after, selected⟩
  have ⟨shape, found, skipped⟩ := sound selected
  have member : picked ∈ stack := by
    rw [shape]
    simp
  have missed := none picked member
  simp_all

theorem unique {α : Type} {accept : α → Bool} {stack before before' : List α}
    {picked picked' : α} {after after' : List α}
    (left : Selection accept stack before picked after)
    (right : Selection accept stack before' picked' after') :
    before = before' ∧ picked = picked' ∧ after = after' := by
  induction left generalizing before' picked' after' with
  | here frame tail hit =>
      cases right with
      | here => simp
      | pass frame' stack before picked after miss rest => simp_all
  | pass frame stack before picked after miss rest ih =>
      cases right with
      | here frame' tail hit => simp_all
      | pass frame' stack' before' picked' after' miss' rest' =>
          rcases ih rest' with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩

#print axioms sound
#print axioms complete
#print axioms exists_of_member
#print axioms none_when_no_match
#print axioms unique
end AshSelection

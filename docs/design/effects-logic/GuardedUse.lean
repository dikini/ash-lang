/-
Abstract guarded-use experiment for DN-0064.

The safety predicate and clause-trace approximation are parameters. This does
not establish that any Ash witness is valid or that any Ash analysis produces
those predicates.
-/
import Lean

namespace AshGuardedUse

inductive Event where
  | resume
  | discard
  | finish
  deriving DecidableEq, Repr

abbrev Trace := List Event
abbrev Policy := Trace → Prop

def Includes (smaller larger : Policy) : Prop := ∀ trace, smaller trace → larger trace

def Supports (safe : Trace → Prop) (policy : Policy) : Prop :=
  ∀ trace, policy trace → safe trace

theorem guarded_use {actual demand policy safe : Policy}
    (covers : Includes actual demand) (allowed : Includes demand policy)
    (evidence : Supports safe policy) : Includes actual safe := by
  intro trace occurs
  exact evidence trace (allowed trace (covers trace occurs))

theorem demand_weaken {demand small large : Policy}
    (fits : Includes demand small) (weaken : Includes small large) : Includes demand large := by
  intro trace occurs
  exact weaken trace (fits trace occurs)

theorem support_restrict {safe small large : Policy}
    (evidence : Supports safe large) (weaken : Includes small large) : Supports safe small := by
  intro trace admitted
  exact evidence trace (weaken trace admitted)

def once : Policy := fun trace ↦
  trace = [.resume, .finish] ∨ trace = [.discard, .finish]

def twice : Policy := fun trace ↦ trace = [.resume, .resume, .finish]

def finiteMany : Policy := fun trace ↦ once trace ∨ twice trace

def singleUseSafe : Policy := fun trace ↦ trace ≠ [.resume, .resume, .finish]

theorem once_within_many : Includes once finiteMany := by
  intro trace allowed
  exact Or.inl allowed

theorem twice_within_many : Includes twice finiteMany := by
  intro trace allowed
  exact Or.inr allowed

theorem twice_not_within_once : ¬ Includes twice once := by
  intro included
  have impossible := included [.resume, .resume, .finish] rfl
  simp [once] at impossible

theorem single_use_supported : Supports singleUseSafe once := by
  intro trace admitted
  rcases admitted with same | same
  · subst trace
    simp [singleUseSafe]
  · subst trace
    simp [singleUseSafe]

theorem cannot_upgrade_support : ¬ Supports singleUseSafe finiteMany := by
  intro evidence
  have impossible := evidence [.resume, .resume, .finish] (Or.inr rfl)
  simp [singleUseSafe] at impossible

#print axioms guarded_use
#print axioms demand_weaken
#print axioms support_restrict
#print axioms twice_not_within_once
#print axioms single_use_supported
#print axioms cannot_upgrade_support
end AshGuardedUse

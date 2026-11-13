import Lean

/-!
Finite cleanup interpreter-candidate experiment for DN-0064.

The candidate list is already constructed in lookup order and effect instances
are represented by exact natural-number keys. A removed source/hook candidate
blocks fallback only if it is the nearest matching candidate. This model does
not establish how Ash constructs the candidate list, action-local control,
generic instantiation, callbacks, row inference or cleanup execution.
-/

namespace GenericCleanupContext

inductive Status where
  | usable
  | removed
  deriving DecidableEq, Repr

structure Candidate where
  identity : Nat
  effect : Nat
  status : Status
  deriving DecidableEq, Repr

inductive Resolution where
  | usable (identity : Nat)
  | blocked (identity : Nat)
  | unresolved
  deriving DecidableEq, Repr

def resolve (effect : Nat) : List Candidate → Resolution
  | [] => .unresolved
  | candidate :: rest =>
    if candidate.effect = effect then
      match candidate.status with
      | .usable => .usable candidate.identity
      | .removed => .blocked candidate.identity
    else resolve effect rest

/-- Nonmatching nearer candidates have no effect on the eventual result. -/
theorem skip_nonmatching (effect : Nat) (prior rest : List Candidate)
    (misses : ∀ c ∈ prior, c.effect ≠ effect) :
    resolve effect (prior ++ rest) = resolve effect rest := by
  induction prior with
  | nil => rfl
  | cons head tail ih =>
    have headMiss : head.effect ≠ effect := misses head (by simp)
    have tailMiss : ∀ c ∈ tail, c.effect ≠ effect := by
      intro c member
      exact misses c (by simp [member])
    simp [resolve, headMiss, ih tailMiss]

/-- A removed nearest match blocks every outside candidate, even a matching one. -/
theorem nearest_removed_blocks (effect : Nat) (prior outer : List Candidate)
    (removed : Candidate) (misses : ∀ c ∈ prior, c.effect ≠ effect)
    (same : removed.effect = effect) (absent : removed.status = .removed) :
    resolve effect (prior ++ removed :: outer) = .blocked removed.identity := by
  rw [skip_nonmatching effect prior (removed :: outer) misses]
  simp [resolve, same, absent]

/-- A nearer usable match wins over a removed outer match. -/
theorem nearer_usable_wins (effect : Nat) (prior rest : List Candidate)
    (candidate : Candidate) (misses : ∀ c ∈ prior, c.effect ≠ effect)
    (same : candidate.effect = effect) (usable : candidate.status = .usable) :
    resolve effect (prior ++ candidate :: rest) = .usable candidate.identity := by
  rw [skip_nonmatching effect prior (candidate :: rest) misses]
  simp [resolve, same, usable]

def removedSource : Candidate := ⟨10, 7, .removed⟩
def outsideSame : Candidate := ⟨20, 7, .usable⟩
def unrelated : Candidate := ⟨30, 8, .usable⟩
def localSame : Candidate := ⟨40, 7, .usable⟩

example : resolve 7 [unrelated, removedSource, outsideSame] = .blocked 10 := by decide
example : resolve 7 [localSame, removedSource, outsideSame] = .usable 40 := by decide
example : resolve 8 [removedSource, unrelated] = .usable 30 := by decide

end GenericCleanupContext

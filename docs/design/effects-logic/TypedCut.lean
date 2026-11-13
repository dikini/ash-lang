/-
Typed continuation-path experiment for DN-0064.

This is an abstract model. Certificate validity, row weakening and ordinary
frame typing are parameters; no result here proves those assumptions for Ash.
-/

import Lean

namespace AshLogicCut

universe u v

inductive Path {α : Type u} {β : Type v} (edge : β → α → α → Prop) :
    List β → α → α → Prop where
  | nil (p : α) : Path edge [] p p
  | cons {frame : β} {frames : List β} {p q r : α} :
      edge frame p q → Path edge frames q r → Path edge (frame :: frames) p r

theorem split {α : Type u} {β : Type v} {edge : β → α → α → Prop}
    {first second : List β} {p r : α} (path : Path edge (first ++ second) p r) :
    ∃ q, Path edge first p q ∧ Path edge second q r := by
  induction first generalizing p with
  | nil => exact ⟨p, .nil p, path⟩
  | cons frame rest ih =>
      cases path with
      | cons e tail =>
          obtain ⟨q, left, right⟩ := ih tail
          exact ⟨q, .cons e left, right⟩

theorem combine {α : Type u} {β : Type v} {edge : β → α → α → Prop}
    {first second : List β} {p q r : α}
    (left : Path edge first p q) (right : Path edge second q r) :
    Path edge (first ++ second) p r := by
  induction left with
  | nil => exact right
  | cons e tail ih => exact .cons e (ih right)

structure Port where
  ty : Nat
  row : List Nat
  owner : Nat
  deriving DecidableEq

structure Certificate where
  effectId : Nat
  answer : Nat
  bodyBound : List Nat
  output : List Nat
  deriving DecidableEq

inductive Frame where
  | ordinary (id : Nat)
  | handler (certificate : Certificate)
  deriving DecidableEq

inductive Edge (valid : Certificate → Prop) (weaken : List Nat → List Nat → Prop)
    (ordinary : Nat → Port → Port → Prop) : Frame → Port → Port → Prop where
  | ordinary {id : Nat} {p q : Port} :
      ordinary id p q → Edge valid weaken ordinary (.ordinary id) p q
  | handler (c : Certificate) (r : List Nat) (o : Nat) : valid c → weaken r c.bodyBound →
      Edge valid weaken ordinary (.handler c) ⟨c.answer, r, o⟩ ⟨c.answer, c.output, o⟩

theorem typed_handler_cut {valid : Certificate → Prop}
    {weaken : List Nat → List Nat → Prop} {ordinary : Nat → Port → Port → Prop}
    {first second : List Frame} {p q : Port} {c : Certificate}
    (path : Path (Edge valid weaken ordinary) (first ++ .handler c :: second) p q) :
    ∃ r o, Path (Edge valid weaken ordinary) first p ⟨c.answer, r, o⟩ ∧
      valid c ∧ weaken r c.bodyBound ∧
      Path (Edge valid weaken ordinary) second ⟨c.answer, c.output, o⟩ q := by
  obtain ⟨mid, left, right⟩ := split path
  cases right with
  | cons e tail =>
      cases e with
      | handler _ r o checked bound => exact ⟨r, o, left, checked, bound, tail⟩

theorem typed_restore {valid : Certificate → Prop}
    {weaken : List Nat → List Nat → Prop} {ordinary : Nat → Port → Port → Prop}
    {first waiting : List Frame} {p q : Port} {c : Certificate} {r : List Nat} {o : Nat}
    (inside : Path (Edge valid weaken ordinary) first p ⟨c.answer, r, o⟩)
    (certificate : valid c) (bound : weaken r c.bodyBound)
    (outside : Path (Edge valid weaken ordinary) waiting ⟨c.answer, c.output, o⟩ q) :
    Path (Edge valid weaken ordinary) (first ++ .handler c :: waiting) p q := by
  exact combine inside (.cons (.handler c r o certificate bound) outside)

/-- Context typing with an explicit input-weakening rule. -/
inductive WeakPath {α : Type u} {β : Type v} (edge : β → α → α → Prop)
    (le : α → α → Prop) : List β → α → α → Prop where
  | nil (p : α) : WeakPath edge le [] p p
  | cons {f : β} {fs : List β} {p q r : α} :
      edge f p q → WeakPath edge le fs q r → WeakPath edge le (f :: fs) p r
  | weaken {fs : List β} {p q r : α} :
      le p q → WeakPath edge le fs q r → WeakPath edge le fs p r

/-- Normal form puts weakening immediately before frames or the empty path. -/
inductive NormalPath {α : Type u} {β : Type v} (edge : β → α → α → Prop)
    (le : α → α → Prop) : List β → α → α → Prop where
  | nil {p q : α} : le p q → NormalPath edge le [] p q
  | cons {f : β} {fs : List β} {p q r s : α} :
      le p q → edge f q r → NormalPath edge le fs r s → NormalPath edge le (f :: fs) p s

theorem NormalPath.preweaken {α : Type u} {β : Type v} {edge : β → α → α → Prop}
    {le : α → α → Prop} (trans : ∀ a b c, le a b → le b c → le a c)
    {fs : List β} {p q r : α} (h : le p q) (path : NormalPath edge le fs q r) :
    NormalPath edge le fs p r := by
  cases path with
  | nil h' => exact .nil (trans _ _ _ h h')
  | cons h' e tail => exact .cons (trans _ _ _ h h') e tail

theorem normalize {α : Type u} {β : Type v} {edge : β → α → α → Prop}
    {le : α → α → Prop} (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    {fs : List β} {p q : α} (path : WeakPath edge le fs p q) :
    NormalPath edge le fs p q := by
  induction path with
  | nil p => exact .nil (refl p)
  | cons e tail ih => exact .cons (refl _) e ih
  | weaken h tail ih => exact ih.preweaken trans h

theorem denormalize {α : Type u} {β : Type v} {edge : β → α → α → Prop}
    {le : α → α → Prop} {fs : List β} {p q : α}
    (path : NormalPath edge le fs p q) : WeakPath edge le fs p q := by
  induction path with
  | nil h => exact .weaken h (.nil _)
  | cons h e tail ih => exact .weaken h (.cons e ih)

theorem NormalPath.split {α : Type u} {β : Type v} {edge : β → α → α → Prop}
    {le : α → α → Prop} (refl : ∀ a, le a a) {first second : List β}
    {p r : α} (path : NormalPath edge le (first ++ second) p r) :
    ∃ q, NormalPath edge le first p q ∧ NormalPath edge le second q r := by
  induction first generalizing p with
  | nil => exact ⟨p, .nil (refl p), path⟩
  | cons f fs ih =>
      cases path with
      | cons h e tail =>
          obtain ⟨q, left, right⟩ := ih tail
          exact ⟨q, .cons h e left, right⟩

/-- Weakening changes only the row at a context port. -/
def PortLe (weaken : List Nat → List Nat → Prop) (p q : Port) : Prop :=
  p.ty = q.ty ∧ p.owner = q.owner ∧ weaken p.row q.row

theorem PortLe.refl {weaken : List Nat → List Nat → Prop}
    (rowRefl : ∀ r, weaken r r) (p : Port) : PortLe weaken p p :=
  ⟨rfl, rfl, rowRefl p.row⟩

theorem PortLe.trans {weaken : List Nat → List Nat → Prop}
    (rowTrans : ∀ a b c, weaken a b → weaken b c → weaken a c)
    (p q r : Port) (pq : PortLe weaken p q) (qr : PortLe weaken q r) :
    PortLe weaken p r := by
  exact ⟨pq.1.trans qr.1, pq.2.1.trans qr.2.1,
    rowTrans _ _ _ pq.2.2 qr.2.2⟩

theorem typed_weak_handler_cut {valid : Certificate → Prop}
    {weaken : List Nat → List Nat → Prop} {ordinary : Nat → Port → Port → Prop}
    (rowRefl : ∀ r, weaken r r)
    (rowTrans : ∀ a b c, weaken a b → weaken b c → weaken a c)
    {first second : List Frame} {p q : Port} {c : Certificate}
    (path : WeakPath (Edge valid weaken ordinary) (PortLe weaken)
      (first ++ .handler c :: second) p q) :
    ∃ r o, WeakPath (Edge valid weaken ordinary) (PortLe weaken) first
        p ⟨c.answer, r, o⟩ ∧
      valid c ∧ weaken r c.bodyBound ∧
      WeakPath (Edge valid weaken ordinary) (PortLe weaken) second
        ⟨c.answer, c.output, o⟩ q := by
  have normalized := normalize (PortLe.refl rowRefl) (PortLe.trans rowTrans) path
  obtain ⟨mid, left, right⟩ := NormalPath.split (PortLe.refl rowRefl) normalized
  cases right with
  | cons before handler tail =>
      cases handler with
      | handler _ row owner checked bound =>
          cases mid with
          | mk ty priorRow priorOwner =>
              rcases before with ⟨sameTy, sameOwner, rowBound⟩
              cases sameTy
              cases sameOwner
              exact ⟨priorRow, owner, denormalize left, checked,
                rowTrans _ _ _ rowBound bound, denormalize tail⟩

/-- Inclusion for finite, closed, already instantiated effect-instance sets. -/
def ClosedWeaken (r s : List Nat) : Prop := ∀ effect, effect ∈ r → effect ∈ s

theorem ClosedWeaken.refl (r : List Nat) : ClosedWeaken r r := by
  intro effect member
  exact member

theorem ClosedWeaken.trans (r s t : List Nat) (rs : ClosedWeaken r s)
    (st : ClosedWeaken s t) : ClosedWeaken r t := by
  intro effect member
  exact st effect (rs effect member)

theorem typed_closed_handler_cut {valid : Certificate → Prop}
    {ordinary : Nat → Port → Port → Prop}
    {first second : List Frame} {p q : Port} {c : Certificate}
    (path : WeakPath (Edge valid ClosedWeaken ordinary) (PortLe ClosedWeaken)
      (first ++ .handler c :: second) p q) :
    ∃ r o, WeakPath (Edge valid ClosedWeaken ordinary) (PortLe ClosedWeaken) first
        p ⟨c.answer, r, o⟩ ∧
      valid c ∧ ClosedWeaken r c.bodyBound ∧
      WeakPath (Edge valid ClosedWeaken ordinary) (PortLe ClosedWeaken) second
        ⟨c.answer, c.output, o⟩ q :=
  typed_weak_handler_cut ClosedWeaken.refl ClosedWeaken.trans path

#print axioms typed_closed_handler_cut
#print axioms typed_weak_handler_cut
#print axioms normalize
#print axioms denormalize
#print axioms NormalPath.split
#print axioms typed_restore
#print axioms split
#print axioms combine
#print axioms typed_handler_cut
end AshLogicCut

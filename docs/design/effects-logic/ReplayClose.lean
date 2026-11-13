/-!
A bounded ledger for the clone-owned candidate in context-support-and-close.md.
A successful branch step abstracts preparation, execution and branch close.
It assumes those operations are correct; it does not model Ash owner identities,
handlers, cleanup actions, aliasing or failure during an individual branch.
-/

namespace ReplayClose

structure Ledger where
  templateOpen : Bool
  branchCloses : Nat
  templateCloses : Nat
  deriving DecidableEq, Repr

def branch (s : Ledger) : Option Ledger :=
  if s.templateOpen then
    some { s with branchCloses := s.branchCloses + 1 }
  else none

def branches : Nat → Ledger → Option Ledger
  | 0, s => some s
  | n + 1, s => (branch s).bind (branches n)

def close (s : Ledger) : Option Ledger :=
  if s.templateOpen then
    some { s with templateOpen := false, templateCloses := s.templateCloses + 1 }
  else none

theorem sequential_branches (n b c : Nat) :
    branches n ⟨true, b, c⟩ = some ⟨true, b + n, c⟩ := by
  induction n generalizing b with
  | zero => simp [branches]
  | succ n ih => simp [branches, branch, ih, Nat.add_comm, Nat.add_left_comm]

theorem branches_then_close (n b c : Nat) :
    (branches n ⟨true, b, c⟩).bind close = some ⟨false, b + n, c + 1⟩ := by
  simp [sequential_branches, close]

theorem close_twice (b c : Nat) :
    (close ⟨true, b, c⟩).bind close = none := by
  simp [close]

theorem no_branch_after_close (b c : Nat) :
    (close ⟨true, b, c⟩).bind branch = none := by
  simp [close, branch]

#print axioms sequential_branches
#print axioms branches_then_close
#print axioms close_twice
#print axioms no_branch_after_close

end ReplayClose

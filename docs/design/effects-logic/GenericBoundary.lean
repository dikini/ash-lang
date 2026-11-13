/-
Abstract selection and clause-boundary composition for DN-0064.

This is a relational experiment, not an operational semantics of Ash. Subject
abstracts the capture, handler, payload and environment. Its completeness,
strong freshness, transfer, expression, prefix, and exit contracts are
assumptions. The outside relation can close over the original world, and may
allow a shared store to change. This file proves only contract composition;
it does not prove constructibility, progress, interpreter availability, the
meaning of a ledger's policy or demand, or the typed-frame cut.
-/

import Lean

namespace AshGenericBoundary

universe u v s

inductive Phase where
  | ready | busy | consumed | closed | finished
  deriving DecidableEq

structure Ledger where
  phase : Phase
  policyFinish : Prop
  demandFinish : Prop
  debtsClear : Prop
  support : Nat

structure World (Store : Type u) where
  store : Store
  ledger : Nat → Option Ledger

def putLedger {Store : Type u} (w : World Store) (k : Nat) (entry : Ledger) : World Store :=
  { w with ledger := fun j ↦ if j = k then some entry else w.ledger j }

theorem put_same {Store : Type u} (w : World Store) (k : Nat) (entry : Ledger) :
    (putLedger w k entry).ledger k = some entry := by
  simp [putLedger]

theorem put_other {Store : Type u} (w : World Store) (k j : Nat) (entry : Ledger)
    (different : j ≠ k) : (putLedger w k entry).ledger j = w.ledger j := by
  simp [putLedger, different]

/-- Only the three required exit facts are modeled; their truth is not inferred from a phase. -/
def Terminal (l : Ledger) : Prop :=
  (l.phase = .consumed ∨ l.phase = .closed) ∧ l.policyFinish ∧ l.demandFinish ∧ l.debtsClear

def finish {Store : Type u} (w : World Store) (k : Nat) (l : Ledger) : World Store :=
  putLedger w k { l with phase := .finished }

/-- A transfer changes the store and preserves the pre-existing ledger map. -/
def afterTransfer {Store : Type u} (w : World Store) (store : Store) : World Store :=
  { store := store, ledger := w.ledger }

def selectWorld {Store : Type u} (w : World Store) (store : Store) (k : Nat)
    (entry : Ledger) : World Store :=
  putLedger (afterTransfer w store) k entry

structure ClauseFrame where
  key : Nat
  phase : Phase

/-- The clause frame and ledger are synchronized on the same capability identity. -/
def Agrees {Store : Type u} (frame : ClauseFrame) (w : World Store) : Prop :=
  ∃ entry, w.ledger frame.key = some entry ∧ entry.phase = frame.phase

section Composition

variable {Store : Type u} {Value : Type v} {Subject : Type s}

variable (sourceOK : Subject → Store → Prop)
variable (transfer : Subject → Store → Store → Prop)
variable (transported : Subject → Store → Prop)
variable (envSafe : Subject → Store → Prop)
variable (freshIdentity : Nat → Subject → Store → Prop)

/-- The transfer law does not assert that a clause has already run or completed. -/
def TransferLaw : Prop :=
  ∀ subject before after, sourceOK subject before → transfer subject before after →
    transported subject after

/-- The active clause's precondition includes transported support and environment safety. -/
def Ready (subject : Subject) (k : Nat) (support : Nat) (w : World Store) : Prop :=
  ∃ entry, w.ledger k = some entry ∧ entry.phase = .ready ∧ entry.support = support ∧
    transported subject w.store ∧ envSafe subject w.store

theorem selection_constructs_ready
    (law : TransferLaw sourceOK transfer transported) (subject : Subject)
    (before : World Store) (after : Store) (k support : Nat) (entry : Ledger)
    (source : sourceOK subject before.store) (moved : transfer subject before.store after)
    (safe : envSafe subject after) (newPhase : entry.phase = .ready)
    (newSupport : entry.support = support) (freshLedger : before.ledger k = none)
    (freshSubject : freshIdentity k subject before.store) :
    Ready transported envSafe subject k support (selectWorld before after k entry) ∧
      Agrees ⟨k, .ready⟩ (selectWorld before after k entry) ∧
      before.ledger k = none ∧ freshIdentity k subject before.store := by
  refine ⟨?_, ?_, freshLedger, freshSubject⟩
  · exact ⟨entry, put_same _ _ _, newPhase, newSupport, law subject _ _ source moved, safe⟩
  · exact ⟨entry, put_same _ _ _, newPhase⟩

theorem selection_preserves_other_ledgers (before : World Store) (after : Store)
    (k j : Nat) (entry : Ledger) (different : j ≠ k) :
    (selectWorld before after k entry).ledger j = before.ledger j := by
  exact put_other _ _ _ _ different

/-- Semantic validity for an expression; the intermediate value may differ from the clause answer. -/
def ExpressionSound (pre : World Store → Prop) (intermediate : Value → World Store → Prop)
    (evalExpr : World Store → Value → World Store → Prop) : Prop :=
  ∀ w x w', pre w → evalExpr w x w' → intermediate x w'

/-- A saved prefix continues from the intermediate value to the clause's actual answer. -/
def PrefixSound (intermediate post : Value → World Store → Prop)
    (evalPrefix : Value → World Store → Value → World Store → Prop) : Prop :=
  ∀ x w v w', intermediate x w → evalPrefix x w v w' → post v w'

/-- The postcondition concerns actual return values and worlds, not all type inhabitants. -/
def ExitLaw (k : Nat) (post : Value → World Store → Prop)
    (answerType : Value → Prop) (frameAtExit : World Store → ClauseFrame → Prop)
    (outside : Value → World Store → World Store → Prop) : Prop :=
  ∀ v w, post v w → answerType v ∧ ∃ l, w.ledger k = some l ∧ Terminal l ∧
    (∃ frame, frameAtExit w frame ∧ frame.key = k ∧ frame.phase = l.phase) ∧
    outside v w (finish w k l)

/-- Compose separate expression, prefix, and boundary contracts for an actual execution. -/
theorem clause_boundary
    (k : Nat) (pre : World Store → Prop) (intermediate post : Value → World Store → Prop)
    (answerType : Value → Prop) (frameAtExit : World Store → ClauseFrame → Prop)
    (outside : Value → World Store → World Store → Prop)
    (evalExpr : World Store → Value → World Store → Prop)
    (evalPrefix : Value → World Store → Value → World Store → Prop)
    (expressionSound : ExpressionSound pre intermediate evalExpr)
    (prefixSound : PrefixSound intermediate post evalPrefix)
    (exitSound : ExitLaw k post answerType frameAtExit outside)
    (start mid ending : World Store) (x answer : Value)
    (initial : pre start) (expressionRun : evalExpr start x mid)
    (prefixRun : evalPrefix x mid answer ending) :
    answerType answer ∧ ∃ l, ending.ledger k = some l ∧ Terminal l ∧
      (∃ frame, frameAtExit ending frame ∧ frame.key = k ∧ frame.phase = l.phase) ∧
      (finish ending k l).ledger k = some { l with phase := .finished } ∧
      outside answer ending (finish ending k l) := by
  have middle := expressionSound start x mid initial expressionRun
  have result := prefixSound x mid answer ending middle prefixRun
  obtain ⟨typed, l, ledgerAtExit, terminal, actualFrame, outsideAtExit⟩ :=
    exitSound answer ending result
  exact ⟨typed, l, ledgerAtExit, terminal, actualFrame, put_same _ _ _, outsideAtExit⟩

/-- The same contracts compose from a concrete selection to its eventual clause return. -/
theorem selected_clause_boundary
    (law : TransferLaw sourceOK transfer transported) (subject : Subject)
    (before : World Store) (after : Store) (k support : Nat) (entry : Ledger)
    (source : sourceOK subject before.store) (moved : transfer subject before.store after)
    (safe : envSafe subject after) (newPhase : entry.phase = .ready)
    (newSupport : entry.support = support) (freshLedger : before.ledger k = none)
    (freshSubject : freshIdentity k subject before.store)
    (intermediate post : Value → World Store → Prop)
    (answerType : Value → Prop) (frameAtExit : World Store → ClauseFrame → Prop)
    (outside : Value → World Store → World Store → Prop)
    (evalExpr : World Store → Value → World Store → Prop)
    (evalPrefix : Value → World Store → Value → World Store → Prop)
    (expressionSound : ExpressionSound (Ready transported envSafe subject k support)
      intermediate evalExpr)
    (prefixSound : PrefixSound intermediate post evalPrefix)
    (exitSound : ExitLaw k post answerType frameAtExit outside)
    (mid ending : World Store) (x answer : Value)
    (expressionRun : evalExpr (selectWorld before after k entry) x mid)
    (prefixRun : evalPrefix x mid answer ending) :
    Agrees ⟨k, .ready⟩ (selectWorld before after k entry) ∧
      answerType answer ∧ ∃ l, ending.ledger k = some l ∧ Terminal l ∧
        (∃ frame, frameAtExit ending frame ∧ frame.key = k ∧ frame.phase = l.phase) ∧
        (finish ending k l).ledger k = some { l with phase := .finished } ∧
        outside answer ending (finish ending k l) := by
  obtain ⟨ready, agree, _, _⟩ := selection_constructs_ready sourceOK transfer transported envSafe
    freshIdentity law subject before after k support entry source moved safe newPhase newSupport
    freshLedger freshSubject
  exact ⟨agree, clause_boundary k _ _ _ _ _ _ _ _ expressionSound prefixSound exitSound
    _ _ _ _ _ ready expressionRun prefixRun⟩

end Composition

/-- A terminal ledger does not imply an unrelated predicate on the answer. -/
example : ∃ (l : Ledger) (v : Nat), Terminal l ∧ (v : Nat) = 1 ∧ ¬ (v = 0) := by
  exact ⟨⟨.closed, True, True, True, 0⟩, 1, ⟨Or.inr rfl, trivial, trivial, trivial⟩, rfl, by decide⟩

section Example

def demoSource (_ : Unit) (_ : Nat) : Prop := True
def demoTransfer (_ : Unit) (before after : Nat) : Prop := after = before
def demoTransported (_ : Unit) (_ : Nat) : Prop := True
def demoEnvSafe (_ : Unit) (_ : Nat) : Prop := True
def demoFresh (_ : Nat) (_ : Unit) (_ : Nat) : Prop := True

def demoReady : Ledger := ⟨.ready, True, True, False, 2⟩
def demoClosed : Ledger := ⟨.closed, True, True, True, 2⟩
def demoInitial : World Nat := ⟨10, fun _ ↦ none⟩
def demoStart : World Nat := selectWorld demoInitial 10 7 demoReady
def demoEnd : World Nat := putLedger { demoStart with store := 11 } 7 demoClosed

def demoExpr (before : World Nat) (x : Nat) (after : World Nat) : Prop :=
  x = before.store + 1 ∧ after = putLedger { before with store := x } 7 demoClosed

def demoPrefix (x : Nat) (before : World Nat) (v : Nat) (after : World Nat) : Prop :=
  v = x ∧ after = before

def demoPost (v : Nat) (w : World Nat) : Prop :=
  w.store = v ∧ w.ledger 7 = some demoClosed

theorem demo_transfer_law : TransferLaw demoSource demoTransfer demoTransported := by
  intro _ _ _ _ _
  trivial

theorem demo_expression_sound :
    ExpressionSound (Ready demoTransported demoEnvSafe () 7 2) demoPost demoExpr := by
  intro before x after _ run
  obtain ⟨_, rfl⟩ := run
  exact ⟨rfl, put_same _ _ _⟩

theorem demo_prefix_sound : PrefixSound demoPost demoPost demoPrefix := by
  intro x before v after post run
  obtain ⟨rfl, rfl⟩ := run
  exact post

theorem demo_exit : ExitLaw 7 demoPost (fun _ ↦ True) (fun _ frame ↦ frame = ⟨7, .closed⟩)
    (fun v before after ↦ after.store = v ∧ after.store = before.store) := by
  intro v w post
  refine ⟨trivial, demoClosed, post.2, ?_, ?_, ?_⟩
  · exact ⟨Or.inr rfl, trivial, trivial, trivial⟩
  · exact ⟨⟨7, .closed⟩, rfl, rfl, rfl⟩
  · exact ⟨post.1, rfl⟩

/-- A complete instance witnesses composition and a changed shared store. -/
theorem demo_selected_boundary :
    Agrees ⟨7, .ready⟩ demoStart ∧
      ∃ l, demoEnd.ledger 7 = some l ∧ Terminal l ∧
        (finish demoEnd 7 l).ledger 7 = some { l with phase := .finished } ∧
        (finish demoEnd 7 l).store = 11 ∧ (finish demoEnd 7 l).store ≠ demoInitial.store := by
  have composed := selected_clause_boundary demoSource demoTransfer demoTransported demoEnvSafe
    demoFresh demo_transfer_law () demoInitial 10 7 2 demoReady trivial rfl trivial rfl rfl rfl
    trivial demoPost demoPost (fun _ ↦ True)
    (fun _ frame ↦ frame = ⟨7, .closed⟩)
    (fun v before after ↦ after.store = v ∧ after.store = before.store)
    demoExpr demoPrefix demo_expression_sound demo_prefix_sound demo_exit demoEnd demoEnd 11 11
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨agree, _, l, entry, terminal, _, finished, relation⟩ := composed
  refine ⟨agree, l, entry, terminal, finished, relation.1, ?_⟩
  rw [relation.1]
  decide

end Example

#print axioms selection_constructs_ready
#print axioms selection_preserves_other_ledgers
#print axioms clause_boundary
#print axioms selected_clause_boundary
#print axioms demo_selected_boundary

end AshGenericBoundary

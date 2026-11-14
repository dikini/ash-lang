/-
Connect the abstract typed-handler cut to the generic boundary experiment.

The same certificate supplies the cut's answer and output row and indexes
the boundary's result and outside predicates. `matchesCut` and `exitFromCert`
are explicit bridge obligations. No Ash selection, nearest-handler search,
runtime frame construction, effect-bound soundness or component law is proved.

Build the two imported experiments to a temporary Lean module path first;
neither imported .olean belongs in the repository.
-/

import TypedCut
import GenericBoundary

namespace AshGenericCutBoundary

open AshLogicCut AshGenericBoundary

universe u v s

abbrev ClosedPath (valid : Certificate → Prop) (ordinary : Nat → Port → Port → Prop) :=
  WeakPath (Edge valid ClosedWeaken ordinary) (PortLe ClosedWeaken)

/--
Cut a supplied typed path and connect its same selected certificate to an
actual boundary execution. The bridge must identify the subject/support for
every cut port admitted by this path; the validity-to-exit implication is an
independent semantic contract, not a consequence of a handler's identity.
-/
theorem cut_and_selected_boundary
    {Store : Type u} {Value : Type v} {Subject : Type s}
    (valid : Certificate → Prop) (ordinary : Nat → Port → Port → Prop)
    (inside outsideFrames : List Frame) (input output : Port) (cert : Certificate)
    (path : ClosedPath valid ordinary (inside ++ .handler cert :: outsideFrames) input output)
    (sourceOK : Subject → Store → Prop) (transfer : Subject → Store → Store → Prop)
    (transported envSafe : Subject → Store → Prop)
    (freshIdentity : Nat → Subject → Store → Prop)
    (transferLaw : TransferLaw sourceOK transfer transported) (subject : Subject)
    (before : World Store) (after : Store) (k support : Nat) (entry : Ledger)
    (source : sourceOK subject before.store) (moved : transfer subject before.store after)
    (safe : envSafe subject after) (newPhase : entry.phase = .ready)
    (newSupport : entry.support = support) (freshLedger : before.ledger k = none)
    (freshSubject : freshIdentity k subject before.store)
    (metadata : Certificate → Nat → Subject → Nat → Prop)
    (matchesCut : ∀ row owner,
      ClosedPath valid ordinary inside input ⟨cert.answer, row, owner⟩ →
      ClosedPath valid ordinary outsideFrames ⟨cert.answer, cert.output, owner⟩ output →
      metadata cert owner subject support)
    (intermediate post : Value → World Store → Prop)
    (answerOf : Nat → Value → Prop) (frameAtExit : World Store → ClauseFrame → Prop)
    (outsideResult : List Nat → Value → World Store → World Store → Prop)
    (evalExpr : World Store → Value → World Store → Prop)
    (evalPrefix : Value → World Store → Value → World Store → Prop)
    (expressionSound : ExpressionSound (Ready transported envSafe subject k support)
      intermediate evalExpr)
    (prefixSound : PrefixSound intermediate post evalPrefix)
    (exitFromCert : ∀ owner, valid cert → metadata cert owner subject support →
      ExitLaw k post (answerOf cert.answer) frameAtExit (outsideResult cert.output))
    (mid ending : World Store) (x answer : Value)
    (expressionRun : evalExpr (selectWorld before after k entry) x mid)
    (prefixRun : evalPrefix x mid answer ending) :
    ∃ row owner,
      ClosedPath valid ordinary inside input ⟨cert.answer, row, owner⟩ ∧
      valid cert ∧ ClosedWeaken row cert.bodyBound ∧
      ClosedPath valid ordinary outsideFrames ⟨cert.answer, cert.output, owner⟩ output ∧
      metadata cert owner subject support ∧
      Agrees ⟨k, .ready⟩ (selectWorld before after k entry) ∧ answerOf cert.answer answer ∧
      ∃ l, ending.ledger k = some l ∧ Terminal l ∧
        (∃ frame, frameAtExit ending frame ∧ frame.key = k ∧ frame.phase = l.phase) ∧
        (finish ending k l).ledger k = some { l with phase := .finished } ∧
        outsideResult cert.output answer ending (finish ending k l) := by
  obtain ⟨row, owner, innerPath, checked, weakened, outerPath⟩ :=
    typed_closed_handler_cut path
  have identified := matchesCut row owner innerPath outerPath
  have exitSound := exitFromCert owner checked identified
  have boundary := selected_clause_boundary sourceOK transfer transported envSafe freshIdentity
    transferLaw subject before after k support entry source moved safe newPhase newSupport
    freshLedger freshSubject intermediate post (answerOf cert.answer) frameAtExit
    (outsideResult cert.output) evalExpr evalPrefix expressionSound prefixSound exitSound
    mid ending x answer expressionRun prefixRun
  exact ⟨row, owner, innerPath, checked, weakened, outerPath, identified, boundary⟩

section Example

def demoCert : Certificate := ⟨3, 0, [], []⟩
def demoPort : Port := ⟨0, [], 42⟩

def demoMetadata (c : Certificate) (owner : Nat) (_ : Unit) (support : Nat) : Prop :=
  c = demoCert ∧ owner = 42 ∧ support = 2

theorem demo_path : ClosedPath (fun c ↦ c = demoCert) (fun _ _ _ ↦ False)
    ([] ++ .handler demoCert :: []) demoPort demoPort := by
  exact .cons (.handler demoCert [] 42 rfl (ClosedWeaken.refl [])) (.nil demoPort)

theorem demo_matches : ∀ row owner,
    ClosedPath (fun c ↦ c = demoCert) (fun _ _ _ ↦ False) [] demoPort
      ⟨demoCert.answer, row, owner⟩ →
    ClosedPath (fun c ↦ c = demoCert) (fun _ _ _ ↦ False) []
      ⟨demoCert.answer, demoCert.output, owner⟩ demoPort →
    demoMetadata demoCert owner () 2 := by
  intro _ _ inner _
  have normalized := normalize (PortLe.refl ClosedWeaken.refl)
    (PortLe.trans ClosedWeaken.trans) inner
  cases normalized with
  | nil weaken => exact ⟨rfl, weaken.2.1.symm, rfl⟩

/-- A concrete instance uses both imported theorems and retains the changed store. -/
theorem demo_cut_boundary :
    ∃ row owner,
      ClosedPath (fun c ↦ c = demoCert) (fun _ _ _ ↦ False) [] demoPort
        ⟨demoCert.answer, row, owner⟩ ∧
      ClosedPath (fun c ↦ c = demoCert) (fun _ _ _ ↦ False) []
        ⟨demoCert.answer, demoCert.output, owner⟩ demoPort ∧
      demoMetadata demoCert owner () 2 ∧
      ∃ l, Terminal l ∧ (finish demoEnd 7 l).store = 11 ∧
        (finish demoEnd 7 l).store ≠ demoInitial.store := by
  have result := cut_and_selected_boundary (fun c ↦ c = demoCert) (fun _ _ _ ↦ False)
    [] [] demoPort demoPort demoCert demo_path demoSource demoTransfer demoTransported
    demoEnvSafe demoFresh demo_transfer_law () demoInitial 10 7 2 demoReady trivial rfl trivial
    rfl rfl rfl trivial demoMetadata demo_matches demoPost demoPost (fun _ _ ↦ True)
    (fun _ frame ↦ frame = ⟨7, .closed⟩)
    (fun _ v before after ↦ after.store = v ∧ after.store = before.store)
    demoExpr demoPrefix demo_expression_sound demo_prefix_sound (fun _ _ _ ↦ demo_exit)
    demoEnd demoEnd 11 11 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨row, owner, inner, _, _, outer, metadata, _, _, l, _, terminal, _, _, relation⟩ := result
  refine ⟨row, owner, inner, outer, metadata, l, terminal, relation.1, ?_⟩
  rw [relation.1]
  decide

end Example

#print axioms cut_and_selected_boundary
#print axioms demo_cut_boundary

end AshGenericCutBoundary

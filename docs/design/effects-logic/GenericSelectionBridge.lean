/-
Bounded runtime handler selection connected to the abstract typed cut.

An activation stores its own clause, lexical environment, payload binder,
effect identity and retained certificate. Per-activation admission, expression
soundness, transfer and outside contracts remain assumptions. In particular,
certificate equality alone cannot authenticate a clause or environment.

This is not a proof of Ash's machine, the soundness of its type checker, or
the construction of witnesses for arbitrary captures.
-/

import Selection
import GenericCutBoundary

namespace AshGenericSelectionBridge

open AshSelection AshLogicCut AshGenericBoundary AshGenericCutBoundary

abbrev Env := Nat → Nat
abbrev Context := Nat → Option Nat

def bind {α : Type} (env : Nat → α) (name : Nat) (value : α) : Nat → α :=
  fun x ↦ if x = name then value else env x

def EnvTyped (hasType : Nat → Nat → Prop) (ctx : Context) (env : Env) : Prop :=
  ∀ x ty, ctx x = some ty → hasType (env x) ty

theorem bind_typed (hasType : Nat → Nat → Prop) (ctx : Context) (env : Env)
    (name value ty : Nat) (saved : EnvTyped hasType ctx env) (arg : hasType value ty) :
    EnvTyped hasType (bind ctx name (some ty)) (bind env name value) := by
  intro x candidate lookup
  by_cases same : x = name
  · subst x
    simp [bind] at lookup ⊢
    subst candidate
    exact arg
  · simp only [bind, if_neg same] at lookup ⊢
    exact saved x candidate lookup

structure Handler where
  activation : Nat
  staticId : Nat
  effectId : Nat
  clause : Nat
  binder : Nat
  savedEnv : Env
  savedContext : Context
  payloadTy : Nat
  certificate : Certificate

inductive Frame where
  | ordinary (id : Nat)
  | handler (h : Handler)

def eraseFrame : Frame → AshLogicCut.Frame
  | .ordinary id => .ordinary id
  | .handler h => .handler h.certificate

def accepts (effectId : Nat) : Frame → Bool
  | .ordinary _ => false
  | .handler h => h.effectId == effectId

/-- Admission is attached to the whole activation, not just its cut certificate. -/
structure Admission (hasType : Nat → Nat → Prop)
    (clauseTyped : Nat → Context → Certificate → Prop)
    (declared : Nat → Nat → Nat → Nat → Nat → Certificate → Prop) (h : Handler) : Prop where
  source_matches : declared h.staticId h.effectId h.clause h.binder h.payloadTy h.certificate
  instance_matches : h.certificate.effectId = h.effectId
  saved_typed : EnvTyped hasType h.savedContext h.savedEnv
  clause_typed : clauseTyped h.clause (bind h.savedContext h.binder (some h.payloadTy))
    h.certificate

structure Target where
  activation : Nat
  staticId : Nat
  effectId : Nat
  clause : Nat
  env : Env
  captured : List Frame
  outside : List Frame
  certificate : Certificate

/-- This is the bounded successful selection step, with payload already evaluated. -/
inductive Select (requested payload : Nat) (stack : List Frame) : Target → Prop where
  | select (inner outer : List Frame) (h : Handler)
      (choice : Selection (accepts requested) stack inner (.handler h) outer) :
      Select requested payload stack
        ⟨h.activation, h.staticId, h.effectId, h.clause,
          bind h.savedEnv h.binder payload, inner ++ [.handler h], outer, h.certificate⟩

/-- Nearest selection fixes the entire target, including the saved lexical environment. -/
theorem select_unique {requested payload : Nat} {stack : List Frame} {left right : Target}
    (a : Select requested payload stack left) (b : Select requested payload stack right) :
    left = right := by
  cases a with
  | select inner outer h choice =>
      cases b with
      | select inner' outer' h' choice' =>
          obtain ⟨rfl, same, rfl⟩ := AshSelection.unique choice choice'
          cases same
          rfl

/-- Derive the actual selected activation's admission and typed-frame cut. -/
theorem selected_activation_cut
    (hasType : Nat → Nat → Prop) (clauseTyped : Nat → Context → Certificate → Prop)
    (declared : Nat → Nat → Nat → Nat → Nat → Certificate → Prop)
    (valid : Certificate → Prop) (ordinary : Nat → Port → Port → Prop)
    (requested payload : Nat) (stack inner outer : List Frame) (h : Handler)
    (choice : Selection (accepts requested) stack inner (.handler h) outer)
    (admitted : ∀ handler, .handler handler ∈ stack → Admission hasType clauseTyped declared handler)
    (payloadTyped : hasType payload h.payloadTy) (input output : Port)
    (path : ClosedPath valid ordinary (stack.map eraseFrame) input output) :
    h.effectId = requested ∧ h.certificate.effectId = requested ∧
      declared h.staticId h.effectId h.clause h.binder h.payloadTy h.certificate ∧
      EnvTyped hasType (bind h.savedContext h.binder (some h.payloadTy))
        (bind h.savedEnv h.binder payload) ∧
      clauseTyped h.clause (bind h.savedContext h.binder (some h.payloadTy)) h.certificate ∧
      ∃ row owner,
        ClosedPath valid ordinary (inner.map eraseFrame) input ⟨h.certificate.answer, row, owner⟩ ∧
        valid h.certificate ∧ ClosedWeaken row h.certificate.bodyBound ∧
        ClosedPath valid ordinary (outer.map eraseFrame)
          ⟨h.certificate.answer, h.certificate.output, owner⟩ output := by
  obtain ⟨shape, found, _⟩ := AshSelection.sound choice
  have member : Frame.handler h ∈ stack := by rw [shape]; simp
  have auth := admitted h member
  have effect : h.effectId = requested := by simpa [accepts] using found
  have cutPath : ClosedPath valid ordinary
      (inner.map eraseFrame ++ .handler h.certificate :: outer.map eraseFrame) input output := by
    simpa [shape, List.map_append, eraseFrame] using path
  obtain ⟨row, owner, inside, checked, bounded, outside⟩ := typed_closed_handler_cut cutPath
  exact ⟨effect, auth.instance_matches.trans effect, auth.source_matches,
    bind_typed hasType h.savedContext h.savedEnv h.binder payload h.payloadTy
      auth.saved_typed payloadTyped,
    auth.clause_typed, row, owner, inside, checked, bounded, outside⟩

/--
The selected payload-type premise follows from a common exact-instance
signature only if every handler activation agrees with that signature.
-/
theorem selected_payload_typed (hasType : Nat → Nat → Prop) (signature : Nat → Nat)
    (requested payload : Nat) (stack inner outer : List Frame) (h : Handler)
    (choice : Selection (accepts requested) stack inner (.handler h) outer)
    (agreement : ∀ handler, .handler handler ∈ stack →
      handler.payloadTy = signature handler.effectId)
    (payloadTyped : hasType payload (signature requested)) : hasType payload h.payloadTy := by
  obtain ⟨shape, found, _⟩ := AshSelection.sound choice
  have member : Frame.handler h ∈ stack := by rw [shape]; simp
  have effect : h.effectId = requested := by simpa [accepts] using found
  rw [agreement h member, effect]
  exact payloadTyped

/-- The subject explicitly includes the selected activation, capture, outside and payload. -/
structure Subject where
  inner : List Frame
  selected : Handler
  outer : List Frame
  payload : Nat

/--
Compose actual nearest selection, typed binding, the retained cut certificate,
and the clause boundary. The interpreter relation is indexed by the selected
clause and its payload-extended saved environment. `matchesCut` relates the
cut's owner to the exact subject and support; its truth is an additional
semantic assumption. The transfer, expression, prefix and exit laws are
independent assumptions.
-/
theorem selected_actual_clause_boundary
    {Store : Type} (hasType : Nat → Nat → Prop)
    (clauseTyped : Nat → Context → Certificate → Prop)
    (declared : Nat → Nat → Nat → Nat → Nat → Certificate → Prop)
    (valid : Certificate → Prop) (ordinary : Nat → Port → Port → Prop)
    (requested payload : Nat) (stack inner outer : List Frame) (h : Handler)
    (choice : Selection (accepts requested) stack inner (.handler h) outer)
    (admitted : ∀ handler, .handler handler ∈ stack → Admission hasType clauseTyped declared handler)
    (payloadTyped : hasType payload h.payloadTy) (input output : Port)
    (path : ClosedPath valid ordinary (stack.map eraseFrame) input output)
    (sourceOK : Subject → Store → Prop) (transfer : Subject → Store → Store → Prop)
    (transported envSafe : Subject → Store → Prop)
    (freshIdentity : Nat → Subject → Store → Prop)
    (transferLaw : TransferLaw sourceOK transfer transported)
    (before : World Store) (after : Store) (k support : Nat) (entry : Ledger)
    (source : sourceOK ⟨inner, h, outer, payload⟩ before.store)
    (moved : transfer ⟨inner, h, outer, payload⟩ before.store after)
    (safe : envSafe ⟨inner, h, outer, payload⟩ after)
    (newPhase : entry.phase = .ready) (newSupport : entry.support = support)
    (freshLedger : before.ledger k = none)
    (freshSubject : freshIdentity k ⟨inner, h, outer, payload⟩ before.store)
    (metadata : Certificate → Nat → Subject → Nat → Prop)
    (matchesCut : ∀ row owner,
      ClosedPath valid ordinary (inner.map eraseFrame) input ⟨h.certificate.answer, row, owner⟩ →
      ClosedPath valid ordinary (outer.map eraseFrame)
        ⟨h.certificate.answer, h.certificate.output, owner⟩ output →
      metadata h.certificate owner ⟨inner, h, outer, payload⟩ support)
    (intermediate post : Nat → World Store → Prop)
    (answerOf : Nat → Nat → Prop) (frameAtExit : World Store → ClauseFrame → Prop)
    (outsideResult : List Nat → Nat → World Store → World Store → Prop)
    (evalExpr : Nat → Env → World Store → Nat → World Store → Prop)
    (evalPrefix : Nat → World Store → Nat → World Store → Prop)
    (expressionLaw :
      clauseTyped h.clause (bind h.savedContext h.binder (some h.payloadTy)) h.certificate →
      EnvTyped hasType (bind h.savedContext h.binder (some h.payloadTy))
        (bind h.savedEnv h.binder payload) →
      ExpressionSound (Ready transported envSafe ⟨inner, h, outer, payload⟩ k support)
        intermediate (evalExpr h.clause (bind h.savedEnv h.binder payload)))
    (prefixSound : PrefixSound intermediate post evalPrefix)
    (exitFromCert : ∀ owner, valid h.certificate →
      metadata h.certificate owner ⟨inner, h, outer, payload⟩ support →
      ExitLaw k post (answerOf h.certificate.answer) frameAtExit
        (outsideResult h.certificate.output))
    (mid ending : World Store) (x answer : Nat)
    (expressionRun : evalExpr h.clause (bind h.savedEnv h.binder payload)
      (selectWorld before after k entry) x mid)
    (prefixRun : evalPrefix x mid answer ending) :
    h.effectId = requested ∧ h.certificate.effectId = requested ∧
      declared h.staticId h.effectId h.clause h.binder h.payloadTy h.certificate ∧
      EnvTyped hasType (bind h.savedContext h.binder (some h.payloadTy))
        (bind h.savedEnv h.binder payload) ∧
      clauseTyped h.clause (bind h.savedContext h.binder (some h.payloadTy)) h.certificate ∧
      ∃ row owner,
        ClosedPath valid ordinary (inner.map eraseFrame) input ⟨h.certificate.answer, row, owner⟩ ∧
        valid h.certificate ∧ ClosedWeaken row h.certificate.bodyBound ∧
        ClosedPath valid ordinary (outer.map eraseFrame)
          ⟨h.certificate.answer, h.certificate.output, owner⟩ output ∧
        metadata h.certificate owner ⟨inner, h, outer, payload⟩ support ∧
        Agrees ⟨k, .ready⟩ (selectWorld before after k entry) ∧
        answerOf h.certificate.answer answer ∧
        ∃ l, ending.ledger k = some l ∧ Terminal l ∧
          (∃ frame, frameAtExit ending frame ∧ frame.key = k ∧ frame.phase = l.phase) ∧
          (finish ending k l).ledger k = some { l with phase := .finished } ∧
          outsideResult h.certificate.output answer ending (finish ending k l) := by
  obtain ⟨effect, certEffect, origin, environment, clause, row, owner, inside, checked, bounded,
    outside⟩ :=
    selected_activation_cut hasType clauseTyped declared valid ordinary requested payload stack inner outer h
      choice admitted payloadTyped input output path
  have identified := matchesCut row owner inside outside
  have boundary := selected_clause_boundary sourceOK transfer transported envSafe freshIdentity
    transferLaw ⟨inner, h, outer, payload⟩ before after k support entry source moved safe newPhase
    newSupport freshLedger freshSubject intermediate post (answerOf h.certificate.answer)
    frameAtExit (outsideResult h.certificate.output)
    (evalExpr h.clause (bind h.savedEnv h.binder payload)) evalPrefix
    (expressionLaw clause environment) prefixSound (exitFromCert owner checked identified)
    mid ending x answer expressionRun prefixRun
  exact ⟨effect, certEffect, origin, environment, clause, row, owner, inside, checked, bounded,
    outside, identified, boundary⟩

/-- Equal cut certificates can describe different saved clause bodies. -/
theorem certificate_does_not_identify_clause :
    ∃ left right : Handler, left.certificate = right.certificate ∧ left.clause ≠ right.clause := by
  let cert : Certificate := ⟨0, 0, [], []⟩
  let h : Handler := ⟨0, 0, 0, 1, 0, (fun _ ↦ 0), (fun _ ↦ none), 0, cert⟩
  refine ⟨h, { h with clause := 2 }, rfl, ?_⟩
  decide

section Example

def exampleHandler (activation effect clause base : Nat) : Handler :=
  ⟨activation, 1, effect, clause, 2, (fun name ↦ base + name), (fun _ ↦ none), 0,
    ⟨effect, 0, [], []⟩⟩

def crossed : Handler := exampleHandler 10 8 101 10
def nearest : Handler := exampleHandler 11 7 102 20
def farther : Handler := exampleHandler 12 7 103 30

def exampleStack : List Frame :=
  [.ordinary 5, .handler crossed, .handler nearest, .handler farther]

def exampleTarget : Target :=
  ⟨11, 1, 7, 102, bind nearest.savedEnv nearest.binder 42,
    [.ordinary 5, .handler crossed, .handler nearest], [.handler farther], nearest.certificate⟩

/-- Nonmatching frames are captured; the nearest matching activation supplies the clause. -/
theorem example_select : Select 7 42 exampleStack exampleTarget := by
  apply Select.select [.ordinary 5, .handler crossed] [.handler farther] nearest
  apply Selection.pass
  · rfl
  apply Selection.pass
  · rfl
  exact Selection.here _ _ rfl

/-- Payload binding shadows the selected environment, not the crossed or farther one. -/
theorem example_bound_environment : exampleTarget.env 2 = 42 ∧ exampleTarget.env 3 = 23 := by
  decide

end Example

#print axioms bind_typed
#print axioms select_unique
#print axioms selected_activation_cut
#print axioms selected_payload_typed
#print axioms selected_actual_clause_boundary
#print axioms certificate_does_not_identify_clause
#print axioms example_select
#print axioms example_bound_environment

end AshGenericSelectionBridge

/-
Conditional adapter from bounded nearest selection to replay entry.

The capture-to-support binding and preservation of the selected activation
stamp by realization are explicit premises. The component contract supplies
the translated frame order. No construction of these premises, concrete Ash
machine simulation, branch evaluation, or ledger synchronization is proved.
-/

import GenericSelectionBridge
import GenericReplayBridge

namespace AshGenericSelectionReplay

open AshSelection AshGenericSelectionBridge GenericReplayBridge GenericLink
open AshLogicCut (Certificate)

structure Stamp where
  activation : Nat
  staticId : Nat
  effectId : Nat
  certificate : Certificate
  deriving DecidableEq

def stamp (h : Handler) : Stamp := ⟨h.activation, h.staticId, h.effectId, h.certificate⟩

def frameStamp : Frame → Option Stamp
  | .ordinary _ => none
  | .handler h => some (stamp h)

/--
The caller binds a support to the actual selected subject and capability key.
`subjectOf` and `keyOf` are independent projections supplied by that caller.
Their correctness and their synchronization with replay entry and a concrete
runtime ledger are not established by the imported component contract.
-/
structure BoundSupport {World Support Key : Type}
    (contract : Contract Frame Certificate World Support) (keyOf : Support → Key)
    (subjectOf : Support → Subject)
    (s : Support) (subject : Subject) (key : Key) : Prop where
  captureSubject : subjectOf s = subject
  sourceSegment : contract.sourceSegment s = subject.inner ++ [.handler subject.selected]
  sourceCertificate : contract.sourceCertificate s subject.selected.certificate
  capability : keyOf s = key

/-- Split an equality of finite lists ending in singleton elements. -/
theorem split_last {α : Type} (left right : List α) (x y : α)
    (same : left ++ [x] = right ++ [y]) : left = right ∧ x = y := by
  have reversed := congrArg List.reverse same
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append] at reversed
  have hd : x = y := (List.cons.inj reversed).1
  have tl : left.reverse = right.reverse := (List.cons.inj reversed).2
  have prefixes := congrArg List.reverse tl
  simp only [List.reverse_reverse] at prefixes
  exact ⟨prefixes, hd⟩

/--
The actual nearest-selected handler's stamp and certificate survive replay
entry, in the component-supplied order. The selected handler's stored
environment may be translated; stamp equality alone does not identify it.
-/
theorem selected_replay_entry {World Support Key : Type}
    (contract : Contract Frame Certificate World Support) (keyOf : Support → Key)
    (subjectOf : Support → Subject)
    (requested payload : Nat) (stack inner outer : List Frame) (h : Handler)
    (choice : Selection (accepts requested) stack inner (.handler h) outer)
    (s : Support) (key : Key)
    (bound : BoundSupport contract keyOf subjectOf s ⟨inner, h, outer, payload⟩ key)
    (selectedStamp : frameStamp (contract.translateFrame s (.handler h)) = some (stamp h))
    (mode : Mode) (before : World) (branch : Branch Frame) (pending : Support) (after : World)
    (clausePrefix : List Frame) (demand policy : Language) (tail : List Use)
    (ready : contract.ready s before) (outside : contract.framed before)
    (entered : contract.enter mode s before branch pending after)
    (covered : Coverage (.ready demand policy)) (compatible : checkMode mode policy = true)
    (demanded : Use.replay :: tail ∈ demand) :
    h.effectId = requested ∧ keyOf s = key ∧ subjectOf s = ⟨inner, h, outer, payload⟩ ∧
      contract.pending pending branch after ∧ contract.framed after ∧
      branch.inner = inner.map (contract.translateFrame s) ∧
      branch.selected = contract.translateFrame s (.handler h) ∧
      frameStamp branch.selected = some (stamp h) ∧
      contract.certificate branch.selected = some h.certificate ∧
      contract.sourceCertificate pending h.certificate ∧
      runningControl branch key clausePrefix outer =
        branch.frames.map Item.frame ++ Item.returnTo key :: savedControl key clausePrefix outer ∧
      PolicyStep (.ready demand policy) (awaiting mode demand policy) ∧
      Coverage (awaiting mode demand policy) := by
  obtain ⟨_, found, _⟩ := AshSelection.sound choice
  have effect : h.effectId = requested := by simpa [accepts] using found
  obtain ⟨pendingOK, framed, certified, ordered, nextCert⟩ :=
    contract.enterSound mode s before branch pending after h.certificate ready outside entered
      bound.sourceCertificate
  have ordered' : branch.inner ++ [branch.selected] =
      inner.map (contract.translateFrame s) ++ [contract.translateFrame s (.handler h)] := by
    simpa [Branch.frames, bound.sourceSegment] using ordered
  obtain ⟨innerEq, selectedEq⟩ := split_last _ _ _ _ ordered'
  have concreteStamp : frameStamp branch.selected = some (stamp h) := by
    rw [selectedEq]
    exact selectedStamp
  have step := policy_entry mode demand policy tail covered compatible demanded
  exact ⟨effect, bound.capability, bound.captureSubject, pendingOK, framed, innerEq, selectedEq, concreteStamp,
    certified, nextCert, rfl, step, policy_step_preserves_coverage step covered⟩

/-- Exact frame restoration needs the stronger realization law, including saved environment. -/
theorem selected_replay_exact_frame {World Support : Type}
    (contract : Contract Frame Certificate World Support) (s : Support)
    (inner : List Frame) (h : Handler) (branch : Branch Frame)
    (ordered : branch.frames = (inner ++ [Frame.handler h]).map (contract.translateFrame s))
    (unchanged : contract.translateFrame s (.handler h) = .handler h) :
    branch.selected = .handler h := by
  have ordered' : branch.inner ++ [branch.selected] =
      inner.map (contract.translateFrame s) ++ [contract.translateFrame s (.handler h)] := by
    simpa [Branch.frames] using ordered
  exact (split_last _ _ _ _ ordered').2.trans unchanged

/-- A shared static certificate does not identify a dynamic activation. -/
theorem same_certificate_different_activation :
    ∃ left right : Handler, left.certificate = right.certificate ∧
      left.staticId = right.staticId ∧ left.activation ≠ right.activation := by
  let cert : Certificate := ⟨0, 0, [], []⟩
  let h : Handler := ⟨0, 0, 0, 1, 0, (fun _ ↦ 0), (fun _ ↦ none), 0, cert⟩
  refine ⟨h, { h with activation := 1 }, rfl, rfl, ?_⟩
  decide

#print axioms split_last
#print axioms selected_replay_entry
#print axioms selected_replay_exact_frame
#print axioms same_certificate_different_activation

end AshGenericSelectionReplay

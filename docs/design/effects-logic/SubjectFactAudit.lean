import Lean
import GenericRegularPolicy
import MultiShotWitness

set_option autoImplicit false

/-!
An isolated audit model for DN-0059's subject-indexed proposition direction.

Facts are compiler-side data. `Derives` computes implications of independently
accepted seeds and rules; it does not verify arbitrary user declarations.
The concrete generic environment has four instantiated rules. Its exact closure
is proved below for derivations of any finite depth, without a fuel bound.
Subject equality is structural equality of already resolved, canonical IDs.
No Ash syntax, compiler extraction, module elaboration or whole-language
soundness theorem is represented by this file.
-/

namespace SubjectFactAudit

inductive Ty where
  | int | token | box (element : Ty)
  deriving DecidableEq, Repr

inductive Subject where
  | type (ty : Ty)
  | effect (id : Nat)
  | implementation (id : Nat)
  | operation (id : Nat)
  | value (id : Nat)
  deriving DecidableEq, Repr

inductive Property where
  | prerequisite | candidateI | applicableI | propertyP
  | implements (effect : Nat)
  | atMostOnce | sequentialRetained | immutable
  deriving DecidableEq, Repr

structure Fact where
  subject : Subject
  property : Property
  value : Bool
  deriving DecidableEq, Repr

def positive (s : Subject) (p : Property) : Fact := ⟨s, p, true⟩
def opposite (f : Fact) : Fact := { f with value := !f.value }

structure Rule where
  premises : List Fact
  conclusion : Fact
  deriving DecidableEq, Repr

inductive Derives (seeds : List Fact) (rules : List Rule) : Fact → Prop where
  | seed (f : Fact) : f ∈ seeds → Derives seeds rules f
  | fire (r : Rule) : r ∈ rules →
      (∀ p ∈ r.premises, Derives seeds rules p) → Derives seeds rules r.conclusion

def Holds (meaning : Subject → Property → Bool) (f : Fact) : Prop :=
  meaning f.subject f.property = f.value

/-- Accepting a declaration must establish its semantic implication independently. -/
theorem derivation_sound (meaning : Subject → Property → Bool)
    (seeds : List Fact) (rules : List Rule)
    (seedSound : ∀ f ∈ seeds, Holds meaning f)
    (ruleSound : ∀ r ∈ rules, (∀ p ∈ r.premises, Holds meaning p) → Holds meaning r.conclusion)
    {f : Fact} (derived : Derives seeds rules f) : Holds meaning f := by
  induction derived with
  | seed f member => exact seedSound f member
  | fire r member _ ih => exact ruleSound r member ih

def candidate (t : Ty) := positive (.type (.box t)) .candidateI
def applicable (t : Ty) := positive (.type (.box t)) .applicableI
def condition (t : Ty) := positive (.type t) .prerequisite
def consequence (t : Ty) := positive (.type (.box t)) .propertyP

/-- A generic declaration is a candidate, not usable evidence before its prerequisite. -/
def genericRule (t : Ty) : Rule := ⟨[candidate t, condition t], applicable t⟩

def witnessRule (t : Ty) : Rule := ⟨[applicable t], consequence t⟩

def seeds : List Fact := [candidate .int, candidate .token, condition .int]
def rules : List Rule :=
  [genericRule .int, genericRule .token, witnessRule .int, witnessRule .token]
def exactClosure : List Fact := consequence .int :: applicable .int :: seeds

theorem int_applicable : Derives seeds rules (applicable .int) := by
  apply Derives.fire (genericRule .int) (by simp [rules])
  intro p member
  simp only [genericRule, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .seed _ (by simp [seeds])
  · exact .seed _ (by simp [seeds])

theorem int_consequence : Derives seeds rules (consequence .int) := by
  apply Derives.fire (witnessRule .int) (by simp [rules])
  intro p member
  have same : p = applicable .int := by simpa [witnessRule] using member
  subst p
  exact int_applicable

theorem rules_preserve_exact_closure (r : Rule) (member : r ∈ rules)
    (premises : ∀ p ∈ r.premises, p ∈ exactClosure) : r.conclusion ∈ exactClosure := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp [genericRule, exactClosure]
  · have missing := premises (condition .token) (by simp [genericRule])
    simp [exactClosure, seeds, candidate, applicable, condition, consequence, positive] at missing
  · simp [witnessRule, exactClosure]
  · have missing := premises (applicable .token) (by simp [witnessRule])
    simp [exactClosure, seeds, candidate, applicable, condition, consequence, positive] at missing

/-- The whole closure, at arbitrary derivation depth, has exactly these five facts. -/
theorem derives_iff_exact_closure (f : Fact) : Derives seeds rules f ↔ f ∈ exactClosure := by
  constructor
  · intro derived
    induction derived with
    | seed f member => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
    | fire r member _ ih => exact rules_preserve_exact_closure r member ih
  · intro member
    simp only [exactClosure, List.mem_cons] at member
    rcases member with rfl | rfl | member
    · exact int_consequence
    · exact int_applicable
    · exact .seed f member

/-- Neither the positive fact nor its negative follows when the prerequisite is absent. -/
theorem conditional_generic_leaves_unknown :
    ¬ Derives seeds rules (applicable .token) ∧
    ¬ Derives seeds rules (consequence .token) ∧
    ¬ Derives seeds rules (opposite (consequence .token)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [derives_iff_exact_closure] <;> decide

def meaning (tokenProperty : Bool) : Subject → Property → Bool
  | .type (.box .int), .candidateI => true
  | .type (.box .token), .candidateI => true
  | .type .int, .prerequisite => true
  | .type (.box .int), .applicableI => true
  | .type (.box .int), .propertyP => true
  | .type (.box .token), .propertyP => tokenProperty
  | _, _ => false

def IsModel (model : Subject → Property → Bool) : Prop :=
  (∀ f ∈ seeds, Holds model f) ∧
  (∀ r ∈ rules, (∀ p ∈ r.premises, Holds model p) → Holds model r.conclusion)

/-- Both interpretations independently satisfy every seed and implication. -/
theorem meaning_is_model (tokenProperty : Bool) : IsModel (meaning tokenProperty) := by
  constructor
  · intro f member
    simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  · intro r member premises
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rfl
    · have impossible := premises (condition .token) (by simp [genericRule])
      change false = true at impossible
      cases impossible
    · rfl
    · have impossible := premises (applicable .token) (by simp [witnessRule])
      change false = true at impossible
      cases impossible

/-- Accepted candidates and valid rules do not fix the unsupported property's truth. -/
theorem conditional_generic_is_semantically_underdetermined :
    IsModel (meaning false) ∧ IsModel (meaning true) ∧
    ¬ Holds (meaning false) (consequence .token) ∧
    Holds (meaning true) (consequence .token) := by
  exact ⟨meaning_is_model false, meaning_is_model true,
    by simp [Holds, meaning, consequence, positive], rfl⟩

/-- A true property does not supply applicable interface evidence in a valid model. -/
theorem interface_implication_has_no_converse :
    IsModel (meaning true) ∧ Holds (meaning true) (consequence .token) ∧
    ¬ Holds (meaning true) (applicable .token) := by
  exact ⟨meaning_is_model true, rfl, by simp [Holds, meaning, applicable, positive]⟩

/-- Derivability from an unvalidated assertion is not semantic verification. -/
theorem unvalidated_assertion_countermodel :
    let f := positive (.value 0) .immutable
    Derives [f] [] f ∧ ¬ Holds (meaning false) f := by
  exact ⟨.seed _ (by simp), by simp [Holds, meaning, positive]⟩

def hasConflict (facts : List Fact) : Bool :=
  facts.any fun f ↦ decide (opposite f ∈ facts)

/-- The finite checker compares full canonical subjects and instantiated properties. -/
theorem hasConflict_iff (facts : List Fact) : hasConflict facts = true ↔
    ∃ f ∈ facts, opposite f ∈ facts := by
  simp [hasConflict, List.any_eq_true]

theorem conflicting_facts_have_no_semantic_model (facts : List Fact)
    (meaning : Subject → Property → Bool) (valid : ∀ f ∈ facts, Holds meaning f) :
    hasConflict facts = true → False := by
  intro conflict
  obtain ⟨f, member, other⟩ := (hasConflict_iff facts).mp conflict
  have impossible := (valid f member).symm.trans (valid (opposite f) other)
  cases value : f.value <;> simp [opposite, value] at impossible

theorem derived_positive_conflicts_with_direct_negative :
    Derives seeds rules (consequence .int) ∧
    hasConflict (opposite (consequence .int) :: exactClosure) = true := by
  exact ⟨int_consequence, by decide⟩

theorem unknown_is_no_conflict : hasConflict exactClosure = false := by decide

inductive Spelling where
  | localMany | importedMany | once
  deriving DecidableEq, Repr

def resolve : Spelling → Subject
  | .localMany | .importedMany => .operation 11
  | .once => .operation 10

theorem aliases_cannot_hide_a_conflict :
    resolve .localMany = resolve .importedMany ∧
    hasConflict [positive (resolve .localMany) .sequentialRetained,
      opposite (positive (resolve .importedMany) .sequentialRetained)] = true := by decide

/-- An implementation, its operation, and its effect are different resolved subjects. -/
theorem different_subjects_are_not_conflicts :
    hasConflict [positive (.effect 7) (.implements 7),
      opposite (positive (.implementation 7) (.implements 7)),
      positive (.operation 7) (.implements 7)] = false ∧
    hasConflict [positive (.implementation 7) (.implements 7),
      opposite (positive (.implementation 7) (.implements 8))] = false := by decide

/-- Same effect membership does not transport a policy between implementations. -/
theorem no_rules_only_seeds (facts : List Fact) (f : Fact)
    (derived : Derives facts [] f) : f ∈ facts := by
  induction derived with
  | seed _ member => exact member
  | fire _ member _ _ => cases member

theorem same_effect_does_not_transfer_policy :
    let facts := [positive (.implementation 10) (.implements 7),
      positive (.implementation 11) (.implements 7), positive (.operation 11) .sequentialRetained]
    Derives facts [] (positive (.operation 11) .sequentialRetained) ∧
    ¬ Derives facts [] (positive (.operation 10) .sequentialRetained) := by
  dsimp
  constructor
  · exact .seed _ (by simp)
  · intro derived
    have member := no_rules_only_seeds _ _ derived
    have absent : positive (.operation 10) .sequentialRetained ∉
        [positive (.implementation 10) (.implements 7),
          positive (.implementation 11) (.implements 7),
          positive (.operation 11) .sequentialRetained] := by decide
    exact absent member

open GenericMode

def onceOperation : Subject := .operation 10
def manyOperation : Subject := .operation 11

def policyFacts : List Fact :=
  [positive onceOperation .atMostOnce, positive manyOperation .sequentialRetained]

/-- An explicit compiler rule connects an operation's fact to its use mode. -/
def HasPolicy (operation : Subject) : Mode → Prop
  | .move => positive operation .atMostOnce ∈ policyFacts
  | .retained => positive operation .sequentialRetained ∈ policyFacts

def twoDemand : List (List Event) := [[.replay, .replay, .close, .finish]]

def BodyFits (mode : Mode) (demand : List (List Event)) : Prop :=
  ∀ trace ∈ demand, GenericMode.Run mode .ready trace .done

theorem retained_body_fits_iff_regular_automaton (demand : List (List Event)) :
    BodyFits .retained demand ↔ ∀ trace ∈ demand, GenericRegularPolicy.accepts trace := by
  constructor
  · intro fits trace member
    exact (GenericRegularPolicy.automaton_iff_mode_run trace).mpr (fits trace member)
  · intro fits trace member
    exact (GenericRegularPolicy.automaton_iff_mode_run trace).mp (fits trace member)

theorem retained_body_fits : BodyFits .retained twoDemand := by
  intro trace member
  have same : trace = [.replay, .replay, .close, .finish] := by
    simpa [twoDemand] using member
  subst trace
  exact retained_replays_then_closes 2

theorem once_body_rejects_two_sequential_resumes : ¬ BodyFits .move twoDemand := by
  intro fits
  have run := fits [.replay, .replay, .close, .finish] (by simp [twoDemand])
  have shape := move_completed_trace_shape run
  cases shape with
  | inl impossible => cases impossible
  | inr impossible => cases impossible

theorem operation_specific_policy_checks :
    HasPolicy onceOperation .move ∧ HasPolicy manyOperation .retained ∧
    ¬ HasPolicy onceOperation .retained ∧
    ¬ BodyFits .move twoDemand ∧ BodyFits .retained twoDemand := by
  refine ⟨?_, ?_, ?_, once_body_rejects_two_sequential_resumes, retained_body_fits⟩
  · simp [HasPolicy, policyFacts]
  · simp [HasPolicy, policyFacts]
  · simp [HasPolicy, policyFacts, onceOperation, manyOperation, positive]

/-!
The runtime extension below is deliberately small but includes actual resource
availability. A replay executes the supplied partial capture action using reply
`true`. Close is explicitly pure, total, and world-preserving; its policy step
consumes the control template. Finish changes only the control phase. These
close semantics are model assumptions, not an account of effectful Ash cleanup.
The Boolean world tracks replay availability, not resource discharge, access,
aliases, cleanup effects, or interpreter identity.
-/

open AshMultiShotWitness

inductive SupportedRun (capture : Capture) (mode : Mode) :
    Phase → World → List Event → Phase → World → Prop where
  | nil (phase : Phase) (world : World) : SupportedRun capture mode phase world [] phase world
  | replay {phase next finalPhase : Phase} {world after finalWorld : World}
      {events : List Event} (result : Nat) :
      GenericMode.Step mode phase .replay next → capture true world = some (result, after) →
      SupportedRun capture mode next after events finalPhase finalWorld →
      SupportedRun capture mode phase world (.replay :: events) finalPhase finalWorld
  | close {phase next finalPhase : Phase} {world finalWorld : World} {events : List Event} :
      GenericMode.Step mode phase .close next →
      SupportedRun capture mode next world events finalPhase finalWorld →
      SupportedRun capture mode phase world (.close :: events) finalPhase finalWorld
  | finish {phase next finalPhase : Phase} {world finalWorld : World} {events : List Event} :
      GenericMode.Step mode phase .finish next →
      SupportedRun capture mode next world events finalPhase finalWorld →
      SupportedRun capture mode phase world (.finish :: events) finalPhase finalWorld

/-- Runtime availability adds obligations rather than enlarging the policy language. -/
theorem supported_run_refines_policy {capture : Capture} {mode : Mode}
    {phase finalPhase : Phase} {world finalWorld : World} {events : List Event}
    (run : SupportedRun capture mode phase world events finalPhase finalWorld) :
    GenericMode.Run mode phase events finalPhase := by
  induction run with
  | nil phase _ => exact .nil phase
  | replay _ step _ _ ih => exact .cons step ih
  | close step _ ih => exact .cons step ih
  | finish step _ ih => exact .cons step ih

theorem reusable_capture_runs_all_finite_replays (n : Nat) :
    SupportedRun replayable .retained .ready true
      (List.replicate n .replay ++ [.close, .finish]) .done true := by
  induction n with
  | zero => exact .close (.close .retained) (.finish (.finishClosed .retained) (.nil .done true))
  | succ n ih =>
    simpa [List.replicate_succ] using SupportedRun.replay 1 .retainedReplay rfl ih

theorem irreversible_capture_cannot_run_two :
    ¬ ∃ finalWorld, SupportedRun singleOwner .retained .ready true
      [.replay, .replay, .close, .finish] .done finalWorld := by
  intro ⟨finalWorld, run⟩
  cases run with
  | replay result first used rest =>
    cases first
    simp [singleOwner, answer] at used
    rcases used with ⟨rfl, rfl⟩
    cases rest with
    | replay _ _ usedAgain _ => simp [singleOwner] at usedAgain

/-- Conservative support covers every trace permitted by the selected policy. -/
def SupportsPolicy (capture : Capture) (mode : Mode) : Prop :=
  ∀ trace, GenericMode.Run mode .ready trace .done →
    ∃ finalWorld, SupportedRun capture mode .ready true trace .done finalWorld

theorem reusable_capture_supports_retained_policy : SupportsPolicy replayable .retained := by
  intro trace permitted
  obtain ⟨n, rfl⟩ := retained_completed_trace_shape permitted
  exact ⟨true, reusable_capture_runs_all_finite_replays n⟩

theorem irreversible_capture_lacks_retained_support : ¬ SupportsPolicy singleOwner .retained := by
  intro support
  exact irreversible_capture_cannot_run_two
    (support [.replay, .replay, .close, .finish] (retained_replays_then_closes 2))

/-- Same operation fact and body demand; actual captured support remains independent. -/
theorem policy_and_demand_do_not_supply_capture_support :
    HasPolicy manyOperation .retained ∧ BodyFits .retained twoDemand ∧
    SupportsPolicy replayable .retained ∧ ¬ SupportsPolicy singleOwner .retained := by
  exact ⟨operation_specific_policy_checks.2.1, retained_body_fits,
    reusable_capture_supports_retained_policy, irreversible_capture_lacks_retained_support⟩

def runtimeCapture (runtimeInstance : Bool) : Capture :=
  if runtimeInstance then replayable else singleOwner

/-- A symbolic parameter admits both runtime instances unless refined explicitly. -/
def UniformStaticCaptureFact : Prop :=
  ∀ runtimeInstance, SupportsPolicy (runtimeCapture runtimeInstance) .retained

theorem one_good_runtime_instance_does_not_validate_static_fact :
    SupportsPolicy (runtimeCapture true) .retained ∧ ¬ UniformStaticCaptureFact := by
  constructor
  · exact reusable_capture_supports_retained_policy
  · intro uniform
    exact irreversible_capture_lacks_retained_support (uniform false)

end SubjectFactAudit

/- All new proofs have explicit kernel axiom reports. -/
#print axioms SubjectFactAudit.derivation_sound
#print axioms SubjectFactAudit.int_applicable
#print axioms SubjectFactAudit.int_consequence
#print axioms SubjectFactAudit.rules_preserve_exact_closure
#print axioms SubjectFactAudit.derives_iff_exact_closure
#print axioms SubjectFactAudit.conditional_generic_leaves_unknown
#print axioms SubjectFactAudit.meaning_is_model
#print axioms SubjectFactAudit.conditional_generic_is_semantically_underdetermined
#print axioms SubjectFactAudit.interface_implication_has_no_converse
#print axioms SubjectFactAudit.unvalidated_assertion_countermodel
#print axioms SubjectFactAudit.hasConflict_iff
#print axioms SubjectFactAudit.conflicting_facts_have_no_semantic_model
#print axioms SubjectFactAudit.derived_positive_conflicts_with_direct_negative
#print axioms SubjectFactAudit.unknown_is_no_conflict
#print axioms SubjectFactAudit.aliases_cannot_hide_a_conflict
#print axioms SubjectFactAudit.different_subjects_are_not_conflicts
#print axioms SubjectFactAudit.no_rules_only_seeds
#print axioms SubjectFactAudit.same_effect_does_not_transfer_policy
#print axioms SubjectFactAudit.retained_body_fits_iff_regular_automaton
#print axioms SubjectFactAudit.retained_body_fits
#print axioms SubjectFactAudit.once_body_rejects_two_sequential_resumes
#print axioms SubjectFactAudit.operation_specific_policy_checks
#print axioms SubjectFactAudit.supported_run_refines_policy
#print axioms SubjectFactAudit.reusable_capture_runs_all_finite_replays
#print axioms SubjectFactAudit.irreversible_capture_cannot_run_two
#print axioms SubjectFactAudit.reusable_capture_supports_retained_policy
#print axioms SubjectFactAudit.irreversible_capture_lacks_retained_support
#print axioms SubjectFactAudit.policy_and_demand_do_not_supply_capture_support
#print axioms SubjectFactAudit.one_good_runtime_instance_does_not_validate_static_fact

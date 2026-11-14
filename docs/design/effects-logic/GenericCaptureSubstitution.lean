import OrdinaryContinuationControl

/-!
Bounded fixed-U capture and identity-phase environment substitution experiment
for generic-capture-and-coroutines.md. Support projections and surviving full
type carriers have separate interpretations. Actual values, rather than an
ambient symbolic fact set, supply the closed body's environment.

The body grammar has variables, unit, products, an ordinary wrapper, let and
alternatives. It has no effectful call, recursive/nested lambda, quantifier,
hidden lexical nominal or coroutine primitive. Dormant code is an opaque
reusable value with a full type; its body is not invoked here. Native and
compiler correspondence, general Ash substitution and source inference are
not established. Existing owned replay/settlement remains a separate kernel.
-/

namespace GenericCaptureSubstitution

open QualifiedCapture QualifiedCaptureExecution ExplicitTokenDemand

inductive Support where
  | scope (id : Nat)
  | parameter (id : Nat)
  deriving DecidableEq, Repr

inductive Name where
  | scope (id : Nat)
  | full (id : Nat)
  | projection (id : Nat)
  deriving DecidableEq, Repr

abbrev Substitution := Nat → Ty

def Support.instantiate (actual : Substitution) : Support → List Nat
  | .scope id => [id]
  | .parameter id => (actual id).support

def Name.instantiate (actual : Substitution) : Name → List Nat
  | .scope id => [id]
  | .full id => (actual id).names
  | .projection id => (actual id).support

def Support.name : Support → Name
  | .scope id => .scope id
  | .parameter id => .projection id

def supportInstances (actual : Substitution) (support : List Support) : List Nat :=
  support.flatMap (Support.instantiate actual)

def nameInstances (actual : Substitution) (names : List Name) : List Nat :=
  names.flatMap (Name.instantiate actual)

inductive TypeExpr where
  | atom (type : Ty)
  | parameter (id : Nat)
  | product (left right : TypeExpr)
  | saved (field : TypeExpr)
  | arrow (retained : List Support) (domain result : TypeExpr) (latentNames : List Nat)
  deriving DecidableEq, Repr

def TypeExpr.instantiate (actual : Substitution) : TypeExpr → Ty
  | .atom type => type
  | .parameter id => actual id
  | .product left right => .pair (left.instantiate actual) (right.instantiate actual)
  | .saved field => .pair .unit (field.instantiate actual)
  | .arrow retained domain result latentNames =>
      .callable .unrestricted (supportInstances actual retained)
        (domain.instantiate actual) (result.instantiate actual) latentNames []

def TypeExpr.support : TypeExpr → List Support
  | .atom type => type.support.map Support.scope
  | .parameter id => [.parameter id]
  | .product left right => left.support ++ right.support
  | .saved field => field.support
  | .arrow retained _ _ _ => retained

def TypeExpr.names : TypeExpr → List Name
  | .atom type => type.names.map Name.scope
  | .parameter id => [.full id]
  | .product left right => left.names ++ right.names
  | .saved field => field.names
  | .arrow retained domain result latentNames =>
      retained.map Support.name ++ domain.names ++ result.names ++ latentNames.map Name.scope

/-- This selected carrier subset excludes projection-only and bound occurrences. -/
def TypeExpr.carriers : TypeExpr → List Nat
  | .atom _ => []
  | .parameter id => [id]
  | .product left right => left.carriers ++ right.carriers
  | .saved field => field.carriers
  | .arrow _ domain result _ => domain.carriers ++ result.carriers

def freeCarriers (bound : List Nat) (type : TypeExpr) : List Nat :=
  type.carriers.filter (fun id ↦ decide (id ∉ bound))

theorem support_scope_instances (actual : Substitution) (scopes : List Nat) :
    supportInstances actual (scopes.map Support.scope) = scopes := by
  induction scopes <;> simp_all [supportInstances, Support.instantiate]

theorem name_scope_instances (actual : Substitution) (scopes : List Nat) :
    nameInstances actual (scopes.map Name.scope) = scopes := by
  induction scopes <;> simp_all [nameInstances, Name.instantiate]

theorem projection_instances (actual : Substitution) (support : List Support) :
    nameInstances actual (support.map Support.name) = supportInstances actual support := by
  induction support with
  | nil => rfl
  | cons atom rest ih =>
      cases atom <;> simp_all [nameInstances, supportInstances, Support.name,
        Name.instantiate, Support.instantiate]

theorem support_instances_append (actual : Substitution) (left right : List Support) :
    supportInstances actual (left ++ right) =
      supportInstances actual left ++ supportInstances actual right :=
  List.flatMap_append

theorem name_instances_append (actual : Substitution) (left right : List Name) :
    nameInstances actual (left ++ right) =
      nameInstances actual left ++ nameInstances actual right :=
  List.flatMap_append

theorem support_instantiation (actual : Substitution) (type : TypeExpr) :
    (type.instantiate actual).support = supportInstances actual type.support := by
  induction type <;> simp_all only [TypeExpr.instantiate, TypeExpr.support, Ty.support,
    support_instances_append, support_scope_instances, List.nil_append]
  simp [supportInstances, Support.instantiate]

theorem names_instantiation (actual : Substitution) (type : TypeExpr) :
    (type.instantiate actual).names = nameInstances actual type.names := by
  induction type <;> simp_all only [TypeExpr.instantiate, TypeExpr.names, Ty.names,
    name_instances_append, name_scope_instances, projection_instances, List.append_assoc,
    List.nil_append, List.append_nil]
  simp [nameInstances, Name.instantiate]

theorem full_carrier_is_named {type : TypeExpr} {id : Nat}
    (member : id ∈ type.carriers) : Name.full id ∈ type.names := by
  induction type with
  | atom => simp [TypeExpr.carriers] at member
  | parameter other => simpa [TypeExpr.carriers, TypeExpr.names] using member
  | product left right leftIH rightIH =>
      rcases List.mem_append.mp member with member | member
      · exact List.mem_append_left _ (leftIH member)
      · exact List.mem_append_right _ (rightIH member)
  | saved field ih => exact ih member
  | arrow retained domain result latentNames domainIH resultIH =>
      rcases List.mem_append.mp member with member | member
      · simp only [TypeExpr.names, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (domainIH member)))
      · simp only [TypeExpr.names, List.mem_append]
        exact Or.inl (Or.inr (resultIH member))

theorem bound_parameter_is_not_a_free_carrier {bound : List Nat} {type : TypeExpr} {id : Nat}
    (locallyBound : id ∈ bound) : id ∉ freeCarriers bound type := by
  simp [freeCarriers, locallyBound]

structure NamesCovered (bound : List Nat) (required : List Name) (exposed : TypeExpr) : Prop where
  concrete : ∀ id, Name.scope id ∈ required → Name.scope id ∈ exposed.names
  full : ∀ id, Name.full id ∈ required → id ∈ freeCarriers bound exposed
  projection : ∀ id, Name.projection id ∈ required → id ∈ freeCarriers bound exposed

theorem names_carrier_substitution {bound : List Nat} {required : List Name}
    {exposed : TypeExpr} (covered : NamesCovered bound required exposed)
    (actual : Substitution) :
    nameInstances actual required ⊆ (exposed.instantiate actual).names := by
  rw [names_instantiation]
  intro scope member
  obtain ⟨name, requiredName, named⟩ := List.mem_flatMap.mp member
  cases name with
  | scope id =>
      exact List.mem_flatMap.mpr ⟨.scope id, covered.concrete id requiredName, named⟩
  | full id =>
      have carrier := (List.mem_filter.mp (covered.full id requiredName)).1
      exact List.mem_flatMap.mpr ⟨.full id, full_carrier_is_named carrier, named⟩
  | projection id =>
      have carrier := (List.mem_filter.mp (covered.projection id requiredName)).1
      exact List.mem_flatMap.mpr ⟨.full id, full_carrier_is_named carrier,
        retained_support_is_named (actual id) named⟩

/-! Actual U values and typed value closing; there is no result-validity oracle. -/

inductive Datum where
  | unit
  | view (scope : Nat)
  | dormant (domain result : Ty) (latentNames : List Nat)
  | pair (left right : Datum)
  | saved (field : Datum)
  deriving DecidableEq, Repr

def Datum.type : Datum → Ty
  | .unit => .unit
  | .view scope => .view scope
  | .dormant domain result latentNames =>
      .callable .unrestricted [] domain result latentNames []
  | .pair left right => .pair left.type right.type
  | .saved field => .pair .unit field.type

def Datum.execution : Datum → Value
  | .unit => Scalar 0
  | .view scope => View scope
  | .dormant _ _ _ => .action ⟨[], [], .unrestricted⟩
  | .pair left right => .pair left.execution right.execution
  | .saved field => .pair (Scalar 0) field.execution

theorem datum_execution_supported (value : Datum) :
    value.execution.support = value.type.support := by
  induction value <;> simp_all [Datum.execution, Datum.type, Scalar, View, Value.support,
    Field.support, Closure.support, support, Ty.support]

theorem datum_execution_unrestricted (value : Datum) :
    value.execution.Checked ∧ value.execution.usage = .unrestricted := by
  induction value <;> simp_all [Datum.execution, Scalar, View, Value.Checked, Value.usage,
    Field.usage, Closure.Checked, captureUsage, Permits, Usage.weakens, Usage.contracts, meet]

theorem datum_has_no_authority (value : Datum) : value.execution.owners = [] :=
  contraction_ownerless (datum_execution_unrestricted value).1
    (by rw [(datum_execution_unrestricted value).2]; rfl)

inductive Body where
  | variable (index : Nat)
  | unit
  | pair (left right : Body)
  | saved (field : Body)
  | bind (initializer remainder : Body)
  | choice (left right : Body)
  deriving DecidableEq, Repr

inductive Typed : List TypeExpr → Body → TypeExpr → Prop where
  | variable {context : List TypeExpr} {index : Nat} {type : TypeExpr} :
      context[index]? = some type → Typed context (.variable index) type
  | unit (context : List TypeExpr) : Typed context .unit (.atom .unit)
  | pair {context : List TypeExpr} {left right : Body} {leftType rightType : TypeExpr} :
      Typed context left leftType → Typed context right rightType →
      Typed context (.pair left right) (.product leftType rightType)
  | saved {context : List TypeExpr} {field : Body} {type : TypeExpr} :
      Typed context field type → Typed context (.saved field) (.saved type)
  | bind {context : List TypeExpr} {initializer remainder : Body} {input result : TypeExpr} :
      Typed context initializer input → Typed (input :: context) remainder result →
      Typed context (.bind initializer remainder) result
  | choice {context : List TypeExpr} {left right : Body} {type : TypeExpr} :
      Typed context left type → Typed context right type → Typed context (.choice left right) type

inductive Eval : List Datum → Body → Datum → Prop where
  | variable {environment : List Datum} {index : Nat} {value : Datum} :
      environment[index]? = some value → Eval environment (.variable index) value
  | unit (environment : List Datum) : Eval environment .unit .unit
  | pair {environment : List Datum} {left right : Body} {leftValue rightValue : Datum} :
      Eval environment left leftValue → Eval environment right rightValue →
      Eval environment (.pair left right) (.pair leftValue rightValue)
  | saved {environment : List Datum} {field : Body} {value : Datum} :
      Eval environment field value → Eval environment (.saved field) (.saved value)
  | bind {environment : List Datum} {initializer remainder : Body} {input result : Datum} :
      Eval environment initializer input → Eval (input :: environment) remainder result →
      Eval environment (.bind initializer remainder) result
  | left {environment : List Datum} {left right : Body} {value : Datum} :
      Eval environment left value → Eval environment (.choice left right) value
  | right {environment : List Datum} {left right : Body} {value : Datum} :
      Eval environment right value → Eval environment (.choice left right) value

inductive EnvironmentTyped (actual : Substitution) : List TypeExpr → List Datum → Prop where
  | nil : EnvironmentTyped actual [] []
  | cons {type : TypeExpr} {value : Datum} {context : List TypeExpr} {environment : List Datum} :
      value.type = type.instantiate actual → EnvironmentTyped actual context environment →
      EnvironmentTyped actual (type :: context) (value :: environment)

theorem environment_lookup {actual : Substitution} {context : List TypeExpr}
    {environment : List Datum} (typed : EnvironmentTyped actual context environment)
    {index : Nat} {type : TypeExpr} (lookup : context[index]? = some type) :
    ∃ value, environment[index]? = some value ∧ value.type = type.instantiate actual := by
  induction typed generalizing index with
  | nil => simp at lookup
  | @cons head value context environment equal _ ih =>
      cases index with
      | zero =>
          have same : head = type := by simpa using lookup
          subst head
          exact ⟨value, rfl, equal⟩
      | succ index => exact ih (by simpa using lookup)

theorem typed_value_environment_substitution {actual : Substitution}
    {context : List TypeExpr} {environment : List Datum} {body : Body} {type : TypeExpr}
    (typed : Typed context body type)
    (environmentTyped : EnvironmentTyped actual context environment) :
    ∃ value, Eval environment body value ∧ value.type = type.instantiate actual := by
  induction typed generalizing environment with
  | «variable» lookup =>
      obtain ⟨value, present, equal⟩ := environment_lookup environmentTyped lookup
      exact ⟨value, .variable present, equal⟩
  | unit => exact ⟨.unit, .unit _, rfl⟩
  | pair _ _ leftIH rightIH =>
      obtain ⟨left, leftEval, leftEqual⟩ := leftIH environmentTyped
      obtain ⟨right, rightEval, rightEqual⟩ := rightIH environmentTyped
      exact ⟨.pair left right, .pair leftEval rightEval, by
        simp [Datum.type, TypeExpr.instantiate, leftEqual, rightEqual]⟩
  | saved _ ih =>
      obtain ⟨value, evaluated, equal⟩ := ih environmentTyped
      exact ⟨.saved value, .saved evaluated, by simp [Datum.type, TypeExpr.instantiate, equal]⟩
  | bind _ _ initializerIH remainderIH =>
      obtain ⟨input, inputEval, inputEqual⟩ := initializerIH environmentTyped
      obtain ⟨result, resultEval, resultEqual⟩ :=
        remainderIH (.cons inputEqual environmentTyped)
      exact ⟨result, .bind inputEval resultEval, resultEqual⟩
  | choice _ _ leftIH _ =>
      obtain ⟨value, evaluated, equal⟩ := leftIH environmentTyped
      exact ⟨value, .left evaluated, equal⟩

def environmentSupport (environment : List Datum) : List Nat :=
  environment.flatMap (fun value ↦ value.type.support)

theorem evaluation_support {environment : List Datum} {body : Body} {value : Datum}
    (evaluated : Eval environment body value) :
    value.type.support ⊆ environmentSupport environment := by
  induction evaluated with
  | «variable» lookup =>
      intro scope supported
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? lookup, supported⟩
  | unit => exact List.nil_subset _
  | pair _ _ leftIH rightIH =>
      intro scope supported
      rcases List.mem_append.mp supported with supported | supported
      · exact leftIH supported
      · exact rightIH supported
  | saved _ ih => exact ih
  | bind _ _ initializerIH remainderIH =>
      intro scope supported
      have resident := remainderIH supported
      rcases List.mem_append.mp resident with input | outside
      · exact initializerIH input
      · exact outside
  | left _ ih => exact ih
  | right _ ih => exact ih

theorem substituted_body_is_live {world : World} {actual : Substitution}
    {context : List TypeExpr} {environment : List Datum} {body : Body} {type : TypeExpr}
    (typed : Typed context body type)
    (environmentTyped : EnvironmentTyped actual context environment)
    (live : Live world (environmentSupport environment)) :
    ∃ value, Eval environment body value ∧ value.type = type.instantiate actual ∧
      Live world value.type.support := by
  obtain ⟨value, evaluated, equal⟩ := typed_value_environment_substitution typed environmentTyped
  exact ⟨value, evaluated, equal, live_support_subset live (evaluation_support evaluated)⟩

theorem every_evaluation_preserves_type {actual : Substitution}
    {context : List TypeExpr} {environment : List Datum} {body : Body} {type : TypeExpr}
    (typed : Typed context body type)
    (environmentTyped : EnvironmentTyped actual context environment)
    {value : Datum} (evaluated : Eval environment body value) :
    value.type = type.instantiate actual := by
  induction typed generalizing environment value with
  | «variable» lookup =>
      cases evaluated with
      | «variable» present =>
          obtain ⟨resident, residentLookup, equal⟩ := environment_lookup environmentTyped lookup
          have same : resident = value := Option.some.inj (residentLookup.symm.trans present)
          simpa [same] using equal
  | unit => cases evaluated; rfl
  | pair _ _ leftIH rightIH =>
      cases evaluated with
      | pair leftEval rightEval =>
          simp [Datum.type, TypeExpr.instantiate, leftIH environmentTyped leftEval,
            rightIH environmentTyped rightEval]
  | saved _ ih =>
      cases evaluated with
      | saved fieldEval => simp [Datum.type, TypeExpr.instantiate, ih environmentTyped fieldEval]
  | bind _ _ initializerIH remainderIH =>
      cases evaluated with
      | bind inputEval resultEval =>
          exact remainderIH (.cons (initializerIH environmentTyped inputEval) environmentTyped)
            resultEval
  | choice _ _ leftIH rightIH =>
      cases evaluated with
      | left leftEval => exact leftIH environmentTyped leftEval
      | right rightEval => exact rightIH environmentTyped rightEval

def contextSupport (context : List TypeExpr) : List Support := context.flatMap TypeExpr.support
def contextNames (context : List TypeExpr) : List Name := context.flatMap TypeExpr.names
def environmentNames (environment : List Datum) : List Nat :=
  environment.flatMap (fun value ↦ value.type.names)

theorem environment_support_substitution {actual : Substitution} {context : List TypeExpr}
    {environment : List Datum} (typed : EnvironmentTyped actual context environment) :
    environmentSupport environment = supportInstances actual (contextSupport context) := by
  induction typed with
  | nil => rfl
  | cons equal _ ih =>
      simp only [environmentSupport, contextSupport, List.flatMap_cons, support_instances_append]
      rw [equal, support_instantiation]
      exact congrArg (fun rest ↦ _ ++ rest) ih

theorem environment_names_substitution {actual : Substitution} {context : List TypeExpr}
    {environment : List Datum} (typed : EnvironmentTyped actual context environment) :
    environmentNames environment = nameInstances actual (contextNames context) := by
  induction typed with
  | nil => rfl
  | cons equal _ ih =>
      simp only [environmentNames, contextNames, List.flatMap_cons, name_instances_append]
      rw [equal, names_instantiation]
      exact congrArg (fun rest ↦ _ ++ rest) ih

theorem support_instances_monotone {small large : List Support} (subset : small ⊆ large)
    (actual : Substitution) : supportInstances actual small ⊆ supportInstances actual large := by
  intro scope member
  obtain ⟨atom, retained, supported⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨atom, subset retained, supported⟩

theorem captured_names_are_exposed {actual : Substitution} {context : List TypeExpr}
    {environment : List Datum} {bound : List Nat} {exposed : TypeExpr}
    (typed : EnvironmentTyped actual context environment)
    (covered : NamesCovered bound (contextNames context) exposed) :
    environmentNames environment ⊆ (exposed.instantiate actual).names := by
  rw [environment_names_substitution typed]
  exact names_carrier_substitution covered actual

theorem captured_named_scope_cannot_exit {world : World} {actual : Substitution}
    {context : List TypeExpr} {environment : List Datum} {bound : List Nat}
    {exposed : TypeExpr} {scope : Nat} {held : List Nat}
    (typed : EnvironmentTyped actual context environment)
    (covered : NamesCovered bound (contextNames context) exposed)
    (named : scope ∈ environmentNames environment) :
    ¬ ExitAllowed world scope (exposed.instantiate actual) held := by
  intro escaped
  exact escaped.2.1 (captured_names_are_exposed typed covered named)

/-- Exact inferred rho is valid because every actual field was checked at creation. -/
theorem creation_validates_inferred_support {world : World} {actual : Substitution}
    {context : List TypeExpr} {captures : List Datum}
    (typed : EnvironmentTyped actual context captures)
    (fieldsValid : Live world (environmentSupport captures)) :
    Live world (supportInstances actual (contextSupport context)) := by
  rw [← environment_support_substitution typed]
  exact fieldsValid

/-- Stored rho is checked in the entry world; the creation world is not copied. -/
theorem capture_entry {world : World} {actual : Substitution} {context : List TypeExpr}
    {captures : List Datum} {rho : List Support} {domain result : TypeExpr} {body : Body}
    {argument : Datum} (stored : EnvironmentTyped actual context captures)
    (bodyTyped : Typed (domain :: context) body result) (covers : contextSupport context ⊆ rho)
    (current : Live world (supportInstances actual rho))
    (argumentTyped : argument.type = domain.instantiate actual)
    (argumentValid : Live world argument.type.support) :
    ∃ value, Eval (argument :: captures) body value ∧
      value.type = result.instantiate actual ∧ Live world value.type.support := by
  have fieldsValid : Live world (environmentSupport captures) := by
    rw [environment_support_substitution stored]
    exact live_support_subset current (support_instances_monotone covers actual)
  apply substituted_body_is_live bodyTyped (.cons argumentTyped stored)
  exact (live_append world _ _).mpr ⟨argumentValid, fieldsValid⟩

theorem identity_entry_preserves_outside_authority {world : World} {actual : Substitution}
    {context : List TypeExpr} {captures : List Datum} {rho : List Support}
    {domain result : TypeExpr} {body : Body} {argument : Datum} {outside : List Value}
    (stored : EnvironmentTyped actual context captures)
    (bodyTyped : Typed (domain :: context) body result) (covers : contextSupport context ⊆ rho)
    (current : Live world (supportInstances actual rho))
    (argumentTyped : argument.type = domain.instantiate actual)
    (argumentValid : Live world argument.type.support) (framed : Valid ⟨world, outside⟩) :
    ∃ value, Eval (argument :: captures) body value ∧
      value.type = result.instantiate actual ∧ Valid ⟨world, value.execution :: outside⟩ ∧
      rootOwners (value.execution :: outside) = rootOwners outside := by
  obtain ⟨value, evaluated, equal, valid⟩ :=
    capture_entry stored bodyTyped covers current argumentTyped argumentValid
  refine ⟨value, evaluated, equal, ⟨?_, ?_⟩, ?_⟩
  · apply (live_append world _ _).mpr
    exact ⟨by simpa [datum_execution_supported] using valid, framed.1⟩
  · simpa [rootOwners, datum_has_no_authority] using framed.2
  · simp [rootOwners, datum_has_no_authority]

theorem formed_capture_entry {world : World} {actual : Substitution}
    {context : List TypeExpr} {captures : List Datum} {rho : List Support}
    {domain result : TypeExpr} {body : Body} {argument : Datum} {bound : List Nat}
    (stored : EnvironmentTyped actual context captures)
    (bodyTyped : Typed (domain :: context) body result) (covers : contextSupport context ⊆ rho)
    (names : NamesCovered bound (contextNames context) (.arrow rho domain result []))
    (current : Live world (supportInstances actual rho))
    (argumentTyped : argument.type = domain.instantiate actual)
    (argumentValid : Live world argument.type.support) :
    ∃ value, Eval (argument :: captures) body value ∧
      value.type = result.instantiate actual ∧ Live world value.type.support ∧
      environmentNames captures ⊆
        ((TypeExpr.arrow rho domain result []).instantiate actual).names := by
  obtain ⟨value, evaluated, equal, live⟩ :=
    capture_entry stored bodyTyped covers current argumentTyped argumentValid
  exact ⟨value, evaluated, equal, live, captured_names_are_exposed stored names⟩

/-- A-free settlement is reached by explicit U weakening, not by erasing a live field. -/
theorem discard_generic_answer_then_settle {world : World} {scope : Nat} {outside : List Value}
    (answer : Datum) (live : Live world [scope]) (stable : Stable (rootSupport outside) scope) :
    Run ⟨world, answer.execution :: OrdinaryContinuationControl.Template scope :: outside⟩
      (.structural :: OrdinaryContinuationControl.settlementEvents scope)
      ⟨update world scope .closed, Scalar 0 :: Scalar 10 :: outside⟩ := by
  apply Run.cons (Step.drop _ answer.execution _ (datum_execution_unrestricted answer).1
    (by rw [(datum_execution_unrestricted answer).2]; rfl))
  exact OrdinaryContinuationControl.template_settlement live stable

def actualUsage : Ty → Usage
  | .authority _ => .linear
  | .unit | .view _ => .unrestricted
  | .pair left right => meet (actualUsage left) (actualUsage right)
  | .callable permission _ _ _ _ _ => permission

theorem admitted_actual_is_unrestricted (value : Datum) :
    actualUsage value.type = .unrestricted := by
  induction value <;> simp_all [Datum.type, actualUsage, meet]

theorem linear_actual_cannot_enter_type_formal (scope : Nat) :
    ¬ ∃ value : Datum, value.type = .authority scope := by
  rintro ⟨value, equal⟩
  have unrestricted := admitted_actual_is_unrestricted value
  rw [equal] at unrestricted
  cases unrestricted

theorem affine_actual_cannot_enter_type_formal (scope : Nat) :
    ¬ ∃ value : Datum,
      value.type = .callable .affine [scope] .unit .unit [] [] := by
  rintro ⟨value, equal⟩
  have unrestricted := admitted_actual_is_unrestricted value
  rw [equal] at unrestricted
  cases unrestricted

/-! Positive and contrary instances distinguish support from lexical Names. -/

def keep : TypeExpr := .arrow [.parameter 0] (.atom .unit) (.parameter 0) []
def projectionOnly : TypeExpr := .arrow [.parameter 0] (.atom .unit) (.atom .unit) []
def dormantType (scope : Nat) : Ty := .callable .unrestricted [] (.view scope) .unit [] []
def dormantActual (scope : Nat) : Substitution := fun _ ↦ dormantType scope

theorem keep_carries_the_same_free_parameter : NamesCovered [] [.full 0] keep := by
  constructor
  · intro id absent
    simp at absent
  · intro id member
    have equal : id = 0 := by simpa using member
    subst id
    simp [freeCarriers, keep, TypeExpr.carriers]
  · intro id absent
    simp at absent

theorem projection_only_is_not_a_full_carrier : ¬ NamesCovered [] [.full 0] projectionOnly := by
  intro covered
  have impossible := covered.full 0 (by simp)
  simp [freeCarriers, projectionOnly, TypeExpr.carriers] at impossible

theorem locally_bound_result_does_not_cover_free_capture :
    ¬ NamesCovered [0] [.full 0] keep := by
  intro covered
  exact bound_parameter_is_not_a_free_carrier (by simp) (covered.full 0 (by simp))

theorem dormant_names_survive_full_type_substitution (scope : Nat) :
    (dormantType scope).support = [] ∧ scope ∈ (dormantType scope).names ∧
      scope ∈ (keep.instantiate (dormantActual scope)).names ∧
      (projectionOnly.instantiate (dormantActual scope)).names = [] := by
  simp [dormantType, keep, projectionOnly, TypeExpr.instantiate, supportInstances,
    Support.instantiate, dormantActual, Ty.support, Ty.names]

theorem aggregate_dormant_names_survive (scope : Nat) :
    let actual : Substitution := fun _ ↦ .pair .unit (dormantType scope)
    (actual 0).support = [] ∧ scope ∈ (keep.instantiate actual).names ∧
      scope ∈ ((TypeExpr.saved (.parameter 0)).instantiate actual).names := by
  simp [dormantType, keep, TypeExpr.instantiate, supportInstances,
    Support.instantiate, Ty.support, Ty.names]

theorem saved_environment_is_a_full_carrier :
    NamesCovered [] [.full 0]
      (.arrow [.parameter 0] (.saved (.parameter 0)) (.atom .unit) []) := by
  constructor
  · intro id absent
    simp at absent
  · intro id member
    have equal : id = 0 := by simpa using member
    subst id
    simp [freeCarriers, TypeExpr.carriers]
  · intro id absent
    simp at absent

theorem symbolic_support_erasure_rejected :
    ¬ contextSupport [.parameter 0] ⊆ [] := by decide

theorem ambient_value_is_not_a_captured_field :
    ¬ Typed [.atom .unit] (.variable 1) (.parameter 0) := by
  intro typed
  cases typed with
  | «variable» lookup => simp at lookup

def returnCapture : Body := .variable 1

theorem generic_capture_body_typed :
    Typed [.atom .unit, .parameter 0] returnCapture (.parameter 0) :=
  .variable rfl

theorem any_actual_capture_is_returned {world : World} (value : Datum)
    (valid : Live world value.type.support) :
    Eval [.unit, value] returnCapture value ∧
      ∃ output, Eval [.unit, value] returnCapture output ∧
        output.type = value.type ∧ Live world output.type.support := by
  refine ⟨.variable rfl, ?_⟩
  apply capture_entry (actual := fun _ ↦ value.type) (rho := [.parameter 0])
    (domain := .atom .unit) (result := .parameter 0)
    (.cons rfl .nil) generic_capture_body_typed
  · exact List.Subset.refl _
  · simpa [supportInstances, Support.instantiate] using valid
  · rfl
  · intro scope absent
    simp [Datum.type, Ty.support] at absent

theorem formed_keep_entry {world : World} (value : Datum)
    (valid : Live world value.type.support) :
    ∃ output, Eval [.unit, value] returnCapture output ∧ output.type = value.type ∧
      Live world output.type.support ∧
      environmentNames [value] ⊆ (keep.instantiate (fun _ ↦ value.type)).names := by
  apply formed_capture_entry (actual := fun _ ↦ value.type) (rho := [.parameter 0])
    (domain := .atom .unit) (result := .parameter 0)
    (.cons rfl .nil) generic_capture_body_typed (List.Subset.refl _)
    keep_carries_the_same_free_parameter
  · simpa [supportInstances, Support.instantiate] using valid
  · rfl
  · intro scope absent
    simp [Datum.type, Ty.support] at absent

theorem both_alternative_entries_retain_type (actual : Substitution) (value : Datum)
    (typed : value.type = actual 0) :
    Eval [.unit, value] (.choice returnCapture returnCapture) value ∧
      value.type = (TypeExpr.parameter 0).instantiate actual := by
  exact ⟨.right (.variable rfl), typed⟩

theorem let_and_product_substitution (value : Datum) :
    ∃ result, Eval [value]
      (.bind (.saved (.variable 0)) (.pair (.variable 0) (.variable 1))) result ∧
      result.type = .pair (.pair .unit value.type) value.type := by
  have typed : Typed [.parameter 0]
      (.bind (.saved (.variable 0)) (.pair (.variable 0) (.variable 1)))
      (.product (.saved (.parameter 0)) (.parameter 0)) :=
    .bind (.saved (.variable rfl)) (.pair (.variable rfl) (.variable rfl))
  exact typed_value_environment_substitution (actual := fun _ ↦ value.type) typed
    (.cons rfl .nil)

theorem unsupported_stale_view_capture_refused (world : World) (scope : Nat) :
    ¬ Live (update world scope .closed)
      (supportInstances (fun _ ↦ (Datum.view scope).type) [.parameter 0]) := by
  simpa [supportInstances, Support.instantiate, Datum.type, Ty.support] using
    stale_safe_value_unusable world scope

#print axioms support_instantiation
#print axioms names_instantiation
#print axioms names_carrier_substitution
#print axioms typed_value_environment_substitution
#print axioms every_evaluation_preserves_type
#print axioms environment_support_substitution
#print axioms captured_names_are_exposed
#print axioms captured_named_scope_cannot_exit
#print axioms creation_validates_inferred_support
#print axioms capture_entry
#print axioms identity_entry_preserves_outside_authority
#print axioms formed_capture_entry
#print axioms discard_generic_answer_then_settle
#print axioms linear_actual_cannot_enter_type_formal
#print axioms affine_actual_cannot_enter_type_formal
#print axioms dormant_names_survive_full_type_substitution
#print axioms aggregate_dormant_names_survive
#print axioms any_actual_capture_is_returned
#print axioms formed_keep_entry
#print axioms let_and_product_substitution

end GenericCaptureSubstitution

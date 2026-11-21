import GenericCaptureSubstitution

/-!
Normal-return application of fixed-U lexical closures and one concrete Scope-changing body.
Each operand has a kernel-step prefix and an explicit typed return form. Application supplies
the frames and keeps the evaluated callee in the argument frame. The fixed-U body uses actual
argument and capture substitution. The changing body consumes a Scope authority and
returns a view of a different Scope. Native steps retain the existing ideal contracts.
-/

namespace OrdinaryApplicationFrame

open QualifiedCapture QualifiedCaptureExecution GenericCaptureSubstitution

private def withFrame (state : Config) (frame : List Value) : Config :=
  ⟨state.world, state.roots ++ frame⟩

private theorem release_result_apart {before after : Config} {scope : Nat}
    (step : Step before (.release scope) after) : Stable (rootSupport after.roots) scope := by
  cases step with
  | release _ _ _ _ stable => exact stable

inductive Operand (α : Type) where
  | value (value : α)
  | step (event : Event) (next : Operand α)

def Operand.events {α : Type} : Operand α → List Event
  | .value _ => []
  | .step event next => event :: next.events

def Operand.returned {α : Type} : Operand α → α
  | .value datum => datum
  | .step _ next => next.returned

/-- Evaluation keeps the typed result. The projection accounts only for kernel roots. -/
inductive Operand.Eval {α : Type} (root : α → Value) (frame : List Value) :
    Operand α → Config → World → α → Prop where
  | value (world : World) (value : α) :
      Eval root frame (.value value) ⟨world, [root value]⟩ world value
  | step {before middle : Config} {after : World} {event : Event}
      {next : Operand α} {value : α} :
      Step before event middle →
      Step (withFrame before frame) event (withFrame middle frame) →
      Eval root frame next middle after value →
      Eval root frame (.step event next) before after value

theorem operand_returns_written_value {α : Type} {root : α → Value} {frame : List Value}
    {operand : Operand α} {before : Config} {after : World} {value : α}
    (evaluated : Operand.Eval root frame operand before after value) :
    value = operand.returned := by
  induction evaluated with
  | value => rfl
  | step _ _ _ ih => exact ih

theorem operand_executes {α : Type} {root : α → Value} {frame : List Value}
    {operand : Operand α} {before : Config} {after : World} {value : α}
    (evaluated : Operand.Eval root frame operand before after value) :
    Run (withFrame before frame) operand.events ⟨after, root value :: frame⟩ := by
  induction evaluated with
  | value => exact .nil _
  | step _ framed _ ih => exact .cons framed ih

theorem operand_cannot_release {α : Type} {root : α → Value} {frame : List Value}
    {operand : Operand α} {before : Config} {after : World} {value : α} {scope : Nat}
    (evaluated : Operand.Eval root frame operand before after value)
    (retained : scope ∈ rootSupport frame) : .release scope ∉ operand.events := by
  induction evaluated with
  | value => simp [Operand.events]
  | step _ framed _ ih =>
      intro member
      rcases List.mem_cons.mp member with rfl | later
      · apply release_result_apart framed
        exact List.mem_flatMap.mpr (by
          obtain ⟨value, inFrame, supported⟩ := List.mem_flatMap.mp retained
          exact ⟨value, List.mem_append_right _ inFrame, supported⟩)
      · exact ih later

structure FixedClosure where
  actual : Substitution
  context : List TypeExpr
  domain : TypeExpr
  result : TypeExpr
  body : Body
  captures : List Datum
  stored : EnvironmentTyped actual context captures
  typed : Typed (domain :: context) body result
  names : NamesCovered [] (contextNames context)
    (.arrow (contextSupport context) domain result [])

/-- The held root represents the actual captures as a product in the execution kernel. -/
def captureRoot : List Datum → Value
  | [] => Scalar 0
  | value :: rest => .pair value.execution (captureRoot rest)

theorem capture_root_support (captures : List Datum) :
    (captureRoot captures).support = environmentSupport captures := by
  induction captures with
  | nil => rfl
  | cons value rest ih =>
      simp [captureRoot, Value.support, environmentSupport, datum_execution_supported,
        ih]

inductive Callee where
  | fixed (closure : FixedClosure)
  | close (scopeActual : Nat → Nat)

def Callee.root : Callee → Value
  | .fixed closure => captureRoot closure.captures
  | .close _ => Scalar 0

def Callee.result : Callee → Ty
  | .fixed closure => closure.result.instantiate closure.actual
  | .close scopeActual => .view (scopeActual 1)

def Callee.chi : Callee → Chi
  | .fixed _ => ⟨[], []⟩
  | .close scopeActual => (⟨[⟨0, .live, .closed⟩], [(0, 1)]⟩ : Chi).rename scopeActual

inductive Argument where
  | fixed (value : Datum)
  | authorityView (owner viewed : Nat)

def Argument.root : Argument → Value
  | .fixed value => value.execution
  | .authorityView owner viewed => .pair (Authority owner) (View viewed)

/-- Body entry uses the argument value and the environment of the selected callable. -/
inductive Enter (outside : List Value) : Callee → World → Argument → World → Datum → Prop where
  | fixed {closure : FixedClosure} {world : World} {argument result : Datum} :
      argument.type = closure.domain.instantiate closure.actual →
      Eval (argument :: closure.captures) closure.body result →
      Enter outside (.fixed closure) world (.fixed argument) world result
  | close {actual : Nat → Nat} {world after : World} :
      Step ⟨world, Authority (actual 0) :: View (actual 1) :: outside⟩ (.release (actual 0))
        ⟨after, Scalar 0 :: View (actual 1) :: outside⟩ →
      Enter outside (.close actual) world (.authorityView (actual 0) (actual 1))
        after (.view (actual 1))

private theorem fixed_inputs_live {outside : List Value} {closure : FixedClosure}
    {argument : Datum} {world : World}
    (valid : Valid ⟨world, argument.execution :: (Callee.fixed closure).root :: outside⟩) :
    Live world (environmentSupport (argument :: closure.captures)) ∧
      Live world (rootSupport outside) := by
  have live := valid.1
  change Live world (argument.execution.support ++
    ((captureRoot closure.captures).support ++ rootSupport outside)) at live
  rw [datum_execution_supported, capture_root_support, ← List.append_assoc] at live
  exact (live_append _ _ _).mp live

theorem fixed_entry {outside : List Value} {closure : FixedClosure} {argument : Datum}
    {world : World}
    (valid : Valid ⟨world, argument.execution :: (Callee.fixed closure).root :: outside⟩)
    (argumentTyped : argument.type = closure.domain.instantiate closure.actual) :
    ∃ result, Enter outside (.fixed closure) world (.fixed argument) world result := by
  have live := (fixed_inputs_live valid).1
  have ⟨argumentLive, captured⟩ := (live_append world argument.type.support
    (environmentSupport closure.captures)).mp live
  obtain ⟨result, evaluated, _, _, _⟩ := formed_capture_entry closure.stored closure.typed
    (by intro _ member; exact member) closure.names
    (creation_validates_inferred_support closure.stored captured) argumentTyped argumentLive
  exact ⟨result, .fixed argumentTyped evaluated⟩

theorem entry_preserves_frame {outside : List Value} {callee : Callee} {world after : World}
    {argument : Argument} {result : Datum}
    (entered : Enter outside callee world argument after result)
    (valid : Valid ⟨world, argument.root :: callee.root :: outside⟩) :
    result.type = callee.result ∧ Valid ⟨after, result.execution :: outside⟩ ∧
      callee.chi.Coherent ∧ EstablishesPhases callee.chi world after := by
  cases entered with
  | fixed argumentTyped evaluated =>
      rename_i closure argument
      have ⟨inputsLive, outsideLive⟩ := fixed_inputs_live valid
      have resultLive := live_support_subset inputsLive (evaluation_support evaluated)
      have outsideOwners : (rootOwners outside).Nodup :=
        (List.nodup_append.mp (List.nodup_append.mp valid.2).2.1).2.1
      refine ⟨every_evaluation_preserves_type closure.typed (.cons argumentTyped closure.stored)
        evaluated, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact (live_append _ _ _).mpr ⟨by simpa [datum_execution_supported] using resultLive,
          outsideLive⟩
      · simpa [rootOwners, datum_has_no_authority] using outsideOwners
      · simp [Callee.chi, Chi.Coherent]
      · simp [Callee.chi, EstablishesPhases]
  | @close actual world after released =>
      have bodyValid : Valid ⟨world, Authority (actual 0) :: View (actual 1) :: outside⟩ := by
        simpa [Valid, Argument.root, Callee.root, rootSupport, rootOwners, Value.support,
          Value.owners, Scalar, Field.support, Field.owners, List.append_assoc] using valid
      have afterRelease := step_preserves_valid released bodyValid
      have apart : actual 0 ≠ actual 1 := by
        intro same
        apply release_result_apart released
        simp [rootSupport, Scalar, View, Value.support, Field.support, same]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · have dropped := step_preserves_valid
          (Step.drop after (Scalar 0) (View (actual 1) :: outside) trivial rfl) afterRelease
        exact dropped
      · simp [Callee.chi, Chi.rename, Chi.Coherent, apart]
      · simpa [Callee.chi, Chi.rename, EstablishesPhases, eventPhaseChi] using
          step_establishes_phase_chi released

/-- Evaluate the callee first, then fix it in the argument frame until beta entry. -/
inductive Application (outside : List Value) :
    Config → Operand Callee → Operand Argument → World → World → Datum → Prop where
  | apply {world calleeWorld entryWorld after : World} {calleeInputs argumentInputs : List Value}
      {operator : Operand Callee} {operand : Operand Argument}
      {callee : Callee} {argument : Argument} {result : Datum} :
      Operand.Eval Callee.root (argumentInputs ++ outside) operator ⟨world, calleeInputs⟩
        calleeWorld callee →
      Operand.Eval Argument.root (callee.root :: outside) operand ⟨calleeWorld, argumentInputs⟩
        entryWorld argument →
      Enter outside callee entryWorld argument after result →
      Application outside ⟨world, calleeInputs ++ (argumentInputs ++ outside)⟩ operator operand
        entryWorld after result

theorem application_preserves_frame {outside : List Value} {before : Config}
    {operator : Operand Callee} {operand : Operand Argument} {entryWorld after : World}
    {result : Datum} (application : Application outside before operator operand entryWorld
      after result) (valid : Valid before) :
    result.type = operator.returned.result ∧ Valid ⟨after, result.execution :: outside⟩ ∧
      operator.returned.chi.Coherent ∧
      EstablishesPhases operator.returned.chi entryWorld after := by
  cases application with
  | @apply world calleeWorld _ _ calleeInputs argumentInputs _ _ callee _ _
      operatorEval argumentEval entered =>
      have calleeValid := run_preserves_valid (operand_executes operatorEval) valid
      have permute : List.Perm (callee.root :: (argumentInputs ++ outside))
          (argumentInputs ++ callee.root :: outside) := List.perm_middle.symm
      have argumentReady := step_preserves_valid (Step.reorder calleeWorld _ _ permute) calleeValid
      have entryValid := run_preserves_valid (operand_executes argumentEval) argumentReady
      rw [← operand_returns_written_value operatorEval]
      exact entry_preserves_frame entered entryValid

theorem held_callee_blocks_argument_close {outside : List Value} {before : Config}
    {operator : Operand Callee} {operand : Operand Argument} {entryWorld after : World}
    {result : Datum} {scope : Nat}
    (application : Application outside before operator operand entryWorld after result)
    (held : scope ∈ operator.returned.root.support) :
    .release scope ∉ operand.events := by
  cases application with
  | apply operatorEval argumentEval _ =>
      rw [← operand_returns_written_value operatorEval] at held
      exact operand_cannot_release argumentEval (List.mem_flatMap.mpr ⟨_, by simp, held⟩)

private def viewCallback (scope : Nat) : FixedClosure where
  actual := fun _ ↦ .unit
  context := [.atom (.view scope)]
  domain := .atom .unit
  result := .atom (.view scope)
  body := .variable 1
  captures := [.view scope]
  stored := .cons rfl .nil
  typed := .variable rfl
  names := by
    constructor <;> simp [contextNames, TypeExpr.names, Ty.names, contextSupport,
      TypeExpr.support, Ty.support, Support.name]

/-- The kernel's erasure of dormant code does not permit changing its latent names. -/
theorem dormant_operand_cannot_change_latent_names {world : World} {frame : List Value}
    {names other : List Nat} (different : names ≠ other) :
    ¬ Operand.Eval Argument.root frame (.value (.fixed (.dormant .unit .unit names)))
      ⟨world, [(Argument.fixed (.dormant .unit .unit names)).root]⟩
      world (.fixed (.dormant .unit .unit other)) := by
  intro evaluated
  have equal : other = names := by
    simpa [Operand.returned] using operand_returns_written_value evaluated
  exact different equal.symm

/-- The attempted argument release has no derivation with the actual callee held. -/
theorem view_callback_rejects_same_scope_close {world after : World} {scope : Nat}
    {outside : List Value} :
    ¬ Operand.Eval Argument.root ((Callee.fixed (viewCallback scope)).root :: outside)
      (.step (.release scope) (.value (.fixed .unit))) ⟨world, [Authority scope]⟩
      after (.fixed .unit) := by
  intro evaluated
  exact operand_cannot_release evaluated
    (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, by
      simp [Callee.root, capture_root_support, viewCallback, environmentSupport,
        Datum.type, Ty.support]⟩) List.mem_cons_self

/-- A distinct Scope can close in the argument after an unused unrestricted view is weakened. -/
theorem view_callback_allows_apart_argument_close {world : World} {kept retired : Nat}
    {outside : List Value} (live : Live world [retired]) (apart : retired ≠ kept)
    (outsideApart : Stable (rootSupport outside) retired)
    (valid : Valid ⟨world, (Callee.fixed (viewCallback kept)).root :: View retired ::
      Authority retired :: outside⟩) :
    Application outside
        ⟨world, (Callee.fixed (viewCallback kept)).root :: View retired :: Authority retired ::
          outside⟩
        (.value (.fixed (viewCallback kept)))
        (.step .structural (.step (.release retired) (.value (.fixed .unit))))
        (update world retired .closed) (update world retired .closed) (.view kept) ∧
      Valid ⟨update world retired .closed, View kept :: outside⟩ := by
  let callee := Callee.fixed (viewCallback kept)
  have stable : Stable (rootSupport (callee.root :: outside)) retired := by
    simpa [Stable, rootSupport, Callee.root, callee, capture_root_support, viewCallback,
      environmentSupport, Datum.type, Ty.support] using And.intro apart outsideApart
  have argument : Operand.Eval Argument.root (callee.root :: outside)
      (.step .structural (.step (.release retired) (.value (.fixed .unit))))
      ⟨world, [View retired, Authority retired]⟩ (update world retired .closed) (.fixed .unit) := by
    exact .step
      (.drop world (View retired) [Authority retired] trivial rfl)
      (.drop world (View retired) (Authority retired :: callee.root :: outside) trivial rfl)
      (.step (.release world retired [] live (by simp [Stable, rootSupport]))
        (.release world retired (callee.root :: outside) live stable) (.value _ _))
  have call := Application.apply (.value world callee) argument
    (.fixed (closure := viewCallback kept) (argument := .unit) (result := .view kept)
      rfl (.variable rfl))
  exact ⟨call, (application_preserves_frame call valid).2.1⟩

/-- Once the call returns, its unused result may be weakened before closing that Scope. -/
theorem view_callback_allows_close_after_return {world : World} {scope : Nat}
    {outside : List Value} (live : Live world [scope])
    (outsideApart : Stable (rootSupport outside) scope)
    (valid : Valid ⟨world, (Callee.fixed (viewCallback scope)).root :: Scalar 0 ::
      Authority scope :: outside⟩) :
    Application (Authority scope :: outside)
        ⟨world, (Callee.fixed (viewCallback scope)).root :: Scalar 0 :: Authority scope :: outside⟩
        (.value (.fixed (viewCallback scope))) (.value (.fixed .unit)) world world (.view scope) ∧
      Run ⟨world, View scope :: Authority scope :: outside⟩ [.structural, .release scope]
        ⟨update world scope .closed, Scalar 0 :: outside⟩ ∧
      Valid ⟨update world scope .closed, Scalar 0 :: outside⟩ := by
  have call := Application.apply (outside := Authority scope :: outside)
    (.value world (.fixed (viewCallback scope))) (.value world (.fixed .unit))
    (.fixed (closure := viewCallback scope) (argument := .unit) (result := .view scope)
      rfl (.variable rfl))
  have follow : Run ⟨world, View scope :: Authority scope :: outside⟩
      [.structural, .release scope] ⟨update world scope .closed, Scalar 0 :: outside⟩ :=
    .cons (.drop world (View scope) (Authority scope :: outside) trivial rfl)
      (.cons (.release world scope outside live outsideApart) (.nil _))
  exact ⟨call, follow, run_preserves_valid follow (application_preserves_frame call valid).2.1⟩

/-- Closing in the body consumes the supplied owner and returns the apart view. -/
theorem close_body_can_return_apart_view {world : World} {actual : Nat → Nat}
    {outside : List Value} (live : Live world [actual 0]) (apart : actual 0 ≠ actual 1)
    (outsideApart : Stable (rootSupport outside) (actual 0))
    (valid : Valid ⟨world, Scalar 0 :: .pair (Authority (actual 0)) (View (actual 1)) :: outside⟩) :
    Application outside
        ⟨world, Scalar 0 :: .pair (Authority (actual 0)) (View (actual 1)) :: outside⟩
        (.value (.close actual)) (.value (.authorityView (actual 0) (actual 1)))
        world (update world (actual 0) .closed) (.view (actual 1)) ∧
      Valid ⟨update world (actual 0) .closed, View (actual 1) :: outside⟩ := by
  have stable : Stable (rootSupport (View (actual 1) :: outside)) (actual 0) := by
    intro member
    have split : actual 0 = actual 1 ∨ actual 0 ∈ rootSupport outside := by
      simpa [rootSupport, View, Value.support, Field.support] using member
    exact split.elim apart outsideApart
  have call := Application.apply (.value world (.close actual))
    (.value world (.authorityView (actual 0) (actual 1)))
    (.close (.release world (actual 0) (View (actual 1) :: outside) live stable))
  exact ⟨call, (application_preserves_frame call valid).2.1⟩

theorem close_body_rejects_aliased_scopes {world after : World} {actual : Nat → Nat}
    {outside : List Value} (alias : actual 0 = actual 1) :
    ¬ Enter outside (.close actual) world (.authorityView (actual 0) (actual 1))
      after (.view (actual 1)) := by
  intro entered
  cases entered with
  | close released =>
      apply release_result_apart released
      simp [rootSupport, Scalar, View, Value.support, Field.support, alias]

end OrdinaryApplicationFrame

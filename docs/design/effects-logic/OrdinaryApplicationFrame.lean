import GenericCaptureSubstitution

/-!
Normal-return application of fixed-U lexical closures and one concrete Scope-changing body.
The operand computations are kernel traces on their own roots. Application supplies their
frames and keeps the evaluated callee in the argument frame. The fixed-U body uses actual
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

/-- Each step acts on local roots. A release must also pass the kernel's frame check. -/
inductive FramedRun (frame : List Value) : Config → List Event → Config → Prop where
  | nil (state : Config) : FramedRun frame state [] state
  | cons {before middle after : Config} {event : Event} {events : List Event} :
      Step before event middle →
      Step (withFrame before frame) event (withFrame middle frame) →
      FramedRun frame middle events after →
      FramedRun frame before (event :: events) after

theorem framed_run_executes {frame : List Value} {before after : Config} {events : List Event}
    (run : FramedRun frame before events after) :
    Run (withFrame before frame) events (withFrame after frame) := by
  induction run with
  | nil => exact .nil _
  | cons _ framed _ ih => exact .cons framed ih

theorem framed_run_cannot_release {frame : List Value} {before after : Config}
    {events : List Event} {scope : Nat} (run : FramedRun frame before events after)
    (retained : scope ∈ rootSupport frame) : .release scope ∉ events := by
  induction run with
  | nil => simp
  | cons _ framed _ ih =>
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

/-- Body entry uses the argument value and the environment of the selected callable. -/
inductive Enter (outside : List Value) : Callee → World → Value → World → Datum → Prop where
  | fixed {closure : FixedClosure} {world : World} {argument result : Datum} :
      argument.type = closure.domain.instantiate closure.actual →
      Eval (argument :: closure.captures) closure.body result →
      Enter outside (.fixed closure) world argument.execution world result
  | close {actual : Nat → Nat} {world after : World} :
      Step ⟨world, Authority (actual 0) :: View (actual 1) :: outside⟩ (.release (actual 0))
        ⟨after, Scalar 0 :: View (actual 1) :: outside⟩ →
      Enter outside (.close actual) world (.pair (Authority (actual 0)) (View (actual 1)))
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
    ∃ result, Enter outside (.fixed closure) world argument.execution world result := by
  have live := (fixed_inputs_live valid).1
  have ⟨argumentLive, captured⟩ := (live_append world argument.type.support
    (environmentSupport closure.captures)).mp live
  obtain ⟨result, evaluated, _, _, _⟩ := formed_capture_entry closure.stored closure.typed
    (by intro _ member; exact member) closure.names
    (creation_validates_inferred_support closure.stored captured) argumentTyped argumentLive
  exact ⟨result, .fixed argumentTyped evaluated⟩

theorem entry_preserves_frame {outside : List Value} {callee : Callee} {world after : World}
    {argument : Value} {result : Datum} (entered : Enter outside callee world argument after result)
    (valid : Valid ⟨world, argument :: callee.root :: outside⟩) :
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
        simpa [Valid, Callee.root, rootSupport, rootOwners, Value.support, Value.owners,
          Scalar, Field.support, Field.owners, List.append_assoc] using valid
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
    Config → Callee → List Event → List Event → World → World → Datum → Prop where
  | apply {world calleeWorld entryWorld after : World} {calleeInputs argumentInputs : List Value}
      {callee : Callee} {argument : Value} {result : Datum}
      {calleeEvents argumentEvents : List Event} :
      FramedRun (argumentInputs ++ outside) ⟨world, calleeInputs⟩ calleeEvents
        ⟨calleeWorld, [callee.root]⟩ →
      FramedRun (callee.root :: outside) ⟨calleeWorld, argumentInputs⟩ argumentEvents
        ⟨entryWorld, [argument]⟩ →
      Enter outside callee entryWorld argument after result →
      Application outside ⟨world, calleeInputs ++ (argumentInputs ++ outside)⟩ callee
        calleeEvents argumentEvents entryWorld after result

theorem application_preserves_frame {outside : List Value} {before : Config}
    {callee : Callee} {calleeEvents argumentEvents : List Event} {entryWorld after : World}
    {result : Datum}
    (application : Application outside before callee calleeEvents argumentEvents
      entryWorld after result) (valid : Valid before) :
    result.type = callee.result ∧ Valid ⟨after, result.execution :: outside⟩ ∧
      callee.chi.Coherent ∧
      EstablishesPhases callee.chi entryWorld after := by
  cases application with
  | @apply world calleeWorld _ _ calleeInputs argumentInputs _ _ _ _ _
      operator evaluated entered =>
      have calleeValid := run_preserves_valid (framed_run_executes operator) valid
      have permute : List.Perm (callee.root :: (argumentInputs ++ outside))
          (argumentInputs ++ callee.root :: outside) := List.perm_middle.symm
      have argumentReady := step_preserves_valid (Step.reorder calleeWorld _ _ permute) calleeValid
      have entryValid := run_preserves_valid (framed_run_executes evaluated) argumentReady
      exact entry_preserves_frame entered entryValid

theorem held_callee_blocks_argument_close {outside : List Value} {before : Config}
    {callee : Callee} {calleeEvents argumentEvents : List Event} {entryWorld after : World}
    {result : Datum}
    {scope : Nat} (application : Application outside before callee calleeEvents argumentEvents
      entryWorld after result) (held : scope ∈ callee.root.support) :
    .release scope ∉ argumentEvents := by
  cases application with
  | apply _ argument _ =>
      exact framed_run_cannot_release argument (by
        exact List.mem_flatMap.mpr ⟨callee.root, by simp, held⟩)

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

/-- The attempted argument release has no derivation with the actual callee held. -/
theorem view_callback_rejects_same_scope_close {world after : World} {scope : Nat}
    {outside : List Value} :
    ¬ FramedRun ((Callee.fixed (viewCallback scope)).root :: outside)
      ⟨world, [Authority scope]⟩ [.release scope] ⟨after, [Scalar 0]⟩ := by
  intro run
  exact framed_run_cannot_release run
    (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, by
      simp [Callee.root, capture_root_support, viewCallback, environmentSupport,
        Datum.type, Ty.support]⟩) List.mem_cons_self

/-- A distinct Scope can close in the argument after an unused unrestricted view is weakened. -/
theorem view_callback_allows_apart_argument_close {world : World} {kept retired : Nat}
    {outside : List Value} (live : Live world [retired]) (apart : retired ≠ kept)
    (outsideApart : Stable (rootSupport outside) retired) :
    Application outside
      ⟨world, (Callee.fixed (viewCallback kept)).root :: View retired :: Authority retired ::
        outside⟩
      (.fixed (viewCallback kept)) [] [.structural, .release retired]
      (update world retired .closed) (update world retired .closed) (.view kept) := by
  let callee := Callee.fixed (viewCallback kept)
  have stable : Stable (rootSupport (callee.root :: outside)) retired := by
    simpa [Stable, rootSupport, Callee.root, callee, capture_root_support, viewCallback,
      environmentSupport, Datum.type, Ty.support] using And.intro apart outsideApart
  have argument : FramedRun (callee.root :: outside)
      ⟨world, [View retired, Authority retired]⟩ [.structural, .release retired]
      ⟨update world retired .closed, [Scalar 0]⟩ := by
    exact .cons
      (.drop world (View retired) [Authority retired] trivial rfl)
      (.drop world (View retired) (Authority retired :: callee.root :: outside) trivial rfl)
      (.cons (.release world retired [] live (by simp [Stable, rootSupport]))
        (.release world retired (callee.root :: outside) live stable) (.nil _))
  exact .apply (.nil _) argument (.fixed (argument := .unit) rfl (.variable rfl))

/-- Once the call returns, its unused result may be weakened before closing that Scope. -/
theorem view_callback_allows_close_after_return {world : World} {scope : Nat}
    {outside : List Value} (live : Live world [scope])
    (outsideApart : Stable (rootSupport outside) scope) :
    Application (Authority scope :: outside)
        ⟨world, (Callee.fixed (viewCallback scope)).root :: Scalar 0 :: Authority scope :: outside⟩
        (.fixed (viewCallback scope)) [] [] world world (.view scope) ∧
      Run ⟨world, View scope :: Authority scope :: outside⟩ [.structural, .release scope]
        ⟨update world scope .closed, Scalar 0 :: outside⟩ := by
  refine ⟨?_, .cons (.drop world (View scope) (Authority scope :: outside) trivial rfl)
    (.cons (.release world scope outside live outsideApart) (.nil _))⟩
  exact .apply (.nil _) (.nil _) (.fixed (argument := .unit) rfl (.variable rfl))

/-- Closing in the body consumes the supplied owner and returns the apart view. -/
theorem close_body_can_return_apart_view {world : World} {actual : Nat → Nat}
    {outside : List Value} (live : Live world [actual 0]) (apart : actual 0 ≠ actual 1)
    (outsideApart : Stable (rootSupport outside) (actual 0)) :
    Application outside
      ⟨world, Scalar 0 :: .pair (Authority (actual 0)) (View (actual 1)) :: outside⟩
      (.close actual) [] [] world (update world (actual 0) .closed) (.view (actual 1)) := by
  refine Application.apply (callee := .close actual)
    (argument := .pair (Authority (actual 0)) (View (actual 1))) (.nil _) (.nil _) ?_
  apply Enter.close
  refine Step.release world (actual 0) (View (actual 1) :: outside) live ?_
  intro member
  have split : actual 0 = actual 1 ∨ actual 0 ∈ rootSupport outside := by
    simpa [rootSupport, View, Value.support, Field.support] using member
  exact split.elim apart outsideApart

theorem close_body_rejects_aliased_scopes {world after : World} {actual : Nat → Nat}
    {outside : List Value} (alias : actual 0 = actual 1) :
    ¬ Enter outside (.close actual) world (.pair (Authority (actual 0)) (View (actual 1)))
      after (.view (actual 1)) := by
  intro entered
  cases entered with
  | close released =>
      apply release_result_apart released
      simp [rootSupport, Scalar, View, Value.support, Field.support, alias]

end OrdinaryApplicationFrame

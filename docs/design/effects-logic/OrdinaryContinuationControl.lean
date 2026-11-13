import QualifiedCaptureExecution
import MultiShotWitness

/-!
Finite sequential ordinary-continuation composition for the qualified-capture
experiment. Methods below are derived runs of the existing ordinary pair,
capture, invocation and release rules. No continuation primitive is added.

The template owns one actual Authority, one reusable View-capturing read action
and one saved linear read action. Replay returns the reconstructed template and an independent
answer; final settlement enters that saved action before release. The native
contracts, usable-root interpretation and normal-return restrictions are those
of QualifiedCaptureExecution. This file proves neither Ash value substitution
nor source/Core/native correspondence. Reply-dependent pure scores remain the
separate MultiShotWitness example; the native read here returns Scalar 10.
-/

namespace OrdinaryContinuationControl

open ExplicitTokenDemand QualifiedCapture QualifiedCaptureExecution

/-! Substitution here replaces uses in the existing per-binding demand algebra. -/

def substituteUse : Body → Body → Body
  | .skip, _ => .skip
  | .use, replacement => replacement
  | .seq left right, replacement =>
      .seq (substituteUse left replacement) (substituteUse right replacement)
  | .choice left right, replacement =>
      .choice (substituteUse left replacement) (substituteUse right replacement)

theorem substitution_conserves_path_use {body replacement : Body}
    (replacementOnce : ∀ count, Path replacement count → count = 1) {count : Nat}
    (path : Path (substituteUse body replacement) count) :
    ∃ original, Path body original ∧ count = original := by
  induction body generalizing count with
  | skip => cases path; exact ⟨0, .skip, rfl⟩
  | use => exact ⟨1, .use, replacementOnce count path⟩
  | seq left right leftIH rightIH =>
      cases path with
      | seq leftPath rightPath =>
          obtain ⟨leftCount, originalLeft, leftEqual⟩ := leftIH leftPath
          obtain ⟨rightCount, originalRight, rightEqual⟩ := rightIH rightPath
          exact ⟨leftCount + rightCount, .seq originalLeft originalRight,
            by rw [leftEqual, rightEqual]⟩
  | choice left right leftIH rightIH =>
      cases path with
      | left leftPath =>
          obtain ⟨original, originalPath, equal⟩ := leftIH leftPath
          exact ⟨original, .left originalPath, equal⟩
      | right rightPath =>
          obtain ⟨original, originalPath, equal⟩ := rightIH rightPath
          exact ⟨original, .right originalPath, equal⟩

theorem checked_linear_demand_substitution {body replacement : Body} {usage : Usage}
    (outer : check usage body = true) (inner : check .linear replacement = true) :
    check usage (substituteUse body replacement) = true := by
  apply (check_exact _ _).mpr
  intro count path
  obtain ⟨original, originalPath, equal⟩ := substitution_conserves_path_use
    (fun _ innerPath ↦ linear_packet_each_path_once inner innerPath) path
  rw [equal]
  exact (check_exact _ _).mp outer original originalPath

theorem alternative_consumption_and_affine_omission :
    check .linear (.choice .use .use) = true ∧
      check .linear (.choice .use .skip) = false ∧
      check .linear (.seq .use .use) = false ∧
      check .affine (.choice .use .skip) = true ∧
      check .affine (.seq .use .use) = false := by decide

/-! An outside frame is transferred unchanged and checked at every release. -/

def framed (config : Config) (outside : List Value) : Config :=
  ⟨config.world, config.roots ++ outside⟩

def ReleaseStable (outside : List Value) (events : List Event) : Prop :=
  ∀ scope, Event.release scope ∈ events → Stable (rootSupport outside) scope

theorem step_with_frame {before after : Config} {event : Event}
    (step : Step before event after) (outside : List Value)
    (stable : ∀ scope, event = .release scope → Stable (rootSupport outside) scope) :
    Step (framed before outside) event (framed after outside) := by
  cases step with
  | acquire world scope frame issued unissued =>
      exact .acquire world scope (frame ++ outside) issued unissued
  | allocate world scope frame live => exact .allocate world scope (frame ++ outside) live
  | enterRead world scope q frame live => exact .enterRead world scope q (frame ++ outside) live
  | enterOwned world scope frame live => exact .enterOwned world scope (frame ++ outside) live
  | enterIndependent world frame => exact .enterIndependent world (frame ++ outside)
  | release world scope frame live localStable =>
      apply Step.release world scope (frame ++ outside) live
      have outsideStable := stable scope rfl
      simpa [Stable, rootSupport, List.flatMap_append, List.mem_append] using
        And.intro localStable outsideStable
  | captureRead world scope q frame => exact .captureRead world scope q (frame ++ outside)
  | captureOwned world scope frame => exact .captureOwned world scope (frame ++ outside)
  | pack world left right frame => exact .pack world left right (frame ++ outside)
  | unpack world left right frame => exact .unpack world left right (frame ++ outside)
  | clone world value frame checked contracts =>
      exact .clone world value (frame ++ outside) checked contracts
  | drop world value frame checked weakens =>
      exact .drop world value (frame ++ outside) checked weakens
  | reorder world before after permutation =>
      exact .reorder world (before ++ outside) (after ++ outside)
        (permutation.append_right outside)

theorem run_with_frame {before after : Config} {events : List Event}
    (run : Run before events after) (outside : List Value)
    (stable : ReleaseStable outside events) :
    Run (framed before outside) events (framed after outside) := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih =>
      apply Run.cons (step_with_frame step outside (fun scope equal ↦
        stable scope (by simp [equal])))
      exact ih (fun scope member ↦ stable scope (List.mem_cons_of_mem _ member))

theorem framed_run_preserves_valid {before after : Config} {events : List Event}
    (run : Run before events after) (outside : List Value)
    (stable : ReleaseStable outside events) (valid : Valid (framed before outside)) :
    Valid (framed after outside) :=
  run_preserves_valid (run_with_frame run outside stable) valid

theorem framed_authority_partition {before : Config} {outside : List Value}
    (valid : Valid (framed before outside)) :
    (rootOwners before.roots).Nodup ∧ (rootOwners outside).Nodup ∧
      ∀ scope ∈ rootOwners before.roots, scope ∉ rootOwners outside := by
  have unique := valid.2
  change (rootOwners (before.roots ++ outside)).Nodup at unique
  simp only [rootOwners, List.flatMap_append, List.nodup_append] at unique
  exact ⟨unique.1, unique.2.1,
    fun scope left right ↦ unique.2.2 scope left scope right rfl⟩

theorem run_conserves_authority {before after : Config} {events : List Event}
    (run : Run before events after)
    (noAcquire : ∀ scope, Event.acquire scope ∉ events)
    (noRelease : ∀ scope, Event.release scope ∉ events) :
    (rootOwners before.roots).Perm (rootOwners after.roots) := by
  induction run with
  | nil => exact .refl _
  | @cons before middle after event events step _ ih =>
      have localAccount := step_authority_accounting step
      have localPerm : (rootOwners before.roots).Perm (rootOwners middle.roots) := by
        cases event with
        | acquire scope => exact False.elim (noAcquire scope (by simp))
        | release scope => exact False.elim (noRelease scope (by simp))
        | allocate | enterRead | enterIndependent | structural => exact localAccount
      exact localPerm.trans (ih
        (fun scope member ↦ noAcquire scope (List.mem_cons_of_mem _ member))
        (fun scope member ↦ noRelease scope (List.mem_cons_of_mem _ member)))

/-! The method bodies use actual fields and only clone the reusable read action. -/

def Receiver (scope : Nat) : Value := .pair (Authority scope) (ReadAction scope .unrestricted)

def replayEvents (scope : Nat) : List Event :=
  [.structural, .structural] ++
    [.structural, .structural, .enterRead scope, .structural] ++
    [.structural, .structural]

theorem receiver_replay {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) :
    Run ⟨world, Receiver scope :: frame⟩ (replayEvents scope)
      ⟨world, Receiver scope :: Scalar 10 :: frame⟩ := by
  apply Run.cons (Step.unpack world (Authority scope) (ReadAction scope .unrestricted) frame)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
  apply run_append (reusable_read_step live)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
  exact .cons (Step.pack world (Authority scope) (ReadAction scope .unrestricted) _) (.nil _)

def SavedTemplate (scope : Nat) (saved : Value) : Value := .pair (Receiver scope) saved

def Template (scope : Nat) : Value := SavedTemplate scope (ReadAction scope .linear)

def templateReplayEvents (scope : Nat) : List Event :=
  [.structural] ++ replayEvents scope ++ [.structural, .structural]

theorem saved_template_replay {world : World} {scope : Nat} {frame : List Value}
    (saved : Value)
    (live : Live world [scope]) :
    Run ⟨world, SavedTemplate scope saved :: frame⟩ (templateReplayEvents scope)
      ⟨world, SavedTemplate scope saved :: Scalar 10 :: frame⟩ := by
  apply Run.cons (Step.unpack world (Receiver scope) saved frame)
  apply run_append (receiver_replay live)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
  exact .cons (Step.pack world (Receiver scope) saved _) (.nil _)

theorem template_replay {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) :
    Run ⟨world, Template scope :: frame⟩ (templateReplayEvents scope)
      ⟨world, Template scope :: Scalar 10 :: frame⟩ :=
  saved_template_replay _ live

theorem typed_template_replay {world : World} {scope : Nat} {frame : List Value}
    (valid : Valid ⟨world, Template scope :: frame⟩) (live : Live world [scope]) :
    Valid ⟨world, Template scope :: Scalar 10 :: frame⟩ :=
  run_preserves_valid (template_replay live) valid

theorem template_has_actual_completion (scope : Nat) :
    (Template scope).Checked ∧ (Template scope).usage = .linear ∧
      (Template scope).owners = [scope] ∧ scope ∈ (Template scope).mandatory := by
  simp [Template, SavedTemplate, Receiver, ReadAction, Authority, Value.Checked, Value.usage,
    Value.owners, Value.mandatory, Closure.Checked, Field.usage, Field.owners,
    Closure.support, support, Field.support, captureUsage, meet, Permits,
    Usage.weakens, Usage.contracts, owners]

theorem replay_authority_partition (scope : Nat) :
    (Template scope).owners = [scope] ∧ (Scalar 10).owners = [] ∧
      (Value.pair (Template scope) (Scalar 10)).owners = [scope] := by
  simp [Template, SavedTemplate, Receiver, ReadAction, Authority, Scalar, Value.owners,
    Field.owners, owners]

theorem duplicated_result_authority_rejected (scope : Nat) :
    ¬ (rootOwners [Template scope, Authority scope]).Nodup := by
  simp [rootOwners, Template, SavedTemplate, Receiver, ReadAction, Authority,
    Value.owners, Field.owners, owners]

theorem replay_cannot_omit_authority {world : World} {scope : Nat} {events : List Event}
    (run : Run ⟨world, [Template scope]⟩ events ⟨world, [Scalar 10]⟩)
    (noAcquire : ∀ scope, Event.acquire scope ∉ events)
    (noRelease : ∀ scope, Event.release scope ∉ events) : False := by
  have conserved := (run_conserves_authority run noAcquire noRelease).length_eq
  simp [rootOwners, Template, SavedTemplate, Receiver, ReadAction, Authority, Scalar,
    Value.owners, Field.owners, owners] at conserved

/-! Replay composes for every finite reply list without duplicating Template. -/

def repliesEvents (scope : Nat) : List Bool → List Event
  | [] => []
  | _ :: replies => templateReplayEvents scope ++ repliesEvents scope replies

def answers (replies : List Bool) : List Value := replies.map (fun _ ↦ Scalar 10)

theorem answers_commute (replies : List Bool) (frame : List Value) :
    answers replies ++ Scalar 10 :: frame = Scalar 10 :: answers replies ++ frame := by
  induction replies with
  | nil => rfl
  | cons reply replies ih =>
      change Scalar 10 :: (answers replies ++ Scalar 10 :: frame) =
        Scalar 10 :: (Scalar 10 :: answers replies ++ frame)
      rw [ih]

theorem finite_saved_replay {world : World} {scope : Nat} {frame : List Value}
    (saved : Value) (live : Live world [scope]) (replies : List Bool) :
    Run ⟨world, SavedTemplate scope saved :: frame⟩ (repliesEvents scope replies)
      ⟨world, SavedTemplate scope saved :: answers replies ++ frame⟩ := by
  induction replies generalizing frame with
  | nil => exact .nil _
  | cons reply replies ih =>
      apply run_append (saved_template_replay saved live)
      have tail := ih (frame := Scalar 10 :: frame)
      change Run ⟨world, SavedTemplate scope saved :: Scalar 10 :: frame⟩ _
        ⟨world, SavedTemplate scope saved :: (answers replies ++ Scalar 10 :: frame)⟩ at tail
      rw [answers_commute] at tail
      simpa only [answers, List.map_cons, List.cons_append] using tail

theorem finite_replay {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) (replies : List Bool) :
    Run ⟨world, Template scope :: frame⟩ (repliesEvents scope replies)
      ⟨world, Template scope :: answers replies ++ frame⟩ :=
  finite_saved_replay _ live replies

theorem open_saved_completion (world : World) (scope : Nat) (saved : Value)
    (frame : List Value) :
    Run ⟨world, SavedTemplate scope saved :: frame⟩ (List.replicate 5 .structural)
      ⟨world, saved :: Authority scope :: frame⟩ := by
  apply Run.cons (Step.unpack world (Receiver scope) saved frame)
  apply Run.cons (Step.unpack world (Authority scope) (ReadAction scope .unrestricted) _)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
  apply Run.cons (Step.drop world (ReadAction scope .unrestricted) _ (read_action_checked _ _) rfl)
  exact .cons (Step.reorder _ _ _ (List.Perm.swap _ _ _)) (.nil _)

def settlementEvents (scope : Nat) : List Event :=
  [.structural, .structural, .structural, .structural, .structural,
   .enterRead scope, .release scope]

theorem template_settlement {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) (stable : Stable (rootSupport frame) scope) :
    Run ⟨world, Template scope :: frame⟩ (settlementEvents scope)
      ⟨update world scope .closed, Scalar 0 :: Scalar 10 :: frame⟩ := by
  apply run_append (open_saved_completion world scope (ReadAction scope .linear) frame)
  apply Run.cons (Step.enterRead world scope .linear _ live)
  exact .cons (Step.release _ _ _ live (by
    simpa [Stable, rootSupport, Scalar, Value.support, Field.support] using stable)) (.nil _)

theorem finite_replay_then_settle {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) (stable : Stable (rootSupport frame) scope)
    (replies : List Bool) :
    Run ⟨world, Template scope :: frame⟩
      (repliesEvents scope replies ++ settlementEvents scope)
      ⟨update world scope .closed, Scalar 0 :: Scalar 10 :: answers replies ++ frame⟩ := by
  apply run_append (finite_replay live replies)
  apply template_settlement live
  simpa [Stable, rootSupport, answers, List.flatMap_append, List.flatMap_map,
    Scalar, Value.support, Field.support] using stable

theorem typed_finite_replay_then_settle {world : World} {scope : Nat} {frame : List Value}
    (valid : Valid ⟨world, Template scope :: frame⟩)
    (live : Live world [scope]) (stable : Stable (rootSupport frame) scope)
    (replies : List Bool) :
    Valid ⟨update world scope .closed, Scalar 0 :: Scalar 10 :: answers replies ++ frame⟩ :=
  run_preserves_valid (finite_replay_then_settle live stable replies) valid

/-- Events identify read code and scope, not arbitrary callback identities. -/
theorem every_retirement_contains_scoped_action_entry {world : World} {scope : Nat}
    {frame : List Value} {middle after : Config} {events : List Event}
    (run : Run ⟨world, Template scope :: frame⟩ events middle)
    (release : Step middle (.release scope) after) : Event.enterRead scope ∈ events := by
  apply retirement_requires_actual_completion_entry run _ release
  simp only [mandatory, List.flatMap_cons, List.mem_append]
  exact Or.inl (template_has_actual_completion scope).2.2.2

theorem held_view_blocks_settlement (scope : Nat) (frame : List Value) :
    ¬ Stable (rootSupport (View scope :: frame)) scope := by
  apply dependent_frame_blocks_retirement
  simp [rootSupport, View, Value.support, Field.support]

theorem held_linear_completion_blocks_settlement (scope : Nat) (frame : List Value) :
    ¬ Stable (rootSupport (ReadAction scope .linear :: frame)) scope :=
  action_frame_blocks_close scope frame

theorem retained_answer_blocks_release {world : World} {scope : Nat} {frame : List Value} :
    ¬ Step ⟨world, Authority scope :: View scope :: frame⟩ (.release scope)
      ⟨update world scope .closed, Scalar 0 :: View scope :: frame⟩ := by
  intro step
  cases step
  rename_i live stable
  exact held_view_blocks_settlement scope frame stable

theorem stale_answer_cannot_be_used (world : World) (scope : Nat) :
    ¬ Live (update world scope .closed) (View scope).support :=
  stale_safe_value_unusable world scope

theorem template_cannot_weaken_or_contract (scope : Nat) :
    (Template scope).usage.weakens = false ∧ (Template scope).usage.contracts = false := by
  rw [(template_has_actual_completion scope).2.1]
  exact ⟨rfl, rfl⟩

/-! Inhabited positive cases and the independently reusable pure comparison. -/

theorem prefix_constructs_suspended_template :
    ∃ events, events.count (Event.enterRead 0) = 1 ∧
      Run ⟨extend initial, []⟩ events
        ⟨liveWorld, [Template 0, Scalar 10]⟩ := by
  have prepared : Run ⟨extend initial, []⟩
      [.acquire 0, .allocate 0, .structural, .structural]
      ⟨liveWorld, [ReadAction 0 .unrestricted, Authority 0, View 0]⟩ := by
    apply run_append acquire_and_allocate_two_views
    apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
    exact .cons (Step.captureRead _ 0 .unrestricted _) (.nil _)
  have started := run_append prepared (reusable_read_step (frame := [View 0]) zero_live)
  have assembled : Run
      ⟨liveWorld, [ReadAction 0 .unrestricted, Authority 0, Scalar 10, View 0]⟩
      (List.replicate 6 .structural) ⟨liveWorld, [Template 0, Scalar 10]⟩ := by
    apply Run.cons (Step.reorder _ _ _ (show
      [ReadAction 0 .unrestricted, Authority 0, Scalar 10, View 0].Perm
        [Authority 0, ReadAction 0 .unrestricted, View 0, Scalar 10] by decide))
    apply Run.cons (Step.pack _ (Authority 0) (ReadAction 0 .unrestricted) _)
    apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
    apply Run.cons (Step.captureRead _ 0 .linear _)
    apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
    exact .cons (Step.pack _ (Receiver 0) (ReadAction 0 .linear) _) (.nil _)
  exact ⟨_, by decide, run_append started assembled⟩

theorem live_template_valid : Valid ⟨liveWorld, [Template 0]⟩ := by
  constructor
  · intro scope member
    have equal : scope = 0 := by
      simpa [rootSupport, Template, SavedTemplate, Receiver, ReadAction, Authority, View,
        Value.support, Closure.support, support, Field.support] using member
    subst scope
    exact zero_live 0 (by simp)
  · simp [rootOwners, Template, SavedTemplate, Receiver, Authority, ReadAction, Value.owners,
      Field.owners, owners]

theorem all_finite_paths_inhabited (replies : List Bool) :
    Run ⟨liveWorld, [Template 0]⟩
      (repliesEvents 0 replies ++ settlementEvents 0)
      ⟨closedWorld, Scalar 0 :: Scalar 10 :: answers replies⟩ ∧
    Valid ⟨closedWorld, Scalar 0 :: Scalar 10 :: answers replies⟩ := by
  constructor
  · simpa [closedWorld] using finite_replay_then_settle (frame := []) zero_live
      (by simp [Stable, rootSupport]) replies
  · simpa [closedWorld] using typed_finite_replay_then_settle live_template_valid zero_live
      (by simp [Stable, rootSupport]) replies

theorem started_paths (replies : List Bool) :
    ∃ startEvents, startEvents.count (Event.enterRead 0) = 1 ∧
      Run ⟨extend initial, []⟩ startEvents ⟨liveWorld, [Template 0, Scalar 10]⟩ ∧
      Run ⟨extend initial, []⟩
        (startEvents ++ repliesEvents 0 replies ++ settlementEvents 0)
        ⟨closedWorld, Scalar 0 :: Scalar 10 :: answers replies ++ [Scalar 10]⟩ ∧
      Valid ⟨closedWorld, Scalar 0 :: Scalar 10 :: answers replies ++ [Scalar 10]⟩ ∧
      rootSupport (Scalar 0 :: Scalar 10 :: answers replies ++ [Scalar 10]) = [] := by
  obtain ⟨startEvents, exactlyOnce, started⟩ := prefix_constructs_suspended_template
  have completed := run_append started (finite_replay_then_settle (frame := [Scalar 10])
    zero_live (by simp [Stable, rootSupport, Scalar, Value.support, Field.support]) replies)
  have emptyValid : Valid ⟨extend initial, []⟩ := by
    constructor
    · intro scope member
      simp [rootSupport] at member
    · simp [rootOwners]
  refine ⟨startEvents, exactlyOnce, started, ?_, ?_, ?_⟩
  · simpa [List.append_assoc, closedWorld] using completed
  · simpa [closedWorld] using run_preserves_valid completed emptyValid
  · simp [rootSupport, answers, List.flatMap_append, List.flatMap_map,
      Scalar, Value.support, Field.support]

theorem pure_bool_replies_distinct_answers :
    AshMultiShotWitness.runReplies AshMultiShotWitness.replayable [true, false] true =
      some ([1, 2], true) := AshMultiShotWitness.two_branch_result

#print axioms checked_linear_demand_substitution
#print axioms run_with_frame
#print axioms framed_run_preserves_valid
#print axioms framed_authority_partition
#print axioms run_conserves_authority
#print axioms saved_template_replay
#print axioms template_replay
#print axioms typed_template_replay
#print axioms replay_authority_partition
#print axioms duplicated_result_authority_rejected
#print axioms replay_cannot_omit_authority
#print axioms finite_saved_replay
#print axioms open_saved_completion
#print axioms finite_replay_then_settle
#print axioms typed_finite_replay_then_settle
#print axioms every_retirement_contains_scoped_action_entry
#print axioms retained_answer_blocks_release
#print axioms prefix_constructs_suspended_template
#print axioms all_finite_paths_inhabited
#print axioms started_paths

end OrdinaryContinuationControl

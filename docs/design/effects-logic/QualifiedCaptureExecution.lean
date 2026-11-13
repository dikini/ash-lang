import QualifiedCapture

/-!
Sequential normal-return execution of ideal native primitives and ordinary
qualified values. Ready/Pending below are notation for actual value fields,
not a privileged token family or phantom pending count. A Pending action stores
a View, takes/returns Authority, and is entered by the settle trace.

Native allocation, view association and read/release behavior are admitted
primitive contracts. Managed closure backing is the independent host route.
Roots are usable/held values after weakening; inert stale source names are not
roots of this relation. Two View occurrences do not prove distinct native payloads.
No Ash source/Core extraction, opaque-body checking, native realization,
arbitrary heap placement, divergence or abnormal completion is proved here.
-/

namespace QualifiedCaptureExecution

open QualifiedCapture ExplicitTokenDemand

inductive Value where
  | field (value : Field)
  | pair (left right : Value)
  | action (closure : Closure)
  deriving DecidableEq, Repr

def Value.support : Value → List Nat
  | .field value => value.support
  | .pair left right => left.support ++ right.support
  | .action closure => closure.support

def Value.owners : Value → List Nat
  | .field value => value.owners
  | .pair left right => left.owners ++ right.owners
  | .action closure => QualifiedCapture.owners closure.captures

def Value.usage : Value → Usage
  | .field value => value.usage
  | .pair left right => meet left.usage right.usage
  | .action closure => closure.q

def Value.Checked : Value → Prop
  | .field _ => True
  | .pair left right => left.Checked ∧ right.Checked
  | .action closure => closure.Checked

def rootSupport (roots : List Value) : List Nat := roots.flatMap Value.support
def rootOwners (roots : List Value) : List Nat := roots.flatMap Value.owners

def Authority (scope : Nat) : Value := .field (.authority scope)
def View (scope : Nat) : Value := .field (.view scope)
def Scalar (value : Nat) : Value := .field (.scalar value)
def ReadAction (scope : Nat) (q : Usage) : Value := .action ⟨[.view scope], [], q⟩
def OwnedAction (scope : Nat) : Value := .action ⟨[.authority scope, .view scope], [], .linear⟩
def Ready (scope : Nat) : Value := Authority scope
def Pending (scope : Nat) : Value := .pair (Authority scope) (ReadAction scope .linear)
def Receiver (scope : Nat) : Value := .pair (Authority scope) (View scope)
def IndependentAction : Value := .action ⟨[], [], .linear⟩

theorem read_action_checked (scope : Nat) (q : Usage) : (ReadAction scope q).Checked := by
  cases q <;> simp [ReadAction, Value.Checked, Closure.Checked, captureUsage,
    Field.usage, meet, Permits, Usage.weakens, Usage.contracts]

theorem capture_weakening_ownerless {fields : List Field} {q : Usage}
    (checked : Permits (captureUsage fields) q) (weakens : q.weakens = true) :
    owners fields = [] := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
      have bounds := (permits_meet field.usage (captureUsage rest) q).mp checked
      have fieldWeakens := bounds.1.1 weakens
      have tail := ih bounds.2
      cases field <;> simp_all [owners, Field.owners, Field.usage, Usage.weakens]

theorem capture_contraction_ownerless {fields : List Field} {q : Usage}
    (checked : Permits (captureUsage fields) q) (contracts : q.contracts = true) :
    owners fields = [] := by
  cases q with
  | linear => simp [Usage.contracts] at contracts
  | affine => simp [Usage.contracts] at contracts
  | unrestricted => exact capture_weakening_ownerless checked rfl

theorem weakening_ownerless {value : Value} (checked : value.Checked)
    (weakens : value.usage.weakens = true) : value.owners = [] := by
  induction value with
  | field field =>
      cases field <;> simp_all [Value.usage, Field.usage, Usage.weakens, Value.owners, Field.owners]
  | pair left right leftIH rightIH =>
      have bounds := (permits_meet left.usage right.usage .affine).mp
        ⟨fun _ ↦ weakens, by simp [Usage.contracts]⟩
      have leftEmpty := leftIH checked.1 (bounds.1.1 rfl)
      have rightEmpty := rightIH checked.2 (bounds.2.1 rfl)
      simp [Value.owners, leftEmpty, rightEmpty]
  | action closure => exact capture_weakening_ownerless checked weakens

theorem contraction_ownerless {value : Value} (checked : value.Checked)
    (contracts : value.usage.contracts = true) : value.owners = [] := by
  cases usage : value.usage with
  | linear => simp [usage, Usage.contracts] at contracts
  | affine => simp [usage, Usage.contracts] at contracts
  | unrestricted =>
      exact weakening_ownerless checked (by simp [usage, Usage.weakens])

structure Config where
  world : World
  roots : List Value

inductive Event where
  | acquire (scope : Nat)
  | allocate (scope : Nat)
  | enterRead (scope : Nat)
  | enterIndependent
  | release (scope : Nat)
  | structural
  deriving DecidableEq, Repr

/-- The only authority producer is acquire; release consumes the actual field. -/
inductive Step : Config → Event → Config → Prop where
  | acquire (world : World) (scope : Nat) (frame : List Value) :
      scope < world.next → world.phase scope = .unissued →
      Step ⟨world, frame⟩ (.acquire scope)
        ⟨update world scope .live, Authority scope :: View scope :: frame⟩
  | allocate (world : World) (scope : Nat) (frame : List Value) :
      Live world [scope] →
      Step ⟨world, Authority scope :: frame⟩ (.allocate scope)
        ⟨world, Authority scope :: View scope :: frame⟩
  | enterRead (world : World) (scope : Nat) (q : Usage) (frame : List Value) :
      Live world [scope] →
      Step ⟨world, ReadAction scope q :: Authority scope :: frame⟩ (.enterRead scope)
        ⟨world, Authority scope :: Scalar 10 :: frame⟩
  | enterOwned (world : World) (scope : Nat) (frame : List Value) :
      Live world [scope] →
      Step ⟨world, OwnedAction scope :: frame⟩ (.enterRead scope)
        ⟨world, Authority scope :: Scalar 10 :: frame⟩
  | enterIndependent (world : World) (frame : List Value) :
      Step ⟨world, IndependentAction :: frame⟩ .enterIndependent
        ⟨world, Scalar 1 :: frame⟩
  | release (world : World) (scope : Nat) (frame : List Value) :
      Live world [scope] → Stable (rootSupport frame) scope →
      Step ⟨world, Authority scope :: frame⟩ (.release scope)
        ⟨update world scope .closed, Scalar 0 :: frame⟩
  | captureRead (world : World) (scope : Nat) (q : Usage) (frame : List Value) :
      Step ⟨world, View scope :: frame⟩ .structural
        ⟨world, ReadAction scope q :: frame⟩
  | captureOwned (world : World) (scope : Nat) (frame : List Value) :
      Step ⟨world, Authority scope :: View scope :: frame⟩ .structural
        ⟨world, OwnedAction scope :: frame⟩
  | pack (world : World) (left right : Value) (frame : List Value) :
      Step ⟨world, left :: right :: frame⟩ .structural ⟨world, .pair left right :: frame⟩
  | unpack (world : World) (left right : Value) (frame : List Value) :
      Step ⟨world, .pair left right :: frame⟩ .structural ⟨world, left :: right :: frame⟩
  | clone (world : World) (value : Value) (frame : List Value) :
      value.Checked → value.usage.contracts = true →
      Step ⟨world, value :: frame⟩ .structural ⟨world, value :: value :: frame⟩
  | drop (world : World) (value : Value) (frame : List Value) :
      value.Checked → value.usage.weakens = true →
      Step ⟨world, value :: frame⟩ .structural ⟨world, frame⟩
  | reorder (world : World) (before after : List Value) :
      before.Perm after → Step ⟨world, before⟩ .structural ⟨world, after⟩

inductive Run : Config → List Event → Config → Prop where
  | nil (config : Config) : Run config [] config
  | cons {before middle after : Config} {event : Event} {events : List Event} :
      Step before event middle → Run middle events after → Run before (event :: events) after

theorem run_append {before middle after : Config} {first second : List Event}
    (left : Run before first middle) (right : Run middle second after) :
    Run before (first ++ second) after := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

def Accounting (before : List Nat) (event : Event) (after : List Nat) : Prop :=
  match event with
  | .acquire scope => after.Perm (scope :: before)
  | .release scope => before.Perm (scope :: after)
  | _ => before.Perm after

theorem step_authority_accounting {before after : Config} {event : Event}
    (step : Step before event after) :
    Accounting (rootOwners before.roots) event (rootOwners after.roots) := by
  cases step with
  | acquire => exact .refl _
  | allocate => exact .refl _
  | enterRead => exact .refl _
  | enterOwned => exact .refl _
  | enterIndependent => exact .refl _
  | release => exact .refl _
  | captureRead => exact .refl _
  | captureOwned => exact .refl _
  | pack => simp [Accounting, rootOwners, Value.owners, List.append_assoc]
  | unpack => simp [Accounting, rootOwners, Value.owners, List.append_assoc]
  | clone _ value _ checked contracts =>
      simp [Accounting, rootOwners, contraction_ownerless checked contracts]
  | drop _ value _ checked weakens =>
      simp [Accounting, rootOwners, weakening_ownerless checked weakens]
  | reorder _ _ _ permutation => exact permutation.flatMap_right Value.owners

def Acquired (scope : Nat) (events : List Event) : Prop := Event.acquire scope ∈ events

theorem step_authority_origin {before after : Config} {event : Event} {scope : Nat}
    (step : Step before event after) (owned : scope ∈ rootOwners after.roots) :
    scope ∈ rootOwners before.roots ∨ event = .acquire scope := by
  have accounting := step_authority_accounting step
  cases event with
  | acquire minted =>
      rcases List.mem_cons.mp (accounting.mem_iff.mp owned) with equal | old
      · subst scope
        exact Or.inr rfl
      · exact Or.inl old
  | release released =>
      exact Or.inl (accounting.mem_iff.mpr (List.mem_cons_of_mem _ owned))
  | allocate _ => exact Or.inl (accounting.mem_iff.mpr owned)
  | enterRead _ => exact Or.inl (accounting.mem_iff.mpr owned)
  | enterIndependent => exact Or.inl (accounting.mem_iff.mpr owned)
  | structural => exact Or.inl (accounting.mem_iff.mpr owned)

theorem run_authority_origin {before after : Config} {events : List Event} {scope : Nat}
    (run : Run before events after) (owned : scope ∈ rootOwners after.roots) :
    scope ∈ rootOwners before.roots ∨ Acquired scope events := by
  induction run with
  | nil => exact Or.inl owned
  | cons step _ ih =>
      rcases ih owned with middle | later
      · rcases step_authority_origin step middle with old | minted
        · exact Or.inl old
        · exact Or.inr (by simp [Acquired, minted])
      · exact Or.inr (List.mem_cons_of_mem _ later)

theorem release_preserves_supported_frame {world : World} {scope : Nat} {frame : List Value}
    (live : Live world (rootSupport frame)) (stable : Stable (rootSupport frame) scope) :
    Live (update world scope .closed) (rootSupport (Scalar 0 :: frame)) := by
  exact live_update_frame live stable

theorem live_support_subset {world : World} {small large : List Nat}
    (live : Live world large) (subset : small ⊆ large) : Live world small :=
  fun scope member ↦ live scope (subset member)

theorem acquisition_preserves_old_support {world : World} {scope : Nat} {scopes : List Nat}
    (unissued : world.phase scope = .unissued) (live : Live world scopes) :
    Live (update world scope .live) scopes := by
  intro other member
  have facts := live other member
  have distinct : other ≠ scope := by
    intro equal
    subst other
    simp [unissued] at facts
  exact ⟨facts.1, by simp [update, distinct, facts.2]⟩

/-- This is preservation from predecessor support plus local rule premises, not an output guard. -/
theorem step_preserves_live_support {before after : Config} {event : Event}
    (step : Step before event after) (live : Live before.world (rootSupport before.roots)) :
    Live after.world (rootSupport after.roots) := by
  cases step with
  | acquire world scope frame issued unissued =>
      have framed := acquisition_preserves_old_support unissued live
      intro other member
      simp only [rootSupport, List.flatMap_cons, Authority, View, Value.support,
        Field.support, List.singleton_append, List.mem_cons] at member
      rcases member with equal | equal | member
      · subst other
        exact ⟨issued, by simp [update]⟩
      · subst other
        exact ⟨issued, by simp [update]⟩
      · exact framed other member
  | release world scope frame _ stable =>
      apply release_preserves_supported_frame _ stable
      exact live_support_subset live (by
        intro other member
        exact List.mem_cons_of_mem _ member)
  | reorder world before after permutation =>
      exact live_support_subset live (permutation.flatMap_right Value.support).symm.subset
  | allocate | enterRead | enterOwned | enterIndependent | captureRead | captureOwned |
      pack | unpack | clone | drop =>
      simp_all only [rootSupport, List.flatMap_cons, Authority, View, ReadAction, OwnedAction,
        IndependentAction, Scalar, Value.support, Field.support, Closure.support, support,
        List.flatMap_nil, List.append_nil, List.singleton_append, List.nil_append]
      all_goals
        apply live_support_subset live
        intro scope member
        simp only [List.mem_cons, List.mem_append] at member ⊢
        simp_all only [List.not_mem_nil, or_false, or_assoc, or_self_left, or_true]

theorem field_owners_supported (field : Field) : field.owners ⊆ field.support := by
  cases field <;> simp [Field.owners, Field.support]

theorem capture_owners_supported (fields : List Field) : owners fields ⊆ support fields := by
  intro scope member
  obtain ⟨field, fieldMember, owned⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨field, fieldMember, field_owners_supported field owned⟩

theorem value_owners_supported (value : Value) : value.owners ⊆ value.support := by
  induction value with
  | field field => exact field_owners_supported field
  | pair left right leftIH rightIH =>
      intro scope member
      rcases List.mem_append.mp member with member | member
      · exact List.mem_append_left _ (leftIH member)
      · exact List.mem_append_right _ (rightIH member)
  | action closure =>
      intro scope member
      exact List.mem_append_left _ (capture_owners_supported closure.captures member)

theorem root_owners_supported (roots : List Value) : rootOwners roots ⊆ rootSupport roots := by
  intro scope member
  obtain ⟨value, valueMember, owned⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨value, valueMember, value_owners_supported value owned⟩

def Valid (config : Config) : Prop :=
  Live config.world (rootSupport config.roots) ∧ (rootOwners config.roots).Nodup

theorem step_preserves_valid {before after : Config} {event : Event}
    (step : Step before event after) (valid : Valid before) : Valid after := by
  refine ⟨step_preserves_live_support step valid.1, ?_⟩
  have account := step_authority_accounting step
  cases event with
  | acquire scope =>
      have unissued : before.world.phase scope = .unissued := by cases step; assumption
      have absent : scope ∉ rootOwners before.roots := by
        intro owned
        have facts := valid.1 scope (root_owners_supported _ owned)
        simp [unissued] at facts
      exact account.nodup_iff.mpr (List.nodup_cons.mpr ⟨absent, valid.2⟩)
  | release scope =>
      exact (List.nodup_cons.mp (account.nodup_iff.mp valid.2)).2
  | allocate _ => exact account.nodup_iff.mp valid.2
  | enterRead _ => exact account.nodup_iff.mp valid.2
  | enterIndependent => exact account.nodup_iff.mp valid.2
  | structural => exact account.nodup_iff.mp valid.2

theorem run_preserves_valid {before after : Config} {events : List Event}
    (run : Run before events after) (valid : Valid before) : Valid after := by
  induction run with
  | nil => exact valid
  | cons step _ ih => exact ih (step_preserves_valid step valid)

/-- Phase projection only; supported-use Live requirements and apartness are not inferred here. -/
def eventPhaseChi : Event → Chi
  | .acquire scope => ⟨[⟨scope, .unissued, .live⟩], []⟩
  | .release scope => ⟨[⟨scope, .live, .closed⟩], []⟩
  | .allocate scope | .enterRead scope => ⟨[⟨scope, .live, .live⟩], []⟩
  | .enterIndependent | .structural => ⟨[], []⟩

def EstablishesPhases (chi : Chi) (before after : World) : Prop :=
  (∀ change ∈ chi.changes,
    before.phase change.scope = change.before ∧ after.phase change.scope = change.after) ∧
    ∀ scope, scope ∉ chi.changes.map Change.scope → after.phase scope = before.phase scope

theorem live_identity_contract {world : World} {scope : Nat} (live : Live world [scope]) :
    EstablishesPhases ⟨[⟨scope, .live, .live⟩], []⟩ world world := by
  constructor
  · intro change member
    have equal : change = ⟨scope, .live, .live⟩ := by simpa using member
    subst change
    exact ⟨(live scope (by simp)).2, (live scope (by simp)).2⟩
  · intro _ _
    rfl

/-- Primitive endpoints follow from actual steps; this is not complete callable-chi inference. -/
theorem step_establishes_phase_chi {before after : Config} {event : Event}
    (step : Step before event after) :
    EstablishesPhases (eventPhaseChi event) before.world after.world := by
  cases step with
  | acquire world scope frame issued unissued =>
      constructor
      · intro change member
        have equal : change = ⟨scope, .unissued, .live⟩ := by simpa [eventPhaseChi] using member
        subst change
        exact ⟨unissued, by simp [update]⟩
      · intro other absent
        have distinct : other ≠ scope := by simpa [eventPhaseChi] using absent
        simp [update, distinct]
  | release world scope frame live stable =>
      constructor
      · intro change member
        have equal : change = ⟨scope, .live, .closed⟩ := by simpa [eventPhaseChi] using member
        subst change
        exact ⟨(live scope (by simp)).2, by simp [update]⟩
      · intro other absent
        have distinct : other ≠ scope := by simpa [eventPhaseChi] using absent
        simp [update, distinct]
  | allocate world scope frame live => exact live_identity_contract live
  | enterRead world scope q frame live => exact live_identity_contract live
  | enterOwned world scope frame live => exact live_identity_contract live
  | enterIndependent | captureRead | captureOwned | pack | unpack | clone | drop | reorder =>
      exact ⟨by simp [eventPhaseChi], fun _ _ ↦ rfl⟩

/-- Safe-value admission requires a supported predecessor even for raw structural movement. -/
structure TypedStep (before : Config) (event : Event) (after : Config) : Prop where
  predecessor : Valid before
  execution : Step before event after

theorem typed_step_supported_result {before after : Config} {event : Event}
    (typed : TypedStep before event after) : Valid after :=
  step_preserves_valid typed.execution typed.predecessor

/-- These supports are computed from actual nonweakenable callable fields. -/
def Value.mandatory : Value → List Nat
  | .field _ => []
  | .pair left right => left.mandatory ++ right.mandatory
  | .action closure => if closure.q.weakens then [] else closure.support

def mandatory (roots : List Value) : List Nat := roots.flatMap Value.mandatory

theorem weakening_has_no_mandatory {value : Value}
    (weakens : value.usage.weakens = true) : value.mandatory = [] := by
  induction value with
  | field _ => rfl
  | pair left right leftIH rightIH =>
      have bounds := (permits_meet left.usage right.usage .affine).mp
        ⟨fun _ ↦ weakens, by simp [Usage.contracts]⟩
      simp [Value.mandatory, leftIH (bounds.1.1 rfl), rightIH (bounds.2.1 rfl)]
  | action closure => simp [Value.mandatory, Value.usage] at weakens ⊢; simp [weakens]

theorem mandatory_supported (value : Value) : value.mandatory ⊆ value.support := by
  induction value with
  | field _ => exact List.nil_subset _
  | pair left right leftIH rightIH =>
      intro scope member
      rcases List.mem_append.mp member with member | member
      · exact List.mem_append_left _ (leftIH member)
      · exact List.mem_append_right _ (rightIH member)
  | action closure =>
      by_cases weakens : closure.q.weakens = true
      · simp [Value.mandatory, weakens]
      · simp [Value.mandatory, weakens, Value.support]

theorem mandatory_roots_supported (roots : List Value) : mandatory roots ⊆ rootSupport roots := by
  intro scope member
  obtain ⟨value, valueMember, needed⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨value, valueMember, mandatory_supported value needed⟩

theorem step_keeps_mandatory_until_entry {before after : Config} {event : Event} {scope : Nat}
    (step : Step before event after) (notEntry : event ≠ .enterRead scope)
    (needed : scope ∈ mandatory before.roots) : scope ∈ mandatory after.roots := by
  cases step with
  | reorder _ before after permutation =>
      exact (permutation.flatMap_right Value.mandatory).mem_iff.mp needed
  | drop _ value _ _ weakens =>
      simpa only [mandatory, List.flatMap_cons, weakening_has_no_mandatory weakens,
        List.nil_append] using needed
  | enterRead world other q frame live =>
      have distinct : scope ≠ other := by intro equal; subst scope; exact notEntry rfl
      cases q <;> simp_all [mandatory, ReadAction, Authority, Scalar, Value.mandatory,
        Usage.weakens, Closure.support, support, Field.support]
  | acquire | allocate | enterOwned | enterIndependent | release |
      captureRead | captureOwned | pack | unpack | clone =>
      simp_all only [mandatory, List.flatMap_cons, Value.mandatory, Authority, View,
        Scalar, ReadAction, OwnedAction, IndependentAction, Usage.weakens, Closure.support,
        support, Field.support, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.singleton_append, List.nil_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false, or_assoc, or_self_left, or_true, Bool.false_eq_true, if_false]
      all_goals
        first
        | assumption
        | exact Or.inr needed
        | cases needed with
          | inl equal => subst scope; exact False.elim (notEntry rfl)
          | inr remaining => exact remaining

theorem run_keeps_mandatory_until_entry {before after : Config} {events : List Event}
    {scope : Nat} (run : Run before events after) (notEntry : .enterRead scope ∉ events)
    (needed : scope ∈ mandatory before.roots) : scope ∈ mandatory after.roots := by
  induction run with
  | nil => exact needed
  | cons step _ ih =>
      have missing := List.ne_and_not_mem_of_not_mem_cons notEntry
      exact ih missing.2 (step_keeps_mandatory_until_entry step
        (fun equal ↦ missing.1 equal.symm) needed)

theorem release_cannot_leave_mandatory {before after : Config} {scope : Nat}
    (release : Step before (.release scope) after) : scope ∉ mandatory before.roots := by
  cases release
  rename_i world frame live stable
  intro needed
  have inFrame : scope ∈ mandatory frame := by
    simpa only [mandatory, List.flatMap_cons, Authority, Value.mandatory,
      List.nil_append] using needed
  exact stable (mandatory_roots_supported frame inFrame)

/-- Every retiring path from an actual dependent action contains an actual action entry. -/
theorem retirement_requires_actual_completion_entry {before middle after : Config}
    {events : List Event} {scope : Nat} (run : Run before events middle)
    (pending : scope ∈ mandatory before.roots) (release : Step middle (.release scope) after) :
    .enterRead scope ∈ events := by
  by_cases entered : .enterRead scope ∈ events
  · exact entered
  · exact False.elim (release_cannot_leave_mandatory release
      (run_keeps_mandatory_until_entry run entered pending))

theorem pending_has_actual_linear_fields (scope : Nat) :
    (Pending scope).usage = .linear ∧ (Pending scope).owners = [scope] ∧
      scope ∈ (Pending scope).support := by
  simp [Pending, Authority, ReadAction, Value.usage, Value.owners, Value.support,
    Field.usage, Field.owners, Field.support, Closure.support, support, owners, meet]

theorem action_frame_blocks_close (scope : Nat) (frame : List Value) :
    ¬ Stable (rootSupport (ReadAction scope .linear :: frame)) scope := by
  apply dependent_frame_blocks_retirement
  simp [rootSupport, ReadAction, Value.support, Closure.support, support, Field.support]

theorem held_reusable_callee_blocks_argument_close (scope : Nat) (frame : List Value) :
    ¬ Stable (rootSupport (ReadAction scope .unrestricted :: frame)) scope := by
  apply dependent_frame_blocks_retirement
  simp [rootSupport, ReadAction, Value.support, Closure.support, support, Field.support]

theorem retained_action_prevents_release {world after : World} {scope : Nat}
    {frame : List Value} :
    ¬ Step ⟨world, Authority scope :: ReadAction scope .linear :: frame⟩ (.release scope)
      ⟨after, Scalar 0 :: ReadAction scope .linear :: frame⟩ := by
  intro step
  cases step
  rename_i live stable
  exact action_frame_blocks_close scope frame stable

theorem action_needs_actual_authority {world : World} {scope : Nat} {q : Usage} :
    ¬ Step ⟨world, [ReadAction scope q]⟩ (.enterRead scope) ⟨world, [Scalar 10]⟩ := by
  intro step
  cases step

theorem stale_action_rejected {world : World} {scope : Nat} {q : Usage} {frame : List Value} :
    ¬ Step ⟨update world scope .closed, ReadAction scope q :: Authority scope :: frame⟩
      (.enterRead scope) ⟨update world scope .closed, Authority scope :: Scalar 10 :: frame⟩ := by
  intro step
  cases step
  rename_i live
  exact stale_safe_value_unusable world scope live

def liveWorld : World := update (extend initial) 0 .live
def closedWorld : World := update liveWorld 0 .closed

theorem zero_live : Live liveWorld [0] := by
  intro scope member
  have equal : scope = 0 := by simpa using member
  subst scope
  exact ⟨by decide, by simp [liveWorld, update]⟩

theorem acquire_and_allocate_two_views :
    Run ⟨extend initial, []⟩ [.acquire 0, .allocate 0]
      ⟨liveWorld, [Authority 0, View 0, View 0]⟩ := by
  exact .cons (.acquire _ _ _ (by decide) rfl)
    (.cons (.allocate _ _ _ zero_live) (.nil _))

theorem settle_enters_actual_action {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) :
    Run ⟨world, Pending scope :: frame⟩ [.structural, .structural, .enterRead scope]
      ⟨world, Ready scope :: Scalar 10 :: frame⟩ := by
  apply Run.cons (.unpack world (Authority scope) (ReadAction scope .linear) frame)
  apply Run.cons (.reorder _ _ _ (List.Perm.swap _ _ _))
  exact .cons (.enterRead world scope .linear frame live) (.nil _)

theorem settle_then_early_close :
    Run ⟨liveWorld, [Pending 0]⟩ [.structural, .structural, .enterRead 0, .release 0]
      ⟨closedWorld, [Scalar 0, Scalar 10]⟩ := by
  apply run_append (settle_enters_actual_action zero_live)
  exact .cons (.release _ _ _ zero_live (by simp [Stable, rootSupport, Scalar,
    Value.support, Field.support])) (.nil _)

theorem snapshot_usable_after_early_close : Live closedWorld (Scalar 10).support := by
  intro scope member
  simp [Scalar, Value.support, Field.support] at member

theorem one_shot_capture_moves_owner :
    Run ⟨liveWorld, [OwnedAction 0]⟩ [.enterRead 0, .release 0]
      ⟨closedWorld, [Scalar 0, Scalar 10]⟩ := by
  exact .cons (.enterOwned _ _ _ zero_live)
    (.cons (.release _ _ _ zero_live (by simp [Stable, rootSupport, Scalar,
      Value.support, Field.support])) (.nil _))

theorem moved_capture_can_close_with_independent_active_backing :
    Opening (.stored ⟨[.authority 0], [], .linear⟩ []) (.active [.authority 0] [] []) ∧
      Step ⟨liveWorld, [Authority 0]⟩ (.release 0) ⟨closedWorld, [Scalar 0]⟩ := by
  exact ⟨.host _ _ rfl, .release _ _ _ zero_live (by simp [Stable, rootSupport])⟩

/-- Linearity alone cannot order an action that needs neither the scope nor its authority. -/
theorem independent_linear_action_can_follow_close :
    Run ⟨liveWorld, [Authority 0, IndependentAction]⟩
      [.release 0, .structural, .enterIndependent]
      ⟨closedWorld, [Scalar 1, Scalar 0]⟩ := by
  apply Run.cons (Step.release _ _ _ zero_live (by
    simp [Stable, rootSupport, IndependentAction, Value.support, Closure.support, support]))
  apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
  exact .cons (Step.enterIndependent _ _) (.nil _)

theorem affine_view_capture_can_discard :
    Step ⟨liveWorld, [Value.action ⟨[.affineView 0], [], .affine⟩, Authority 0]⟩
      .structural ⟨liveWorld, [Authority 0]⟩ := by
  apply Step.drop
  · change Permits (captureUsage [.affineView 0]) .affine
    decide
  · rfl

theorem linear_owner_capture_cannot_discard :
    (OwnedAction 0).usage.weakens = false ∧ (OwnedAction 0).usage.contracts = false := by
  decide

/-- Repeated entry duplicates only the unrestricted View capture, never Authority. -/
theorem reusable_read_step {world : World} {scope : Nat} {frame : List Value}
    (live : Live world [scope]) :
    Run ⟨world, ReadAction scope .unrestricted :: Authority scope :: frame⟩
      [.structural, .structural, .enterRead scope, .structural]
      ⟨world, ReadAction scope .unrestricted :: Authority scope :: Scalar 10 :: frame⟩ := by
  apply Run.cons (Step.clone world (ReadAction scope .unrestricted) _
    (read_action_checked _ _) rfl)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
  apply Run.cons (Step.enterRead world scope .unrestricted _ live)
  exact .cons (Step.reorder _ _ _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
    (List.Perm.swap _ _ _))) (.nil _)

theorem unrestricted_capture_replays_twice :
    Run ⟨liveWorld, [ReadAction 0 .unrestricted, Authority 0]⟩
      ([.structural, .structural, .enterRead 0, .structural] ++
       [.structural, .structural, .enterRead 0, .structural])
      ⟨liveWorld, [ReadAction 0 .unrestricted, Authority 0, Scalar 10, Scalar 10]⟩ :=
  run_append (reusable_read_step zero_live) (reusable_read_step zero_live)

/-- K_next is reconstructed from the same moved Authority and a reusable View. -/
theorem consuming_receiver_returns_successor {world : World} {scope : Nat}
    (live : Live world [scope]) :
    Run ⟨world, [Receiver scope, ReadAction scope .unrestricted]⟩
      [.structural, .structural, .enterRead scope, .structural, .structural]
      ⟨world, [Receiver scope, Scalar 10]⟩ := by
  apply Run.cons (Step.unpack world (Authority scope) (View scope) _)
  apply Run.cons (Step.reorder _ _ _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
    (List.Perm.swap _ _ _)))
  apply Run.cons (Step.enterRead world scope .unrestricted _ live)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
  exact .cons (Step.pack world (Authority scope) (View scope) _) (.nil _)

def beforeCompletion : Config :=
  ⟨liveWorld, [ReadAction 0 .unrestricted, Authority 0, Scalar 10, Scalar 10, View 0]⟩

theorem create_and_replay :
    Run ⟨extend initial, []⟩
      ([.acquire 0, .allocate 0, .structural, .structural] ++
       [.structural, .structural, .enterRead 0, .structural] ++
       [.structural, .structural, .enterRead 0, .structural]) beforeCompletion := by
  apply run_append
    (run_append acquire_and_allocate_two_views
      (.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
        (.cons (Step.captureRead _ 0 .unrestricted _) (.nil _))))
  exact run_append (reusable_read_step zero_live) (reusable_read_step zero_live)

def completionEvents : List Event :=
  [.structural, .structural, .structural, .structural, .structural,
   .structural, .structural, .enterRead 0, .release 0]

theorem create_completion_settle_close :
    Run beforeCompletion completionEvents
      ⟨closedWorld, [Scalar 0, Scalar 10, Scalar 10, Scalar 10]⟩ := by
  apply Run.cons (Step.drop _ (ReadAction 0 .unrestricted) _ (read_action_checked _ _) rfl)
  apply Run.cons (Step.reorder _ _ _ (show
    [Authority 0, Scalar 10, Scalar 10, View 0].Perm
      [View 0, Authority 0, Scalar 10, Scalar 10] by decide))
  apply Run.cons (Step.captureRead _ 0 .linear _)
  apply Run.cons (Step.reorder _ _ _ (List.Perm.swap _ _ _))
  apply Run.cons (Step.pack _ (Authority 0) (ReadAction 0 .linear) _)
  apply run_append (settle_enters_actual_action zero_live)
  exact .cons (Step.release _ _ _ zero_live (by
    simp [Stable, rootSupport, Scalar, Value.support, Field.support])) (.nil _)

theorem connected_example_valid :
    Valid ⟨closedWorld, [Scalar 0, Scalar 10, Scalar 10, Scalar 10]⟩ := by
  apply run_preserves_valid (run_append create_and_replay create_completion_settle_close)
  constructor
  · intro scope member
    simp [rootSupport] at member
  · exact List.Pairwise.nil

#print axioms weakening_ownerless
#print axioms step_authority_accounting
#print axioms run_authority_origin
#print axioms release_preserves_supported_frame
#print axioms retained_action_prevents_release
#print axioms settle_then_early_close
#print axioms unrestricted_capture_replays_twice
#print axioms consuming_receiver_returns_successor
#print axioms step_preserves_valid
#print axioms independent_linear_action_can_follow_close
#print axioms connected_example_valid
#print axioms retirement_requires_actual_completion_entry
#print axioms step_establishes_phase_chi

end QualifiedCaptureExecution

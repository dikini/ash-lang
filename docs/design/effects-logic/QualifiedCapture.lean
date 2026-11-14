import ExplicitTokenDemand

/-!
Finite qualified capture and fresh activation experiment for the governing
`qualified-capture-and-fresh-authority.md`. Actual captured fields, latent body
demands, type names, retained support and active closure backing are distinct.

The concrete scope atoms here instantiate the larger symbolic support design;
there is no Ash extraction, type-formal/evidence projection inference, native
allocation implementation or source/Core simulation in this file. Native
authority is an ideal admitted primitive value, not an ordinary address wrapper.
-/

namespace QualifiedCapture

open ExplicitTokenDemand

def Permits (offered requested : Usage) : Prop :=
  (requested.weakens = true → offered.weakens = true) ∧
  (requested.contracts = true → offered.contracts = true)

instance (offered requested : Usage) : Decidable (Permits offered requested) := by
  unfold Permits
  infer_instance

def meet : Usage → Usage → Usage
  | .linear, _ | _, .linear => .linear
  | .affine, _ | _, .affine => .affine
  | .unrestricted, .unrestricted => .unrestricted

theorem permits_meet (left right requested : Usage) :
    Permits (meet left right) requested ↔
      Permits left requested ∧ Permits right requested := by
  cases left <;> cases right <;> cases requested <;> decide

inductive Field where
  | scalar (value : Nat)
  | view (scope : Nat)
  | affineView (scope : Nat)
  | authority (scope : Nat)
  deriving DecidableEq, Repr

def Field.usage : Field → Usage
  | .scalar _ | .view _ => .unrestricted
  | .affineView _ => .affine
  | .authority _ => .linear

def Field.support : Field → List Nat
  | .scalar _ => []
  | .view scope | .affineView scope | .authority scope => [scope]

def Field.owners : Field → List Nat
  | .authority scope => [scope]
  | _ => []

def Field.rename (rename : Nat → Nat) : Field → Field
  | .scalar value => .scalar value
  | .view scope => .view (rename scope)
  | .affineView scope => .affineView (rename scope)
  | .authority scope => .authority (rename scope)

def captureUsage : List Field → Usage
  | [] => .unrestricted
  | field :: rest => meet field.usage (captureUsage rest)

def support (fields : List Field) : List Nat := fields.flatMap Field.support
def owners (fields : List Field) : List Nat := fields.flatMap Field.owners

theorem capture_permissions {fields : List Field} {requested : Usage}
    (bounded : Permits (captureUsage fields) requested) {field : Field}
    (retained : field ∈ fields) : Permits field.usage requested := by
  induction fields with
  | nil => simp at retained
  | cons head tail ih =>
      rw [captureUsage, permits_meet] at bounded
      rcases List.mem_cons.mp retained with equal | member
      · subst field
        exact bounded.1
      · exact ih bounded.2 member

theorem linear_capture_forces_linear {fields : List Field} {scope : Nat} {q : Usage}
    (retained : Field.authority scope ∈ fields) (bounded : Permits (captureUsage fields) q) :
    q = .linear := by
  have bound := capture_permissions bounded retained
  cases q <;> simp_all [Permits, Field.usage, Usage.weakens, Usage.contracts]

theorem affine_capture_cannot_contract {fields : List Field} {scope : Nat} {q : Usage}
    (retained : Field.affineView scope ∈ fields)
    (bounded : Permits (captureUsage fields) q) : q.contracts = false := by
  have bound := capture_permissions bounded retained
  cases q <;> simp_all [Permits, Field.usage, Usage.weakens, Usage.contracts]

def BodyChecked (fields : List Field) (demand : Field → Body) : Prop :=
  ∀ field ∈ fields, check field.usage (demand field) = true

/-- Closure creation moves each selected binding once, independently of latent use. -/
def creationDemand (fields : List Field) : List Nat := fields.map (fun _ ↦ 1)

theorem creation_transfers_once {fields : List Field} {count : Nat}
    (member : count ∈ creationDemand fields) : count = 1 := by
  obtain ⟨field, _, equal⟩ := List.mem_map.mp member
  exact equal.symm

theorem latent_authority_once {fields : List Field} {demand : Field → Body} {scope count : Nat}
    (checked : BodyChecked fields demand) (retained : Field.authority scope ∈ fields)
    (path : Path (demand (.authority scope)) count) : count = 1 :=
  linear_packet_each_path_once (checked _ retained) path

theorem creation_does_not_validate_latent_copy :
    creationDemand [.authority 0] = [1] ∧
      check .linear (.seq .use .use) = false := by decide

structure Binding where
  id : Nat
  value : Field
  deriving DecidableEq, Repr

/-- Selection partitions binding identities; it is not arbitrary field-list construction. -/
structure CaptureSplit (source selected outside : List Binding) : Prop where
  partition : source.Perm (selected ++ outside)
  unique : (source.map Binding.id).Nodup

theorem capture_selection_unique {source selected outside : List Binding}
    (split : CaptureSplit source selected outside) :
    (selected.map Binding.id).Nodup ∧ (outside.map Binding.id).Nodup ∧
      ∀ id ∈ selected.map Binding.id, id ∉ outside.map Binding.id := by
  have unique := (split.partition.map Binding.id).nodup_iff.mp split.unique
  rw [List.map_append, List.nodup_append] at unique
  exact ⟨unique.1, unique.2.1, fun id left right ↦ unique.2.2 id left id right rfl⟩

theorem capture_selection_conserves_owners {source selected outside : List Binding}
    (split : CaptureSplit source selected outside) :
    (owners (source.map Binding.value)).Perm
      (owners (selected.map Binding.value) ++ owners (outside.map Binding.value)) := by
  have conserved := (split.partition.map Binding.value).flatMap_right Field.owners
  simpa only [owners, List.map_append, List.flatMap_append] using conserved

def BindingBodiesChecked (selected : List Binding) (demand : Nat → Body) : Prop :=
  ∀ binding ∈ selected, check binding.value.usage (demand binding.id) = true

theorem selected_linear_latent_once {selected : List Binding} {demand : Nat → Body}
    (checked : BindingBodiesChecked selected demand) {binding : Binding}
    (member : binding ∈ selected) (linear : binding.value.usage = .linear) {count : Nat}
    (path : Path (demand binding.id) count) : count = 1 := by
  have accepted := checked binding member
  rw [linear] at accepted
  exact linear_packet_each_path_once accepted path

inductive Ty where
  | unit
  | authority (scope : Nat)
  | view (scope : Nat)
  | pair (left right : Ty)
  | callable (q : Usage) (retained : List Nat) (domain result : Ty)
      (requirements transitions : List Nat)
  deriving DecidableEq, Repr

def Ty.support : Ty → List Nat
  | .unit => []
  | .authority scope | .view scope => [scope]
  | .pair left right => left.support ++ right.support
  | .callable _ retained _ _ _ _ => retained

def Ty.names : Ty → List Nat
  | .unit => []
  | .authority scope | .view scope => [scope]
  | .pair left right => left.names ++ right.names
  | .callable _ retained domain result requirements transitions =>
      retained ++ domain.names ++ result.names ++ requirements ++ transitions

def Ty.rename (rename : Nat → Nat) : Ty → Ty
  | .unit => .unit
  | .authority scope => .authority (rename scope)
  | .view scope => .view (rename scope)
  | .pair left right => .pair (left.rename rename) (right.rename rename)
  | .callable q retained domain result requirements transitions =>
      .callable q (retained.map rename) (domain.rename rename) (result.rename rename)
        (requirements.map rename) (transitions.map rename)

theorem support_substitution (type : Ty) (rename : Nat → Nat) :
    (type.rename rename).support = type.support.map rename := by
  induction type <;> simp_all [Ty.rename, Ty.support, List.map_append]

theorem names_substitution (type : Ty) (rename : Nat → Nat) :
    (type.rename rename).names = type.names.map rename := by
  induction type <;> simp_all [Ty.rename, Ty.names, List.map_append]

theorem retained_support_is_named (type : Ty) : type.support ⊆ type.names := by
  induction type with
  | unit => exact List.Subset.refl _
  | authority _ => exact List.Subset.refl _
  | view _ => exact List.Subset.refl _
  | pair left right leftIH rightIH =>
      intro scope member
      rcases List.mem_append.mp member with member | member
      · exact List.mem_append_left _ (leftIH member)
      · exact List.mem_append_right _ (rightIH member)
  | callable q retained domain result requirements transitions =>
      intro scope member
      simp only [Ty.names, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl member)))

theorem closed_code_with_linear_domain (scope : Nat) :
    (Ty.callable .unrestricted [] (.authority scope) .unit [] []).support = [] ∧
      scope ∈ (Ty.callable .unrestricted [] (.authority scope) .unit [] []).names := by
  simp [Ty.support, Ty.names]

inductive Phase where
  | unissued | live | closed
  deriving DecidableEq, Repr

structure World where
  next : Nat
  phase : Nat → Phase

def initial : World := ⟨0, fun _ ↦ .unissued⟩

def update (world : World) (scope : Nat) (phase : Phase) : World :=
  ⟨world.next, fun other ↦ if other = scope then phase else world.phase other⟩

def extend (world : World) : World :=
  ⟨world.next + 1, fun scope ↦ if scope = world.next then .unissued else world.phase scope⟩

def Live (world : World) (scopes : List Nat) : Prop :=
  ∀ scope ∈ scopes, scope < world.next ∧ world.phase scope = .live

def Retains (fields : List Field) (scope : Nat) : Prop := scope ∈ support fields

def Stable (scopes : List Nat) (retired : Nat) : Prop := retired ∉ scopes

theorem live_append (world : World) (left right : List Nat) :
    Live world (left ++ right) ↔ Live world left ∧ Live world right := by
  constructor
  · intro live
    exact ⟨fun scope member ↦ live scope (List.mem_append_left _ member),
      fun scope member ↦ live scope (List.mem_append_right _ member)⟩
  · rintro ⟨leftLive, rightLive⟩ scope member
    rcases List.mem_append.mp member with member | member
    · exact leftLive scope member
    · exact rightLive scope member

theorem live_update_frame {world : World} {scopes : List Nat} {retired : Nat}
    (before : Live world scopes) (stable : Stable scopes retired) :
    Live (update world retired .closed) scopes := by
  intro scope retained
  have facts := before scope retained
  have distinct : scope ≠ retired := by
    intro equal
    subst scope
    exact stable retained
  exact ⟨facts.1, by simp [update, distinct, facts.2]⟩

theorem dependent_frame_blocks_retirement {scopes : List Nat} {retired : Nat}
    (retained : retired ∈ scopes) : ¬ Stable scopes retired := by
  exact fun stable ↦ stable retained

theorem stale_safe_value_unusable (world : World) (scope : Nat) :
    ¬ Live (update world scope .closed) [scope] := by
  intro usable
  have facts := usable scope (by simp)
  simp [update] at facts

theorem fresh_outside_history (world : World) {old : Nat} (issued : old < world.next) :
    old ≠ world.next := by omega

theorem fresh_is_unissued (world : World) :
    (extend world).phase world.next = .unissued := by simp [extend]

theorem extend_preserves_old (world : World) {old : Nat} (issued : old < world.next) :
    (extend world).phase old = world.phase old := by
  simp [extend, fresh_outside_history world issued]

theorem repeated_and_nested_opening_distinct (world : World) :
    world.next ≠ (extend world).next ∧
      (extend world).next ≠ (extend (extend world)).next := by
  simp only [extend]
  omega

/-- A captured substitution is a value; opening another binder cannot mutate it. -/
structure Snapshot where
  staticScope : Nat
  activation : Nat

def Snapshot.resolve (snapshot : Snapshot) (scope : Nat) : Nat :=
  if scope = snapshot.staticScope then snapshot.activation else scope

theorem captured_scope_not_rebound (site : Nat) (world : World) :
    (Snapshot.mk site world.next).resolve site = world.next ∧
      (Snapshot.mk site (extend world).next).resolve site ≠ world.next := by
  simp [Snapshot.resolve, extend]

inductive PhaseStep : World → Nat → Phase → World → Prop where
  | acquire (world : World) (scope : Nat) :
      scope < world.next → world.phase scope = .unissued →
      PhaseStep world scope .live (update world scope .live)
  | release (world : World) (scope : Nat) :
      scope < world.next → world.phase scope = .live →
      PhaseStep world scope .closed (update world scope .closed)

theorem live_cannot_reacquire {world after : World} {scope : Nat}
    (live : world.phase scope = .live) : ¬ PhaseStep world scope .live after := by
  intro step
  cases step with
  | acquire _ unissued => simp [live] at unissued

theorem closed_cannot_reactivate {world after : World} {scope : Nat}
    (closed : world.phase scope = .closed) : ¬ PhaseStep world scope .live after := by
  intro step
  cases step with
  | acquire _ unissued => simp [closed] at unissued

theorem unopened_scope_cannot_acquire {after : World} {scope : Nat} :
    ¬ PhaseStep initial scope .live after := by
  intro step
  cases step with
  | acquire issued _ => exact Nat.not_lt_zero scope issued

structure Closure where
  captures : List Field
  storage : List Nat
  q : Usage
  deriving DecidableEq, Repr

def Closure.support (closure : Closure) : List Nat :=
  QualifiedCapture.support closure.captures ++ closure.storage

def Closure.Checked (closure : Closure) : Prop := Permits (captureUsage closure.captures) closure.q

inductive Position where
  | stored (closure : Closure) (outside : List Field)
  | active (fields outside : List Field) (backing : List Nat)

def Position.owners : Position → List Nat
  | .stored closure outside =>
      QualifiedCapture.owners closure.captures ++ QualifiedCapture.owners outside
  | .active fields outside _ => QualifiedCapture.owners fields ++ QualifiedCapture.owners outside

/-- Resident storage stays protected. The bounded host route has empty native backing. -/
inductive Opening : Position → Position → Prop where
  | resident (closure : Closure) (outside : List Field) :
      Opening (.stored closure outside) (.active closure.captures outside closure.storage)
  | host (closure : Closure) (outside : List Field) :
      closure.storage = [] →
      Opening (.stored closure outside) (.active closure.captures outside [])

theorem opening_conserves_usable_authority {before after : Position}
    (opening : Opening before after) : after.owners = before.owners := by
  cases opening <;> rfl

theorem opening_preserves_unique_authority {before after : Position}
    (opening : Opening before after) (unique : before.owners.Nodup) : after.owners.Nodup := by
  simpa only [opening_conserves_usable_authority opening] using unique

theorem opening_preserves_backing {closure : Closure} {outside fields rest : List Field}
    {backing : List Nat}
    (opening : Opening (.stored closure outside) (.active fields rest backing)) :
    fields = closure.captures ∧ rest = outside ∧ backing = closure.storage := by
  cases opening with
  | resident => exact ⟨rfl, rfl, rfl⟩
  | host _ _ empty => exact ⟨rfl, rfl, empty.symm⟩

theorem active_backing_cannot_close {closure : Closure} {outside fields rest : List Field}
    {backing : List Nat} {scope : Nat}
    (opening : Opening (.stored closure outside) (.active fields rest backing))
    (retained : scope ∈ closure.storage) : ¬ Stable backing scope := by
  rw [(opening_preserves_backing opening).2.2]
  exact dependent_frame_blocks_retirement retained

theorem outside_linear_field_does_not_restrict_capture (scope : Nat) :
    Permits (captureUsage [Field.view scope]) .unrestricted ∧
      captureUsage [Field.authority scope, .view scope] = .linear := by
  simp [Permits, captureUsage, Field.usage, meet, Usage.weakens, Usage.contracts]

structure Change where
  scope : Nat
  before : Phase
  after : Phase
  deriving DecidableEq, Repr

/-- Apartness is retained even when two entries happen to have equal endpoints. -/
structure Chi where
  changes : List Change
  apart : List (Nat × Nat)
  deriving DecidableEq, Repr

def Chi.rename (rename : Nat → Nat) (chi : Chi) : Chi :=
  ⟨chi.changes.map (fun change ↦ {change with scope := rename change.scope}),
    chi.apart.map (fun pair ↦ (rename pair.1, rename pair.2))⟩

def Chi.Coherent (chi : Chi) : Prop :=
  (∀ left ∈ chi.changes, ∀ right ∈ chi.changes,
    left.scope = right.scope → left.before = right.before ∧ left.after = right.after) ∧
  ∀ pair ∈ chi.apart, pair.1 ≠ pair.2

def Chi.names (chi : Chi) : List Nat :=
  chi.changes.map Change.scope ++ chi.apart.flatMap (fun pair ↦ [pair.1, pair.2])

theorem coherent_substitution_of_injective {chi : Chi} (coherent : chi.Coherent)
    {rename : Nat → Nat} (injective : ∀ left right, rename left = rename right → left = right) :
    (chi.rename rename).Coherent := by
  constructor
  · intro left leftMember right rightMember equal
    dsimp only [Chi.rename] at leftMember rightMember
    obtain ⟨oldLeft, originalLeft, rfl⟩ := List.mem_map.mp leftMember
    obtain ⟨oldRight, originalRight, rfl⟩ := List.mem_map.mp rightMember
    exact coherent.1 oldLeft originalLeft oldRight originalRight (injective _ _ equal)
  · intro pair member equal
    dsimp only [Chi.rename] at member
    obtain ⟨old, original, rfl⟩ := List.mem_map.mp member
    exact coherent.2 old original (injective _ _ equal)

theorem scope_aliasing_can_destroy_owner_uniqueness :
    (owners [.authority 0, .authority 1]).Nodup ∧
      ¬ (owners ([Field.authority 0, .authority 1].map (Field.rename (fun _ ↦ 7)))).Nodup := by
  decide

theorem distinct_binding_ids_do_not_prove_distinct_authority :
    ([Binding.mk 0 (.authority 7), Binding.mk 1 (.authority 7)].map Binding.id).Nodup ∧
      ¬ (owners [.authority 7, .authority 7]).Nodup := by decide

def conflicting : Chi :=
  ⟨[⟨0, .live, .closed⟩, ⟨1, .live, .live⟩], []⟩

theorem aliasing_retire_and_keep_live_rejected :
    ¬ (conflicting.rename (fun _ ↦ 7)).Coherent := by
  intro coherent
  have impossible := coherent.1 ⟨7, .live, .closed⟩ (by decide)
    ⟨7, .live, .live⟩ (by decide) rfl
  cases impossible.2

def separateAcquires : Chi :=
  ⟨[⟨0, .unissued, .live⟩, ⟨1, .unissued, .live⟩], [(0, 1)]⟩

theorem aliasing_equal_endpoint_acquires_still_rejected :
    ¬ (separateAcquires.rename (fun _ ↦ 7)).Coherent := by
  intro coherent
  exact coherent.2 (7, 7) (by decide) rfl

theorem acquired_phase_rejects_second_issue {world middle after : World} {scope : Nat}
    (first : PhaseStep world scope .live middle) :
    ¬ PhaseStep middle scope .live after := by
  cases first
  apply live_cannot_reacquire
  simp [update]

/-- A first-class callable record retains its transition and its lexical names. -/
structure CallableContract where
  type : Ty
  transition : Chi

def CallableContract.names (contract : CallableContract) : List Nat :=
  contract.type.names ++ contract.transition.names

def CallableContract.rename (rename : Nat → Nat) (contract : CallableContract) :
    CallableContract := ⟨contract.type.rename rename, contract.transition.rename rename⟩

theorem dormant_contract_can_name_scope_without_retaining_it :
    (Ty.callable .unrestricted [] .unit (.authority 0) [] [0]).support = [] ∧
      0 ∈ (CallableContract.mk (.callable .unrestricted [] .unit (.authority 0) [] [0])
        ⟨[⟨0, .unissued, .live⟩], []⟩).names := by
  simp [Ty.support, CallableContract.names, Ty.names, Chi.names]

/-- Lexical projection forgets visibility, never restores an outside incoming phase. -/
def projectPhase (world : World) (localScope queried : Nat) : Option Phase :=
  if queried = localScope then none else some (world.phase queried)

def ExitAllowed (world : World) (scope : Nat) (outward : Ty) (held : List Nat) : Prop :=
  (world.phase scope = .unissued ∨ world.phase scope = .closed) ∧
    scope ∉ outward.names ∧ scope ∉ held

theorem scope_exit_keeps_actual_outer_phase (world : World) {localScope outer : Nat}
    (distinct : outer ≠ localScope) :
    projectPhase world localScope outer = some (world.phase outer) := by
  simp [projectPhase, distinct]

theorem inner_scope_does_not_reset_closed_outer :
    ExitAllowed (extend (update (extend initial) 0 .closed)) 1 .unit [] ∧
      projectPhase (extend (update (extend initial) 0 .closed)) 1 0 = some .closed := by
  constructor
  · simp [ExitAllowed, Ty.names, extend, update, initial]
  · simp [projectPhase, extend, update, initial]

theorem empty_retained_support_does_not_allow_named_scope_escape :
    let dormant := Ty.callable .unrestricted [] .unit (.authority 0) [] [0]
    dormant.support = [] ∧ ¬ ExitAllowed (extend initial) 0 dormant [] := by
  simp [Ty.support, ExitAllowed, Ty.names]

#print axioms capture_permissions
#print axioms latent_authority_once
#print axioms names_substitution
#print axioms live_update_frame
#print axioms repeated_and_nested_opening_distinct
#print axioms opening_preserves_unique_authority
#print axioms active_backing_cannot_close
#print axioms capture_selection_conserves_owners
#print axioms coherent_substitution_of_injective
#print axioms aliasing_equal_endpoint_acquires_still_rejected

end QualifiedCapture

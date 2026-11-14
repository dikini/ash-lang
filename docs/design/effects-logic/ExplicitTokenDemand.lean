import ExplicitTokenProtocol

/-!
The per-binder demand algebra of the bounded product subset.

Zero/one/many counts saturate at two. Sequential composition adds demands;
alternative branches take the minimum and maximum. The proof relates this
computed summary to every normal syntactic path, including both alternatives.
It does not identify Ash source/Core syntax with this grammar, model divergence,
or justify an implicit control transfer that abandons a linear context.
-/

namespace ExplicitTokenDemand

open ExplicitTokenProtocol

inductive Usage where
  | linear | affine | unrestricted
  deriving DecidableEq, Repr

def Usage.allows : Usage → Nat → Prop
  | .linear, count => count = 1
  | .affine, count => count ≤ 1
  | .unrestricted, _ => True

def Usage.weakens : Usage → Bool
  | .linear => false
  | .affine | .unrestricted => true

def Usage.contracts : Usage → Bool
  | .linear | .affine => false
  | .unrestricted => true

def saturate (count : Nat) : Nat := min count 2

theorem saturate_add (left right : Nat) :
    saturate (left + right) = saturate (saturate left + saturate right) := by
  unfold saturate
  omega

structure Demand where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

inductive Body where
  | skip
  | use
  | seq (left right : Body)
  | choice (left right : Body)
  deriving DecidableEq, Repr

def summary : Body → Demand
  | .skip => ⟨0, 0⟩
  | .use => ⟨1, 1⟩
  | .seq left right =>
      ⟨saturate ((summary left).low + (summary right).low),
       saturate ((summary left).high + (summary right).high)⟩
  | .choice left right =>
      ⟨min (summary left).low (summary right).low,
       max (summary left).high (summary right).high⟩

/-- A path chooses one alternative and executes both parts of a sequence. -/
inductive Path : Body → Nat → Prop where
  | skip : Path .skip 0
  | use : Path .use 1
  | seq {left right : Body} {leftCount rightCount : Nat} :
      Path left leftCount → Path right rightCount →
      Path (.seq left right) (leftCount + rightCount)
  | left {left right : Body} {count : Nat} :
      Path left count → Path (.choice left right) count
  | right {left right : Body} {count : Nat} :
      Path right count → Path (.choice left right) count

theorem path_in_summary {body : Body} {count : Nat} (path : Path body count) :
    (summary body).low ≤ saturate count ∧ saturate count ≤ (summary body).high := by
  induction path with
  | skip => decide
  | use => decide
  | @seq left right leftCount rightCount _ _ leftIH rightIH =>
      simp only [summary]
      rw [saturate_add]
      unfold saturate at *
      omega
  | left _ ih =>
      simp only [summary]
      omega
  | right _ ih =>
      simp only [summary]
      omega

/-- Both computed endpoints are realized: neither is a merely conservative guess. -/
theorem summary_endpoints (body : Body) :
    (∃ count, Path body count ∧ saturate count = (summary body).low) ∧
    (∃ count, Path body count ∧ saturate count = (summary body).high) := by
  induction body with
  | skip => exact ⟨⟨0, .skip, rfl⟩, ⟨0, .skip, rfl⟩⟩
  | use => exact ⟨⟨1, .use, rfl⟩, ⟨1, .use, rfl⟩⟩
  | seq left right leftIH rightIH =>
      constructor
      · obtain ⟨l, lp, le⟩ := leftIH.1
        obtain ⟨r, rp, re⟩ := rightIH.1
        refine ⟨l + r, .seq lp rp, ?_⟩
        change saturate (l + r) = saturate ((summary left).low + (summary right).low)
        rw [saturate_add, le, re]
      · obtain ⟨l, lp, le⟩ := leftIH.2
        obtain ⟨r, rp, re⟩ := rightIH.2
        refine ⟨l + r, .seq lp rp, ?_⟩
        change saturate (l + r) = saturate ((summary left).high + (summary right).high)
        rw [saturate_add, le, re]
  | choice left right leftIH rightIH =>
      constructor
      · by_cases order : (summary left).low ≤ (summary right).low
        · obtain ⟨count, path, equal⟩ := leftIH.1
          exact ⟨count, .left path, by simpa only [summary, Nat.min_eq_left order] using equal⟩
        · obtain ⟨count, path, equal⟩ := rightIH.1
          have reverse : (summary right).low ≤ (summary left).low := by omega
          exact ⟨count, .right path, by simpa only [summary, Nat.min_eq_right reverse] using equal⟩
      · by_cases order : (summary left).high ≤ (summary right).high
        · obtain ⟨count, path, equal⟩ := rightIH.2
          exact ⟨count, .right path, by simpa only [summary, Nat.max_eq_right order] using equal⟩
        · obtain ⟨count, path, equal⟩ := leftIH.2
          have reverse : (summary right).high ≤ (summary left).high := by omega
          exact ⟨count, .left path, by simpa only [summary, Nat.max_eq_left reverse] using equal⟩

def Demand.accepts (demand : Demand) : Usage → Prop
  | .linear => demand.low = 1 ∧ demand.high = 1
  | .affine => demand.high ≤ 1
  | .unrestricted => True

instance (demand : Demand) (usage : Usage) : Decidable (demand.accepts usage) := by
  cases usage <;> unfold Demand.accepts <;> infer_instance

def check (usage : Usage) (body : Body) : Bool := decide ((summary body).accepts usage)

theorem acceptance_exact (usage : Usage) (body : Body) :
    (summary body).accepts usage ↔ ∀ count, Path body count → usage.allows count := by
  constructor
  · intro accepted count path
    have bounds := path_in_summary path
    cases usage <;> simp only [Usage.allows, Demand.accepts] at accepted ⊢
    · unfold saturate at bounds
      omega
    · unfold saturate at bounds
      omega
  · intro paths
    obtain ⟨low, lowPath, lowEqual⟩ := (summary_endpoints body).1
    obtain ⟨high, highPath, highEqual⟩ := (summary_endpoints body).2
    have lowOK := paths low lowPath
    have highOK := paths high highPath
    cases usage <;> simp only [Usage.allows, Demand.accepts] at lowOK highOK ⊢
    · simp [← lowEqual, ← highEqual, lowOK, highOK, saturate]
    · unfold saturate at highEqual
      omega

theorem check_exact (usage : Usage) (body : Body) :
    check usage body = true ↔ ∀ count, Path body count → usage.allows count := by
  simpa only [check, decide_eq_true_eq] using acceptance_exact usage body

/-- An accepted linear binding is used exactly once along every normal path. -/
theorem linear_packet_each_path_once {body : Body}
    (accepted : check .linear body = true) {count : Nat} (path : Path body count) :
    count = 1 :=
  (check_exact .linear body).mp accepted count path

theorem affine_each_path_at_most_once {body : Body}
    (accepted : check .affine body = true) {count : Nat} (path : Path body count) :
    count ≤ 1 :=
  (check_exact .affine body).mp accepted count path

/-- A nominal declaration may forbid permissions; it cannot grant permissions absent from fields. -/
def FieldSafe (declared : Usage) (fields : Value) : Prop :=
  (declared.weakens = true → fields.weakens = true) ∧
  (declared.contracts = true → fields.contracts = true)

instance (declared : Usage) (fields : Value) : Decidable (FieldSafe declared fields) := by
  unfold FieldSafe
  infer_instance

theorem checked_field_demands {declared : Usage} {fields : Value} {body : Body}
    (fieldSafe : FieldSafe declared fields) (accepted : check declared body = true)
    {count : Nat} (path : Path body count) : DemandOK fields count := by
  have allowed := (check_exact declared body).mp accepted count path
  cases declared with
  | linear =>
      change count = 1 at allowed
      subst count
      constructor <;> intro impossible <;> omega
  | affine =>
      change count ≤ 1 at allowed
      constructor
      · intro _
        exact fieldSafe.1 rfl
      · intro many
        omega
  | unrestricted => exact ⟨fun _ ↦ fieldSafe.1 rfl, fun _ ↦ fieldSafe.2 rfl⟩

/-- This consequence uses both the declaration/field check and the compositional body check. -/
theorem checked_token_packet_used_once {declared : Usage} {fields : Value} {body : Body}
    (hasTokens : fields.tokens ≠ []) (fieldSafe : FieldSafe declared fields)
    (accepted : check declared body = true) {count : Nat} (path : Path body count) :
    count = 1 := by
  have demand := checked_field_demands fieldSafe accepted path
  by_cases equal : count = 1
  · exact equal
  · have alternatives : count = 0 ∨ 2 ≤ count := by omega
    rcases alternatives with zero | many
    · exact False.elim (hasTokens (weakening_has_no_tokens (demand.1 zero)))
    · exact False.elim (hasTokens (contraction_has_no_tokens (demand.2 many)))

theorem linear_completion_packet_fields : FieldSafe .linear completionPacket := by decide
theorem unrestricted_completion_packet_fields_rejected :
    ¬ FieldSafe .unrestricted completionPacket := by decide

theorem compound_packet_choice_exactly_once {count : Nat}
    (path : Path (.choice .use .use) count) : count = 1 :=
  checked_token_packet_used_once (by decide) linear_completion_packet_fields (by decide) path

theorem choice_uses_one_linear_packet : check .linear (.choice .use .use) = true := by decide
theorem choice_drops_linear_packet_rejected : check .linear (.choice .use .skip) = false := by decide
theorem sequence_copies_linear_packet_rejected : check .linear (.seq .use .use) = false := by decide
theorem affine_choice_may_drop : check .affine (.choice .use .skip) = true := by decide
theorem affine_sequence_cannot_copy : check .affine (.seq .use .use) = false := by decide
theorem unrestricted_allows_many : check .unrestricted (.seq .use (.seq .use .use)) = true := by decide

#print axioms path_in_summary
#print axioms summary_endpoints
#print axioms check_exact
#print axioms linear_packet_each_path_once
#print axioms checked_token_packet_used_once

end ExplicitTokenDemand

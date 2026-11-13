import Lean

/-!
An explicit-token experiment for common-typing-judgments.md.

Owner and Access are successive ordinary nominal states of one authority.
Their pending index counts outstanding Completion values. Close consumes only
Owner(s,0); it has no frame scan, phase map, or assumed successor invariant.
The history records issued/retired identities for the proof, not read permission.
All operations below are ideal successful sequential primitives. Heap layout,
native conformance, suspension, source inference and Core translation are absent.

Finite nominal packets also check field-derived structural permissions and
branch demands. Restricted closure capture is rejected in this bounded subset.
-/

namespace ExplicitTokenProtocol

inductive Token where
  | owner (scope pending : Nat)
  | access (scope pending : Nat)
  | completion (scope : Nat)
  deriving DecidableEq, Repr

def Token.authority : Token → List Nat
  | .owner s _ | .access s _ => [s]
  | .completion _ => []

def authorities (tokens : List Token) : List Nat := tokens.flatMap Token.authority

def credit (tokens : List Token) (scope : Nat) : Nat :=
  match tokens with
  | [] => 0
  | .owner s n :: rest | .access s n :: rest =>
      (if s = scope then n else 0) + credit rest scope
  | .completion _ :: rest => credit rest scope

def debts (tokens : List Token) (scope : Nat) : Nat :=
  match tokens with
  | [] => 0
  | .completion s :: rest => (if s = scope then 1 else 0) + debts rest scope
  | _ :: rest => debts rest scope

structure State where
  next : Nat
  tokens : List Token
  views : List Nat
  retired : List Nat
  deriving DecidableEq, Repr

def initial : State := ⟨0, [], [], []⟩

structure Valid (state : State) : Prop where
  accounting : (authorities state.tokens ++ state.retired).Perm (List.range state.next)
  completion : ∀ scope, credit state.tokens scope = debts state.tokens scope
  viewsIssued : ∀ scope ∈ state.views, scope < state.next

inductive Event where
  | acquire (scope : Nat)
  | view (scope : Nat)
  | lend (scope : Nat)
  | read (scope : Nat)
  | recover (scope : Nat)
  | arm (scope : Nat)
  | settle (scope : Nat)
  | close (scope : Nat)
  | reorder
  deriving DecidableEq, Repr

inductive Step : State → Event → State → Prop where
  | acquire (state : State) :
      Step state (.acquire state.next)
        ⟨state.next + 1, .owner state.next 0 :: state.tokens, state.views, state.retired⟩
  | view (state : State) (scope : Nat) (held : scope ∈ authorities state.tokens) :
      Step state (.view scope) { state with views := scope :: state.views }
  | lend (next scope pending : Nat) (rest : List Token) (views retired : List Nat) :
      Step ⟨next, .owner scope pending :: rest, views, retired⟩ (.lend scope)
        ⟨next, .access scope pending :: rest, views, retired⟩
  | read (state : State) (scope pending : Nat)
      (view : scope ∈ state.views) (held : .access scope pending ∈ state.tokens) :
      Step state (.read scope) state
  | recover (next scope pending : Nat) (rest : List Token) (views retired : List Nat) :
      Step ⟨next, .access scope pending :: rest, views, retired⟩ (.recover scope)
        ⟨next, .owner scope pending :: rest, views, retired⟩
  | arm (next scope pending : Nat) (rest : List Token) (views retired : List Nat) :
      Step ⟨next, .owner scope pending :: rest, views, retired⟩ (.arm scope)
        ⟨next, .owner scope (pending + 1) :: .completion scope :: rest, views, retired⟩
  | settle (next scope pending : Nat) (rest : List Token) (views retired : List Nat) :
      Step ⟨next, .owner scope (pending + 1) :: .completion scope :: rest, views, retired⟩
        (.settle scope) ⟨next, .owner scope pending :: rest, views, retired⟩
  | close (next scope : Nat) (rest : List Token) (views retired : List Nat) :
      Step ⟨next, .owner scope 0 :: rest, views, retired⟩ (.close scope)
        ⟨next, rest, views, scope :: retired⟩
  | reorder (before after : State) (sameNext : before.next = after.next)
      (sameViews : before.views = after.views) (sameRetired : before.retired = after.retired)
      (tokens : before.tokens.Perm after.tokens) : Step before .reorder after

inductive Trace : State → List Event → State → Prop where
  | nil (state : State) : Trace state [] state
  | cons {before middle after : State} {event : Event} {events : List Event} :
      Step before event middle → Trace middle events after → Trace before (event :: events) after

theorem authorities_cons (token : Token) (rest : List Token) :
    authorities (token :: rest) = token.authority ++ authorities rest := rfl

theorem credit_append (left right : List Token) (scope : Nat) :
    credit (left ++ right) scope = credit left scope + credit right scope := by
  induction left with
  | nil => simp [credit]
  | cons token rest ih => cases token <;> simp [credit, ih, Nat.add_assoc]

theorem debts_append (left right : List Token) (scope : Nat) :
    debts (left ++ right) scope = debts left scope + debts right scope := by
  induction left with
  | nil => simp [debts]
  | cons token rest ih => cases token <;> simp [debts, ih, Nat.add_assoc]

theorem credit_perm {left right : List Token} (perm : left.Perm right) (scope : Nat) :
    credit left scope = credit right scope := by
  induction perm with
  | nil => rfl
  | cons token _ ih => cases token <;> simp [credit, ih]
  | swap first second rest =>
      cases first <;> cases second <;> simp [credit, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem debts_perm {left right : List Token} (perm : left.Perm right) (scope : Nat) :
    debts left scope = debts right scope := by
  induction perm with
  | nil => rfl
  | cons token _ ih => cases token <;> simp [debts, ih]
  | swap first second rest =>
      cases first <;> cases second <;> simp [debts, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem initial_valid : Valid initial := by
  exact ⟨.refl _, fun _ ↦ rfl, by simp [initial]⟩

/-- Each raw constructor establishes its successor invariant from the predecessor. -/
theorem step_preserves {before after : State} {event : Event}
    (step : Step before event after) (valid : Valid before) : Valid after := by
  cases step with
  | acquire state =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [authorities, List.flatMap_cons, Token.authority,
          List.cons_append]
        exact (valid.accounting.cons _).trans (by
          rw [List.range_succ]
          exact (List.perm_append_singleton _ _).symm)
      · intro scope
        simpa [credit, debts] using valid.completion scope
      · intro scope member
        exact Nat.lt_trans (valid.viewsIssued scope member) (Nat.lt_succ_self _)
  | view state scope held =>
      refine ⟨valid.accounting, valid.completion, ?_⟩
      intro other member
      simp only [List.mem_cons] at member
      rcases member with same | old
      · subst other
        exact List.mem_range.mp (valid.accounting.mem_iff.mp (List.mem_append_left _ held))
      · exact valid.viewsIssued other old
  | lend next scope pending rest views retired =>
      refine ⟨?_, ?_, valid.viewsIssued⟩
      · simpa [authorities, Token.authority] using valid.accounting
      · intro other
        simpa [credit, debts] using valid.completion other
  | read state scope pending view held => exact valid
  | recover next scope pending rest views retired =>
      refine ⟨?_, ?_, valid.viewsIssued⟩
      · simpa [authorities, Token.authority] using valid.accounting
      · intro other
        simpa [credit, debts] using valid.completion other
  | arm next scope pending rest views retired =>
      refine ⟨valid.accounting, ?_, valid.viewsIssued⟩
      intro other
      have old := valid.completion other
      by_cases same : scope = other <;> simp [credit, debts, same] at old ⊢ <;> omega
  | settle next scope pending rest views retired =>
      refine ⟨valid.accounting, ?_, valid.viewsIssued⟩
      intro other
      have old := valid.completion other
      by_cases same : scope = other <;> simp [credit, debts, same] at old ⊢ <;> omega
  | close next scope rest views retired =>
      refine ⟨?_, ?_, valid.viewsIssued⟩
      · have old := valid.accounting
        simp only [authorities, List.flatMap_cons, Token.authority,
          List.cons_append] at old
        exact (List.perm_middle).trans old
      · intro other
        simpa [credit, debts] using valid.completion other
  | reorder before after sameNext sameViews sameRetired tokens =>
      refine ⟨?_, ?_, ?_⟩
      · rw [← sameNext, ← sameRetired]
        exact ((List.Perm.flatMap_right Token.authority tokens).append_right _).symm.trans
          valid.accounting
      · intro scope
        exact (credit_perm tokens scope).symm.trans
          ((valid.completion scope).trans (debts_perm tokens scope))
      · simpa [← sameViews, ← sameNext] using valid.viewsIssued

theorem trace_preserves {before after : State} {events : List Event}
    (trace : Trace before events after) (valid : Valid before) : Valid after := by
  induction trace with
  | nil => exact valid
  | cons step _ ih => exact ih (step_preserves step valid)

/-- The invariant entails no duplicate authority and no alias with retired authority. -/
theorem authority_unique {state : State} (valid : Valid state) :
    (authorities state.tokens ++ state.retired).Nodup :=
  valid.accounting.nodup_iff.mpr List.nodup_range

theorem authority_issued {state : State} (valid : Valid state)
    {scope : Nat} (held : scope ∈ authorities state.tokens) : scope < state.next :=
  List.mem_range.mp (valid.accounting.mem_iff.mp (List.mem_append_left _ held))

theorem retired_no_authority {state : State} (valid : Valid state)
    {scope : Nat} (retired : scope ∈ state.retired) : scope ∉ authorities state.tokens := by
  intro held
  exact (List.nodup_append.mp (authority_unique valid)).2.2 scope held scope retired rfl

theorem access_is_authority {tokens : List Token} {scope pending : Nat}
    (held : .access scope pending ∈ tokens) : scope ∈ authorities tokens := by
  exact List.mem_flatMap.mpr ⟨_, held, by simp [Token.authority]⟩

theorem credit_zero_without_authority {tokens : List Token} {scope : Nat}
    (absent : scope ∉ authorities tokens) : credit tokens scope = 0 := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
      cases token with
      | owner s n | access s n =>
          simp only [authorities_cons, Token.authority, List.singleton_append,
            List.mem_cons, not_or] at absent
          simp [credit, Ne.symm absent.1, ih absent.2]
      | completion s =>
          exact ih (by simpa [authorities_cons, Token.authority] using absent)

/-- Read rejection uses absence of Access, not consultation of the retired history. -/
theorem stale_read_rejected {state : State} (valid : Valid state)
    {scope : Nat} (retired : scope ∈ state.retired) :
    ¬ ∃ after, Step state (.read scope) after := by
  intro ⟨after, step⟩
  cases step with
  | read _ _ _ _ held => exact retired_no_authority valid retired (access_is_authority held)

/-- Ready typestate entails no outstanding completion, including in the outside frame. -/
theorem ready_has_no_stranded_completion {next scope : Nat} {rest : List Token}
    {views retired : List Nat}
    (valid : Valid ⟨next, .owner scope 0 :: rest, views, retired⟩) :
    debts rest scope = 0 := by
  have unique := authority_unique valid
  have absent : scope ∉ authorities rest := by
    have head : (scope :: (authorities rest ++ retired)).Nodup := by
      simpa [authorities, Token.authority] using unique
    exact fun member ↦ (List.nodup_cons.mp head).1 (List.mem_append_left _ member)
  have balance := valid.completion scope
  simpa [credit, debts, credit_zero_without_authority absent] using balance.symm

theorem completion_debt_positive {tokens : List Token} {scope : Nat}
    (member : .completion scope ∈ tokens) : 0 < debts tokens scope := by
  induction tokens with
  | nil => simp at member
  | cons payload rest ih =>
      simp only [List.mem_cons] at member
      rcases member with equal | member
      · subst payload
        simp [debts]
        omega
      · have positive := ih member
        cases payload <;> simp only [debts] <;> omega

/-- The outside frame may contain other authorities, but no completion for this ready owner. -/
theorem close_frame_settled {next scope : Nat} {rest : List Token}
    {views retired : List Nat}
    (valid : Valid ⟨next, .owner scope 0 :: rest, views, retired⟩) :
    (.completion scope ∉ rest) ∧
      Valid ⟨next, rest, views, scope :: retired⟩ := by
  constructor
  · intro member
    have zero := ready_has_no_stranded_completion valid
    have positive := completion_debt_positive member
    omega
  · exact step_preserves (.close next scope rest views retired) valid

theorem duplicate_authority_invalid (next scope pending otherPending : Nat)
    (rest : List Token) (views retired : List Nat) :
    ¬ Valid ⟨next, .owner scope pending :: .access scope otherPending :: rest,
      views, retired⟩ := by
  intro valid
  have unique := authority_unique valid
  simp [authorities, Token.authority] at unique

theorem blocked_close_rejected (next scope pending : Nat) (rest : List Token)
    (views retired : List Nat) :
    ¬ ∃ after, Step ⟨next, .owner scope (pending + 1) :: rest, views, retired⟩
      (.close scope) after := by
  intro ⟨after, step⟩
  cases step

def ready : State := ⟨1, [.owner 0 0], [0], []⟩
def accessing : State := ⟨1, [.access 0 0], [0], []⟩
def blocked : State := ⟨1, [.owner 0 1, .completion 0], [0], []⟩
def closed : State := ⟨1, [], [0], [0]⟩

theorem setup : Trace initial [.acquire 0, .view 0] ready :=
  .cons (.acquire initial) (.cons (.view _ 0 (by decide)) (.nil _))

theorem ready_valid : Valid ready := trace_preserves setup initial_valid

/-- Read explicitly returns the same Access; it does not duplicate authority. -/
theorem read_cycle : Trace ready [.lend 0, .read 0, .recover 0] ready :=
  .cons (.lend 1 0 0 [] [0] [])
    (.cons (.read accessing 0 0 (by decide) (by decide))
      (.cons (.recover 1 0 0 [] [0] []) (.nil ready)))

theorem arm_settle : Trace ready [.arm 0, .settle 0] ready :=
  .cons (.arm 1 0 0 [] [0] [])
    (.cons (.settle 1 0 0 [] [0] []) (.nil ready))

theorem early_close : Trace ready [.close 0] closed :=
  .cons (.close 1 0 [] [0] []) (.nil closed)

theorem closed_still_has_view : 0 ∈ closed.views := by decide

theorem early_closed_read_rejected : ¬ ∃ after, Step closed (.read 0) after :=
  stale_read_rejected (trace_preserves early_close ready_valid) (by decide)

theorem blocked_valid : Valid blocked :=
  step_preserves (.arm 1 0 0 [] [0] []) ready_valid

theorem pending_completion_prevents_close : ¬ ∃ after, Step blocked (.close 0) after :=
  blocked_close_rejected 1 0 0 [.completion 0] [0] []

/-
Finite value/packet fragment. Pair is the field structure of a compound nominal
packet; wrapping fields cannot silently grant more structural permissions.
An affine view is an inert view whose declaration forbids contraction. Neither
kind of view is usable for read without the separately threaded Access token.
-/
inductive Value where
  | scalar (value : Nat)
  | view (scope : Nat)
  | affineView (scope : Nat)
  | token (token : Token)
  | pair (left right : Value)
  deriving DecidableEq, Repr

def Value.tokens : Value → List Token
  | .scalar _ | .view _ | .affineView _ => []
  | .token payload => [payload]
  | .pair left right => left.tokens ++ right.tokens

def Value.weakens : Value → Bool
  | .scalar _ | .view _ | .affineView _ => true
  | .token _ => false
  | .pair left right => left.weakens && right.weakens

def Value.contracts : Value → Bool
  | .scalar _ | .view _ => true
  | .affineView _ | .token _ => false
  | .pair left right => left.contracts && right.contracts

theorem weakening_has_no_tokens {value : Value} (allowed : value.weakens = true) :
    value.tokens = [] := by
  induction value with
  | scalar _ | view _ | affineView _ => rfl
  | token _ => simp [Value.weakens] at allowed
  | pair left right leftIH rightIH =>
      simp only [Value.weakens, Bool.and_eq_true] at allowed
      simp [Value.tokens, leftIH allowed.1, rightIH allowed.2]

theorem contraction_has_no_tokens {value : Value} (allowed : value.contracts = true) :
    value.tokens = [] := by
  induction value with
  | scalar _ | view _ => rfl
  | affineView _ | token _ => simp [Value.contracts] at allowed
  | pair left right leftIH rightIH =>
      simp only [Value.contracts, Bool.and_eq_true] at allowed
      simp [Value.tokens, leftIH allowed.1, rightIH allowed.2]

/-- Exact demand one is always permitted; zero needs weakening, two or more contraction. -/
def DemandOK (value : Value) (uses : Nat) : Prop :=
  (uses = 0 → value.weakens = true) ∧ (2 ≤ uses → value.contracts = true)

instance (value : Value) (uses : Nat) : Decidable (DemandOK value uses) :=
  inferInstanceAs (Decidable ((_ → _) ∧ (_ → _)))

def checkDemand (value : Value) (uses : Nat) : Bool := decide (DemandOK value uses)

theorem demand_check_exact (value : Value) (uses : Nat) :
    checkDemand value uses = true ↔ DemandOK value uses := by
  simp [checkDemand]

/-- Alternative branches each use the same incoming context; demands are not added. -/
def checkBranches (value : Value) (leftUses rightUses : Nat) : Bool :=
  checkDemand value leftUses && checkDemand value rightUses

theorem branch_check_exact (value : Value) (leftUses rightUses : Nat) :
    checkBranches value leftUses rightUses = true ↔
      DemandOK value leftUses ∧ DemandOK value rightUses := by
  simp [checkBranches, demand_check_exact]

/-- The initial implementation subset admits captures only with both permissions. -/
def checkCapture (value : Value) : Bool := value.weakens && value.contracts

theorem capture_check_has_no_tokens {value : Value} (accepted : checkCapture value = true) :
    value.tokens = [] := by
  have both : value.weakens = true ∧ value.contracts = true := by
    simpa only [checkCapture, Bool.and_eq_true] using accepted
  exact weakening_has_no_tokens both.1

def completionPacket : Value :=
  .pair (.token (.owner 0 1)) (.pair (.token (.completion 0)) (.view 0))

theorem compound_fields_are_linear :
    completionPacket.weakens = false ∧ completionPacket.contracts = false := by decide

theorem compound_once_each_branch : checkBranches completionPacket 1 1 = true := by decide
theorem compound_drop_branch_rejected : checkBranches completionPacket 1 0 = false := by decide
theorem compound_copy_rejected : checkDemand completionPacket 2 = false := by decide
theorem compound_capture_rejected : checkCapture completionPacket = false := by decide
theorem affine_capture_rejected : checkCapture (.affineView 0) = false := by decide
theorem unrestricted_capture_accepted : checkCapture (.pair (.view 0) (.scalar 7)) = true := by decide

#print axioms trace_preserves
#print axioms ready_has_no_stranded_completion
#print axioms stale_read_rejected
#print axioms branch_check_exact
#print axioms capture_check_has_no_tokens

end ExplicitTokenProtocol

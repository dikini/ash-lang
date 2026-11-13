import Lean

/-!
A small independent model of certificate transport for capture. Authority and
opaque component state are tracked; Ash syntax, lifetime, effects, cleanup,
resource creation and replay are not. State is unchanged by capture; authority
and principal indices are rebased. Access transport is a separate premise scoped
to the certificate's claims, not inferred from identity or subject liveness.
-/

namespace GenericTransport

inductive Holder (Frame Cap : Type) where
  | frame (id : Frame)
  | capture (id : Cap)
  | outside
  deriving DecidableEq, Repr

structure World (Owner Frame Cap State Principal : Type) where
  holder : Owner → Option (Holder Frame Cap)
  state : Owner → Option State
  access : Principal → Owner → Prop

def rebase {Frame Cap : Type} (selected : Frame → Bool) (k : Cap) :
    Holder Frame Cap → Holder Frame Cap
  | .frame f => if selected f then .capture k else .frame f
  | h => h

def capture {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (postAccess : Principal → Owner → Prop)
    (w : World Owner Frame Cap State Principal) :
    World Owner Frame Cap State Principal :=
  { w with
    holder := fun o ↦ (w.holder o).map (rebase selected k)
    access := postAccess }

structure Claim (Owner Frame Cap State Principal : Type) where
  subject : Owner
  principal : Principal
  authority : Holder Frame Cap
  invariant : State → Prop

def Claim.valid {Owner Frame Cap State Principal : Type}
    (w : World Owner Frame Cap State Principal)
    (c : Claim Owner Frame Cap State Principal) : Prop :=
  w.holder c.subject = some c.authority ∧
  w.access c.principal c.subject ∧
  ∃ s, w.state c.subject = some s ∧ c.invariant s

def Claim.rebase {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap) (principalMap : Principal → Principal)
    (c : Claim Owner Frame Cap State Principal) : Claim Owner Frame Cap State Principal :=
  { c with authority := GenericTransport.rebase selected k c.authority
           principal := principalMap c.principal }

/-- Only access, which need not follow from the owner map, is assumed. -/
def AccessTransport {Owner Frame Cap State Principal : Type}
    (pre post : World Owner Frame Cap State Principal)
    (principalMap : Principal → Principal)
    (claims : List (Claim Owner Frame Cap State Principal)) : Prop :=
  ∀ c, c ∈ claims → pre.access c.principal c.subject →
    post.access (principalMap c.principal) c.subject

def Certificate {Owner Frame Cap State Principal : Type}
    (w : World Owner Frame Cap State Principal)
    (claims : List (Claim Owner Frame Cap State Principal)) : Prop :=
  ∀ c, c ∈ claims → c.valid w

/-- Rebuild the certificate without assuming post-transfer certificate validity. -/
theorem certificate_transport {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap) (postAccess : Principal → Owner → Prop)
    (principalMap : Principal → Principal)
    (w : World Owner Frame Cap State Principal)
    (claims : List (Claim Owner Frame Cap State Principal))
    (valid : Certificate w claims)
    (rights : AccessTransport w (capture selected k postAccess w) principalMap claims) :
    Certificate (capture selected k postAccess w)
      (claims.map (Claim.rebase selected k principalMap)) := by
  intro c member
  obtain ⟨old, inClaims, rfl⟩ := List.mem_map.mp member
  obtain ⟨authority, access, s, state, invariant⟩ := valid old inClaims
  refine ⟨?_, rights old inClaims access, s, state, invariant⟩
  simp [capture, Claim.rebase, authority]

/-- One possible fine-grained policy keeps the supplied access relation and
principal names fixed while moving ownership. This derives the local transport
premise; it does not establish the validity or lifetime of those rights. -/
theorem certificate_transport_with_fixed_access {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap State Principal)
    (claims : List (Claim Owner Frame Cap State Principal))
    (valid : Certificate w claims) :
    Certificate (capture selected k w.access w)
      (claims.map (Claim.rebase selected k id)) := by
  apply certificate_transport selected k w.access id w claims valid
  intro _ _ access
  exact access

/-- A subject held outside the capture keeps its holder verbatim. -/
theorem outside_holder_unchanged {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap) (postAccess : Principal → Owner → Prop)
    (w : World Owner Frame Cap State Principal) (o : Owner)
    (outside : w.holder o = some .outside) :
    (capture selected k postAccess w).holder o = w.holder o := by
  simp [capture, rebase, outside]

/-- Each certificate subject and its state predicate remain the same. -/
theorem rebase_subject_and_invariant {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap) (principalMap : Principal → Principal)
    (c : Claim Owner Frame Cap State Principal) :
    (c.rebase selected k principalMap).subject = c.subject ∧
    (c.rebase selected k principalMap).invariant = c.invariant := by
  exact ⟨rfl, rfl⟩

/-! An authority-sensitive component invariant requires its own frame law.
It can describe relational facts about several owners, unlike Claim.invariant.
This property quantifies over stores and holder maps, rather than presupposing
the validity of a particular post-transfer certificate. -/

def RebaseStable {Owner Frame Cap State : Type}
    (selected : Frame → Bool) (k : Cap)
    (spec : (Owner → Option State) → (Owner → Option (Holder Frame Cap)) → Prop) : Prop :=
  ∀ state holders, spec state holders →
    spec state (fun o ↦ (holders o).map (rebase selected k))

theorem stable_invariant_transport {Owner Frame Cap State Principal : Type}
    (selected : Frame → Bool) (k : Cap) (postAccess : Principal → Owner → Prop)
    (w : World Owner Frame Cap State Principal)
    (spec : (Owner → Option State) → (Owner → Option (Holder Frame Cap)) → Prop)
    (law : RebaseStable selected k spec) (valid : spec w.state w.holder) :
    spec (capture selected k postAccess w).state (capture selected k postAccess w).holder := by
  exact law w.state w.holder valid

theorem stable_invariant_and {Owner Frame Cap State : Type}
    (selected : Frame → Bool) (k : Cap)
    (left right : (Owner → Option State) → (Owner → Option (Holder Frame Cap)) → Prop)
    (leftLaw : RebaseStable selected k left) (rightLaw : RebaseStable selected k right) :
    RebaseStable selected k (fun state holders ↦ left state holders ∧ right state holders) := by
  intro state holders valid
  exact ⟨leftLaw state holders valid.1, rightLaw state holders valid.2⟩

/-! Counterexamples in a holder-equals-principal access model. -/

def heldAccess {Owner Frame Cap State : Type}
    (w : World Owner Frame Cap State (Holder Frame Cap))
    (p : Holder Frame Cap) (o : Owner) : Prop := w.holder o = some p

def twoOwners : World Nat Nat Nat Unit (Holder Nat Nat) where
  holder := fun o ↦ if o = 0 then some (.frame 0)
    else if o = 1 then some (.frame 1) else none
  state := fun _ ↦ some ()
  access := fun p o ↦ if o = 0 then p = .frame 0
    else if o = 1 then p = .frame 1 else False

def afterTwo : World Nat Nat Nat Unit (Holder Nat Nat) :=
  capture (fun _ ↦ true) 7
    (fun p o ↦ (capture (fun _ ↦ true) 7 (fun _ _ ↦ False) twoOwners).holder o = some p)
    twoOwners

/-- An unchanged principal can lose access although state and identity survive. -/
theorem old_principal_loses_access :
    twoOwners.access (.frame 0) 0 ∧ ¬ afterTwo.access (.frame 0) 0 ∧
    twoOwners.state 0 = afterTwo.state 0 := by
  simp [twoOwners, afterTwo, capture, rebase]

/-- Merging authorities can create access between formerly separated owners. -/
theorem rebase_can_create_cross_owner_access :
    ¬ twoOwners.access (.frame 0) 1 ∧
    afterTwo.access (rebase (fun _ ↦ true) 7 (.frame 0)) 1 := by
  simp [twoOwners, afterTwo, capture, rebase]

/-- Distinct authority loci are a legitimate relational invariant that fails
under the many-to-one rebasing of this example. -/
theorem distinct_holders_not_preserved :
    twoOwners.holder 0 ≠ twoOwners.holder 1 ∧ afterTwo.holder 0 = afterTwo.holder 1 := by
  simp [twoOwners, afterTwo, capture, rebase]

def frameZeroClaim : Claim Nat Nat Nat Unit (Holder Nat Nat) where
  subject := 0
  principal := .frame 0
  authority := .frame 0
  invariant := fun _ ↦ True

/-- A nonempty certificate instance, including a separately checked access
premise, demonstrates that the abstract transport assumptions are satisfiable. -/
theorem concrete_certificate_transports :
    Certificate afterTwo
      ([frameZeroClaim].map (Claim.rebase (fun _ ↦ true) 7 (rebase (fun _ ↦ true) 7))) := by
  apply certificate_transport
  · intro c member
    have same : c = frameZeroClaim := by simpa using member
    subst c
    simp [Claim.valid, frameZeroClaim, twoOwners]
  · intro c member access
    have same : c = frameZeroClaim := by simpa using member
    subst c
    simp [capture, frameZeroClaim, twoOwners, rebase]

/-- In this particular access policy, rebasing preserves each prior access. -/
theorem held_access_follows_rebase {Owner Frame Cap State : Type}
    (selected : Frame → Bool) (k : Cap)
    (w : World Owner Frame Cap State (Holder Frame Cap))
    (p : Holder Frame Cap) (o : Owner) (h : heldAccess w p o) :
    heldAccess (capture selected k (fun _ _ ↦ False) w) (rebase selected k p) o := by
  change w.holder o = some p at h
  simp [heldAccess, capture, h]

end GenericTransport

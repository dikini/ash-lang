import GenericLedgerInvariant

/-!
Selection-time ledger insertion for the generic replay model. Capture identity
is an abstract name, not proof of real owner transfer. The first invariant
reserves every identity forever, including in consumed entries. The second
tracks live entries only; neither checks external holders or disjoint owners.
-/

namespace GenericLedgerSelection

open GenericReplayIdentity GenericLedgerInvariant GenericLink

variable {Frame Cert Key Capture Support Reply : Type}

def FreshCapture (ledger : Ledger Frame Cert Key Capture Support Reply) (capture : Capture) : Prop :=
  ∀ key entry, ledger key = some entry → entry.subject.capture ≠ capture

/-- Fresh selection is well formed exactly when the new capture name is not
    already reserved. This includes consumed ledger entries. -/
theorem selection_iff [DecidableEq Key]
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (valid : WellFormed ledger) (freshKey : ledger subject.key = none) :
    WellFormed (put ledger subject.key (readyEntry subject support demand policy)) ↔
      FreshCapture ledger subject.capture := by
  constructor
  · intro after key entry present sameCapture
    have different : key ≠ subject.key := by
      intro same
      subst key
      rw [freshKey] at present
      contradiction
    have prior : put ledger subject.key (readyEntry subject support demand policy) key = some entry := by
      rw [put_other _ _ _ _ different]
      exact present
    have target : put ledger subject.key (readyEntry subject support demand policy) subject.key =
        some (readyEntry subject support demand policy) := put_same _ _ _
    have sameKey := after.2 key subject.key entry (readyEntry subject support demand policy)
      prior target sameCapture
    exact different sameKey
  · intro fresh
    constructor
    · intro key entry present
      by_cases same : key = subject.key
      · subst key
        rw [put_same] at present
        have identity := Option.some.inj present
        subst entry
        rfl
      · rw [put_other _ _ _ _ same] at present
        exact valid.1 key entry present
    · intro first second left right leftPresent rightPresent captureEq
      by_cases firstNew : first = subject.key
      · subst first
        rw [put_same] at leftPresent
        have identity := Option.some.inj leftPresent
        subst left
        by_cases secondNew : second = subject.key
        · exact secondNew.symm
        · rw [put_other _ _ _ _ secondNew] at rightPresent
          exact False.elim (fresh second right rightPresent captureEq.symm)
      · rw [put_other _ _ _ _ firstNew] at leftPresent
        by_cases secondNew : second = subject.key
        · subst second
          rw [put_same] at rightPresent
          have identity := Option.some.inj rightPresent
          subst right
          exact False.elim (fresh first left leftPresent captureEq)
        · rw [put_other _ _ _ _ secondNew] at rightPresent
          exact valid.2 first second left right leftPresent rightPresent captureEq

/-- The initial empty ledger satisfies both global invariants. -/
theorem empty_wellFormed : WellFormed (fun _ : Key ↦ none : Ledger Frame Cert Key Capture Support Reply) := by
  constructor
  · intro _ _ h
    cases h
  · intro _ _ _ _ h
    cases h

def Active (entry : Entry Frame Cert Key Capture Support Reply) : Prop :=
  match entry.phase with
  | .ready => True
  | .running _ _ _ => True
  | .consumed => False

def UniqueLiveCapture (ledger : Ledger Frame Cert Key Capture Support Reply) : Prop :=
  ∀ first second left right, ledger first = some left → ledger second = some right →
    Active left → Active right → left.subject.capture = right.subject.capture → first = second

def LiveWellFormed (ledger : Ledger Frame Cert Key Capture Support Reply) : Prop :=
  WellKeyed ledger ∧ UniqueLiveCapture ledger

def FreshLiveCapture (ledger : Ledger Frame Cert Key Capture Support Reply) (capture : Capture) : Prop :=
  ∀ key entry, ledger key = some entry → Active entry → entry.subject.capture ≠ capture

/-- A new ready entry requires freshness among live entries. The result says
    nothing about real ownership or whether reuse is operationally sound. -/
theorem live_selection_iff [DecidableEq Key]
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (valid : LiveWellFormed ledger) (freshKey : ledger subject.key = none) :
    LiveWellFormed (put ledger subject.key (readyEntry subject support demand policy)) ↔
      FreshLiveCapture ledger subject.capture := by
  constructor
  · intro after key entry present live sameCapture
    have different : key ≠ subject.key := by
      intro same
      subst key
      rw [freshKey] at present
      contradiction
    have prior : put ledger subject.key (readyEntry subject support demand policy) key = some entry := by
      rw [put_other _ _ _ _ different]
      exact present
    have target : put ledger subject.key (readyEntry subject support demand policy) subject.key =
        some (readyEntry subject support demand policy) := put_same _ _ _
    have sameKey := after.2 key subject.key entry (readyEntry subject support demand policy)
      prior target live (by trivial) sameCapture
    exact different sameKey
  · intro fresh
    constructor
    · intro key entry present
      by_cases same : key = subject.key
      · subst key
        rw [put_same] at present
        have identity := Option.some.inj present
        subst entry
        rfl
      · rw [put_other _ _ _ _ same] at present
        exact valid.1 key entry present
    · intro first second left right leftPresent rightPresent leftActive rightActive captureEq
      by_cases firstNew : first = subject.key
      · subst first
        rw [put_same] at leftPresent
        have identity := Option.some.inj leftPresent
        subst left
        by_cases secondNew : second = subject.key
        · exact secondNew.symm
        · rw [put_other _ _ _ _ secondNew] at rightPresent
          exact False.elim (fresh second right rightPresent rightActive captureEq.symm)
      · rw [put_other _ _ _ _ firstNew] at leftPresent
        by_cases secondNew : second = subject.key
        · subst second
          rw [put_same] at rightPresent
          have identity := Option.some.inj rightPresent
          subst right
          exact False.elim (fresh first left leftPresent leftActive captureEq)
        · rw [put_other _ _ _ _ secondNew] at rightPresent
          exact valid.2 first second left right leftPresent rightPresent leftActive rightActive captureEq

/-- Replacing an entry preserves live uniqueness only if it cannot turn a
    consumed old entry into an active one with an already live capture name. -/
theorem live_replacement_preserves [DecidableEq Key]
    (ledger : Ledger Frame Cert Key Capture Support Reply) (key : Key)
    (old new : Entry Frame Cert Key Capture Support Reply)
    (lookup : ledger key = some old) (sameSubject : old.subject = new.subject)
    (noReactivation : Active new → Active old) (valid : LiveWellFormed ledger) :
    LiveWellFormed (put ledger key new) := by
  have corresponds : ∀ position item, put ledger key new position = some item →
      ∃ previous, ledger position = some previous ∧ previous.subject = item.subject ∧
        (Active item → Active previous) := by
    intro position item present
    by_cases same : position = key
    · subst position
      rw [put_same] at present
      have identity := Option.some.inj present
      subst item
      exact ⟨old, lookup, sameSubject, noReactivation⟩
    · have prior : ledger position = some item := by
        rw [put_other ledger key position new same] at present
        exact present
      exact ⟨item, prior, rfl, id⟩
  constructor
  · intro position item present
    obtain ⟨previous, prior, subject, _⟩ := corresponds position item present
    rw [← subject]
    exact valid.1 position previous prior
  · intro first second left right leftLookup rightLookup leftActive rightActive capture
    obtain ⟨oldLeft, oldLeftLookup, leftSubject, leftLife⟩ := corresponds first left leftLookup
    obtain ⟨oldRight, oldRightLookup, rightSubject, rightLife⟩ := corresponds second right rightLookup
    apply valid.2 first second oldLeft oldRight oldLeftLookup oldRightLookup
      (leftLife leftActive) (rightLife rightActive)
    calc
      oldLeft.subject.capture = left.subject.capture := congrArg Subject.capture leftSubject
      _ = right.subject.capture := capture
      _ = oldRight.subject.capture := (congrArg Subject.capture rightSubject).symm

/-- Both replay transitions preserve live well-formedness. -/
theorem live_entry_preserves {World Answer Owner : Type} [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
    (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (step : EntryStep contract subject demand policy reply ledger before after next)
    (valid : LiveWellFormed ledger) : LiveWellFormed next := by
  cases step with
  | start support pending branch clausePrefix outer lookup _ =>
    exact live_replacement_preserves ledger subject.key _ _ lookup rfl (by intro _; trivial) valid

theorem live_return_preserves {World Answer Owner : Type} [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
    (answer : Answer) (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (step : ReturnStep contract subject demand policy reply answer ledger before after next)
    (valid : LiveWellFormed ledger) : LiveWellFormed next := by
  cases step with
  | settle pending residual branch clausePrefix outer lookup _ _ =>
    exact live_replacement_preserves ledger subject.key _ _ lookup rfl (by intro _; trivial) valid

/-- An abstract world must account for *all* authority holders, not only
    ledger slots. Holder injection prevents two keys from sharing an encoding. -/
def AuthorityUnique {Holder : Type} (authority : Capture → Holder → Prop) : Prop :=
  ∀ capture first second, authority capture first → authority capture second → first = second

def LiveAuthenticated {Holder : Type}
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (holder : Key → Holder) (authority : Capture → Holder → Prop) : Prop :=
  ∀ key entry, ledger key = some entry → Active entry → authority entry.subject.capture (holder key)

theorem live_unique_from_authority {Holder : Type}
    (ledger : Ledger Frame Cert Key Capture Support Reply) (holder : Key → Holder)
    (authority : Capture → Holder → Prop) (injective : Function.Injective holder)
    (unique : AuthorityUnique authority) (authentic : LiveAuthenticated ledger holder authority) :
    UniqueLiveCapture ledger := by
  intro first second left right leftLookup rightLookup leftActive rightActive captureEq
  apply injective
  apply unique left.subject.capture (holder first) (holder second)
  · exact authentic first left leftLookup leftActive
  · rw [captureEq]
    exact authentic second right rightLookup rightActive

/-- If the post-transfer authority is globally unique, authenticates every
    previously live entry, and grants the new capture to the fresh key, then
    selection's live-capture freshness follows. Supplying these facts is the
    open machine/transfer obligation; it is not a consequence of the map. -/
theorem fresh_from_post_transfer_authority {Holder : Type}
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (subject : Subject Key Capture Cert) (holder : Key → Holder)
    (after : Capture → Holder → Prop) (injective : Function.Injective holder)
    (freshKey : ledger subject.key = none) (unique : AuthorityUnique after)
    (preserved : LiveAuthenticated ledger holder after)
    (granted : after subject.capture (holder subject.key)) :
    FreshLiveCapture ledger subject.capture := by
  intro key entry lookup active sameCapture
  have equalHolders : holder key = holder subject.key := by
    apply unique subject.capture (holder key) (holder subject.key)
    · rw [← sameCapture]
      exact preserved key entry lookup active
    · exact granted
  have equalKeys := injective equalHolders
  subst key
  rw [freshKey] at lookup
  contradiction

/-- The post-transfer contract yields a well-formed inserted live ledger when
    the old one was already well formed. No concrete transfer is constructed. -/
theorem selection_from_post_transfer_authority {Holder : Type} [DecidableEq Key]
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (holder : Key → Holder) (after : Capture → Holder → Prop)
    (injective : Function.Injective holder) (valid : LiveWellFormed ledger)
    (freshKey : ledger subject.key = none) (unique : AuthorityUnique after)
    (preserved : LiveAuthenticated ledger holder after)
    (granted : after subject.capture (holder subject.key)) :
    LiveWellFormed (put ledger subject.key (readyEntry subject support demand policy)) := by
  apply (live_selection_iff ledger subject support demand policy valid freshKey).2
  exact fresh_from_post_transfer_authority ledger subject holder after injective freshKey unique preserved granted

/-- The same transfer assumptions authenticate the inserted ledger. They do
    not establish that a subsequent transition preserves authentication. -/
theorem selection_preserves_authentication {Holder : Type} [DecidableEq Key]
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (holder : Key → Holder) (after : Capture → Holder → Prop)
    (preserved : LiveAuthenticated ledger holder after)
    (granted : after subject.capture (holder subject.key)) :
    LiveAuthenticated (put ledger subject.key (readyEntry subject support demand policy)) holder after := by
  intro key entry lookup active
  by_cases same : key = subject.key
  · subst key
    rw [put_same] at lookup
    have sameEntry := Option.some.inj lookup
    subst entry
    exact granted
  · rw [put_other _ _ _ _ same] at lookup
    exact preserved key entry lookup active

/-! A consumed tombstone prevents name reuse under the all-entry invariant,
but does not prevent it under the live-only invariant. This demonstration has
no external authorities and does not establish that reuse is sound in Ash. -/

def oldSubject : Subject Nat Nat Nat := ⟨1, 10, 0, .move⟩
def newSubject : Subject Nat Nat Nat := ⟨2, 10, 0, .retained⟩

def consumedEntry : Entry Nat Nat Nat Nat Nat Bool := returnedEntry oldSubject 0 [] []
def tombstone : Ledger Nat Nat Nat Nat Nat Bool := put (fun _ ↦ none) 1 consumedEntry

theorem consumed_is_inactive : ¬ Active consumedEntry := by
  simp [Active, consumedEntry, returnedEntry, returnedPhase, oldSubject]

theorem tombstone_reserves_capture : ¬ FreshCapture tombstone newSubject.capture := by
  intro fresh
  have collision := fresh 1 consumedEntry (put_same _ _ _)
  exact collision rfl

theorem tombstone_live_fresh : FreshLiveCapture tombstone newSubject.capture := by
  intro key entry lookup active
  by_cases same : key = 1
  · subst key
    have sameEntry : consumedEntry = entry := Option.some.inj (by simpa [tombstone, put] using lookup)
    subst entry
    exact False.elim (consumed_is_inactive active)
  · have missing : tombstone key = none := by simp [tombstone, put, same]
    rw [missing] at lookup
    contradiction

theorem tombstone_live_wellFormed : LiveWellFormed tombstone := by
  constructor
  · intro key entry lookup
    by_cases same : key = 1
    · subst key
      have sameEntry : consumedEntry = entry := Option.some.inj (by simpa [tombstone, put] using lookup)
      subst entry
      rfl
    · have missing : tombstone key = none := by simp [tombstone, put, same]
      rw [missing] at lookup
      contradiction
  · intro first _ left _ lookup _ active _ _
    by_cases same : first = 1
    · subst first
      have sameEntry : consumedEntry = left := Option.some.inj (by simpa [tombstone, put] using lookup)
      subst left
      exact False.elim (consumed_is_inactive active)
    · have missing : tombstone first = none := by simp [tombstone, put, same]
      rw [missing] at lookup
      contradiction

theorem tombstone_new_key_fresh : tombstone newSubject.key = none := by
  simp [tombstone, put, newSubject]

theorem live_reuse_after_consumed :
    LiveWellFormed (put tombstone newSubject.key (readyEntry newSubject 0 [] [])) := by
  exact (live_selection_iff tombstone newSubject 0 [] [] tombstone_live_wellFormed
    tombstone_new_key_fresh).2 tombstone_live_fresh

/-- The same example shows that the full reservation invariant rejects the
    reuse. We reason directly from the colliding entries, not from assumptions
    about the tombstone's previous well-formedness. -/
theorem reservation_rejects_reuse :
    ¬ WellFormed (put tombstone newSubject.key (readyEntry newSubject 0 [] [])) := by
  intro valid
  have first : put tombstone newSubject.key (readyEntry newSubject 0 [] []) 1 =
      some consumedEntry := by simp [tombstone, put, newSubject]
  have second : put tombstone newSubject.key (readyEntry newSubject 0 [] []) 2 =
      some (readyEntry newSubject 0 [] []) := by simp [put, newSubject]
  have collision := valid.2 1 2 consumedEntry (readyEntry newSubject 0 [] []) first second rfl
  contradiction

end GenericLedgerSelection

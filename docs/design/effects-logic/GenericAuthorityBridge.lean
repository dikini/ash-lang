import GenericTransfer
import GenericLedgerSelection

/-!
Selection bridge between a concrete owner map and the separate key-indexed
ledger. Capture identities and ledger keys need not be the same type. The
capture registry records even an empty live footprint, so authority does not
rely on an owner existing. All maps are models: faithful source extraction,
access rights, lifetimes, component contracts and actual Ash behavior remain
assumptions outside this file.
-/

namespace GenericAuthorityBridge

open GenericReplayIdentity GenericLedgerInvariant GenericLedgerSelection GenericLink

variable {Owner Frame Capture Ref Evidence State Key Cert Support Reply : Type}

abbrev World (Owner Frame Capture Ref Evidence State : Type) :=
  GenericTransfer.World Owner Frame Capture Ref Evidence State Unit

def CapturedBy (w : World Owner Frame Capture Ref Evidence State)
    (footprint : Capture → Owner → Prop) (capture : Capture) : Prop :=
  ∀ owner, footprint capture owner → w.holder owner = some (.capture capture)

/-- Each active ledger entry has a registered capture and its advertised
    footprint is held by that capture. Completeness of the footprint is a
    separate requirement on whatever constructs `footprint`. -/
def Authenticated (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) : Prop :=
  ∀ key entry, ledger key = some entry → Active entry →
    w.ledger entry.subject.capture = some () ∧ CapturedBy w footprint entry.subject.capture

def Selected (w : World Owner Frame Capture Ref Evidence State)
    (inside : Frame → Bool) (owner : Owner) : Prop :=
  ∃ frame, w.holder owner = some (.frame frame) ∧ inside frame = true

def updateFootprint [DecidableEq Capture] (old : Capture → Owner → Prop)
    (capture : Capture) (selected : Owner → Prop) : Capture → Owner → Prop :=
  fun current owner ↦ if current = capture then selected owner else old current owner

def selectedWorld [DecidableEq Capture] (w : World Owner Frame Capture Ref Evidence State)
    (inside : Frame → Bool) (capture : Capture) : World Owner Frame Capture Ref Evidence State :=
  GenericTransfer.install capture () (GenericTransfer.transfer inside capture w)

/-- Registering a fresh capture cannot overwrite an active capture's registry
    entry, even when that entry advertises an empty owner footprint. -/
theorem active_capture_ne_fresh
    (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) (capture : Capture)
    (authenticated : Authenticated w ledger footprint) (fresh : GenericTransfer.Fresh capture w)
    {key : Key} {entry : Entry Frame Cert Key Capture Support Reply}
    (lookup : ledger key = some entry) (active : Active entry) : entry.subject.capture ≠ capture := by
  intro same
  have registered := (authenticated key entry lookup active).1
  rw [same, fresh.1] at registered
  contradiction

/-- Selected owners and any authentic preexisting live capture are disjoint.
    This is an ownership-map result, not a general alias or access theorem. -/
theorem selected_disjoint_from_live
    (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) (inside : Frame → Bool)
    (authenticated : Authenticated w ledger footprint)
    {key : Key} {entry : Entry Frame Cert Key Capture Support Reply} {owner : Owner}
    (lookup : ledger key = some entry) (active : Active entry)
    (oldOwner : footprint entry.subject.capture owner) : ¬ Selected w inside owner := by
  intro ⟨frame, held, _⟩
  have oldHeld := (authenticated key entry lookup active).2 owner oldOwner
  rw [held] at oldHeld
  cases oldHeld

/-- A captured holder survives transfer, independent of whether the new and
    old capture names differ. -/
theorem existing_holder_survives
    (w : World Owner Frame Capture Ref Evidence State)
    (inside : Frame → Bool) (new old : Capture) (owner : Owner)
    (held : w.holder owner = some (.capture old)) :
    (GenericTransfer.transfer inside new w).holder owner = some (.capture old) := by
  simp [GenericTransfer.transfer, GenericTransfer.moved, held]

/-- Concrete transfer and insertion preserve authentication of all old live
    entries and authenticate the new entry. The output footprint for the new
    capture is exactly the owners held by selected frames at entry. -/
theorem transfer_selection_authenticates [DecidableEq Capture] [DecidableEq Key]
    (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) (inside : Frame → Bool)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (authenticated : Authenticated w ledger footprint)
    (fresh : GenericTransfer.Fresh subject.capture w) :
    Authenticated (selectedWorld w inside subject.capture)
      (put ledger subject.key (readyEntry subject support demand policy))
      (updateFootprint footprint subject.capture (Selected w inside)) := by
  intro key entry lookup active
  by_cases newKey : key = subject.key
  · subst key
    rw [put_same] at lookup
    have same := Option.some.inj lookup
    subst entry
    constructor
    · simp [selectedWorld, GenericTransfer.install, readyEntry]
    · intro owner member
      have selected : Selected w inside owner := by
        simpa [updateFootprint, readyEntry] using member
      obtain ⟨frame, held, insideFrame⟩ := selected
      change (GenericTransfer.transfer inside subject.capture w).holder owner =
        some (.capture subject.capture)
      exact GenericTransfer.captured_frame_moves inside subject.capture w held insideFrame
  · rw [put_other _ _ _ _ newKey] at lookup
    have previous := authenticated key entry lookup active
    have otherCapture := active_capture_ne_fresh w ledger footprint subject.capture
      authenticated fresh lookup active
    constructor
    · simpa [selectedWorld, GenericTransfer.install, GenericTransfer.transfer, otherCapture] using previous.1
    · intro owner member
      have wasMember : footprint entry.subject.capture owner := by
        simpa [updateFootprint, otherCapture] using member
      change (GenericTransfer.transfer inside subject.capture w).holder owner =
        some (.capture entry.subject.capture)
      exact existing_holder_survives w inside subject.capture entry.subject.capture owner
        (previous.2 owner wasMember)

/-- The concrete capture registry supplies the distinct-name premise needed by
    the existing ledger theorem. Its soundness is the `Authenticated` premise. -/
theorem transfer_selection_wellFormed [DecidableEq Key]
    (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) (subject : Subject Key Capture Cert)
    (support : Support) (demand policy : Language)
    (authenticated : Authenticated w ledger footprint)
    (fresh : GenericTransfer.Fresh subject.capture w)
    (valid : LiveWellFormed ledger) (freshKey : ledger subject.key = none) :
    LiveWellFormed (put ledger subject.key (readyEntry subject support demand policy)) := by
  apply (live_selection_iff ledger subject support demand policy valid freshKey).2
  intro key entry lookup active
  exact active_capture_ne_fresh w ledger footprint subject.capture authenticated fresh lookup active

/-- With a fresh name the new footprint is exactly the post-transfer holder
    map, not merely a subset. -/
theorem new_footprint_exact [DecidableEq Capture]
    (w : World Owner Frame Capture Ref Evidence State) (inside : Frame → Bool)
    (capture : Capture) (footprint : Capture → Owner → Prop)
    (fresh : GenericTransfer.Fresh capture w) (owner : Owner) :
    updateFootprint footprint capture (Selected w inside) capture owner ↔
      (selectedWorld w inside capture).holder owner = some (.capture capture) := by
  simpa [updateFootprint, selectedWorld, GenericTransfer.install, Selected] using
    (GenericTransfer.capture_origin inside capture w fresh owner).symm

/-- Transfer cannot move a selected frame owner into any different capture. -/
theorem different_capture_holder_iff [DecidableEq Capture]
    (w : World Owner Frame Capture Ref Evidence State) (inside : Frame → Bool)
    (new old : Capture) (different : old ≠ new) (owner : Owner) :
    (selectedWorld w inside new).holder owner = some (.capture old) ↔
      w.holder owner = some (.capture old) := by
  cases held : w.holder owner with
  | none => simp [selectedWorld, GenericTransfer.install, GenericTransfer.transfer,
      GenericTransfer.moved, held]
  | some holder =>
    cases holder with
    | frame frame =>
      cases selected : inside frame <;>
        simp [selectedWorld, GenericTransfer.install, GenericTransfer.transfer,
          GenericTransfer.moved, held, selected, Ne.symm different]
    | capture identity =>
      simp [selectedWorld, GenericTransfer.install, GenericTransfer.transfer,
        GenericTransfer.moved, held]
    | outside =>
      simp [selectedWorld, GenericTransfer.install, GenericTransfer.transfer,
        GenericTransfer.moved, held]

/-- Exactness of the old owner's footprint is preserved, provided the original
    extractor established it and the name is distinct from the fresh one. -/
theorem old_footprint_exact [DecidableEq Capture]
    (w : World Owner Frame Capture Ref Evidence State) (inside : Frame → Bool)
    (new old : Capture) (footprint : Capture → Owner → Prop) (different : old ≠ new)
    (exactBefore : ∀ owner, footprint old owner ↔ w.holder owner = some (.capture old))
    (owner : Owner) :
    updateFootprint footprint new (Selected w inside) old owner ↔
      (selectedWorld w inside new).holder owner = some (.capture old) := by
  simpa [updateFootprint, different] using
    (exactBefore owner).trans (different_capture_holder_iff w inside new old different owner).symm

/-- All owners in an active capture, not just advertised owners, are tracked.
    This still says nothing about references, permissions or component behavior. -/
def ExactFootprints (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) : Prop :=
  ∀ key entry, ledger key = some entry → Active entry → ∀ owner,
    footprint entry.subject.capture owner ↔
      w.holder owner = some (.capture entry.subject.capture)

/-- Exact old footprints remain exact and the newly built one is exact. The
    original exactness still has to be justified for reachable machine states. -/
theorem transfer_selection_exact_footprints [DecidableEq Capture] [DecidableEq Key]
    (w : World Owner Frame Capture Ref Evidence State)
    (ledger : Ledger Frame Cert Key Capture Support Reply)
    (footprint : Capture → Owner → Prop) (inside : Frame → Bool)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (authenticated : Authenticated w ledger footprint)
    (fresh : GenericTransfer.Fresh subject.capture w)
    (exactBefore : ExactFootprints w ledger footprint) :
    ExactFootprints (selectedWorld w inside subject.capture)
      (put ledger subject.key (readyEntry subject support demand policy))
      (updateFootprint footprint subject.capture (Selected w inside)) := by
  intro key entry lookup active owner
  by_cases newKey : key = subject.key
  · subst key
    rw [put_same] at lookup
    have same := Option.some.inj lookup
    subst entry
    exact new_footprint_exact w inside subject.capture footprint fresh owner
  · rw [put_other _ _ _ _ newKey] at lookup
    have different := active_capture_ne_fresh w ledger footprint subject.capture
      authenticated fresh lookup active
    exact old_footprint_exact w inside subject.capture entry.subject.capture footprint different
      (exactBefore key entry lookup active) owner

/- Inhabited check: an existing owner's authority is retained while a selected
   owner moves to a distinct capture. The keys and capture names differ. -/
def exampleWorld : World Nat Nat Nat Nat Nat Unit where
  holder := fun owner ↦ if owner = 4 then some (.frame 3)
    else if owner = 9 then some (.capture 8) else none
  state := fun _ ↦ none
  ref := fun ref ↦ if ref = 0 then some 4 else none
  evidence := fun _ ↦ none
  ledger := fun capture ↦ if capture = 8 then some () else none

def oldSubject : Subject Nat Nat Nat := ⟨20, 8, 0, .retained⟩
def newSubject : Subject Nat Nat Nat := ⟨21, 7, 0, .retained⟩
def exampleLedger : Ledger Nat Nat Nat Nat Unit Bool :=
  put (fun _ ↦ none) oldSubject.key (readyEntry oldSubject () [] [])

def exampleFootprint : Nat → Nat → Prop := fun capture owner ↦ capture = 8 ∧ owner = 9

theorem example_authenticated : Authenticated exampleWorld exampleLedger exampleFootprint := by
  intro key entry lookup active
  by_cases same : key = 20
  · subst key
    have equal : readyEntry oldSubject () [] [] = entry := by
      apply Option.some.inj
      simpa [exampleLedger, oldSubject, put] using lookup
    subst entry
    constructor
    · rfl
    · intro owner member
      have ownerEq : owner = 9 := member.2
      subst owner
      rfl
  · have absent : exampleLedger key = none := by simp [exampleLedger, put, oldSubject, same]
    rw [absent] at lookup
    contradiction

theorem example_fresh : GenericTransfer.Fresh 7 exampleWorld := by
  constructor
  · rfl
  · constructor
    · intro owner
      simp only [exampleWorld]
      split <;> simp_all
    · intro evidence
      simp [exampleWorld]

theorem example_selection_ownership :
    (selectedWorld exampleWorld (fun frame ↦ frame == 3) 7).holder 4 = some (.capture 7) ∧
    (selectedWorld exampleWorld (fun frame ↦ frame == 3) 7).holder 9 = some (.capture 8) ∧
    exampleLedger 20 = some (readyEntry oldSubject () [] []) ∧
    (put exampleLedger newSubject.key (readyEntry newSubject () [] [])) 21 =
      some (readyEntry newSubject () [] []) := by
  simp [selectedWorld, exampleWorld, GenericTransfer.install, GenericTransfer.transfer,
    GenericTransfer.moved, exampleLedger, newSubject, oldSubject, put]


/-- An inhabited application, including the pre-existing live ledger entry. -/
theorem example_selection_preserves_authentication :
    Authenticated (selectedWorld exampleWorld (fun frame ↦ frame == 3) 7)
      (put exampleLedger newSubject.key (readyEntry newSubject () [] []))
      (updateFootprint exampleFootprint 7 (Selected exampleWorld (fun frame ↦ frame == 3))) := by
  exact transfer_selection_authenticates exampleWorld exampleLedger exampleFootprint
    (fun frame ↦ frame == 3) newSubject () [] [] example_authenticated example_fresh

/-- All advertised owner sets can be empty while a capture identity is already
    in use. Thus owner-based freshness cannot replace registry freshness. -/
theorem empty_footprint_does_not_imply_capture_freshness :
    CapturedBy exampleWorld (fun _ _ ↦ False) 8 ∧ ¬ FreshLiveCapture exampleLedger 8 := by
  constructor
  · intro _ impossible
    exact False.elim impossible
  · intro fresh
    have existing : exampleLedger 20 = some (readyEntry oldSubject () [] []) := by
      simp [exampleLedger, put, oldSubject]
    have notSame := fresh 20 (readyEntry oldSubject () [] []) existing (by trivial)
    exact notSame rfl

/-- A live capture may own no owners at all. Its empty advertised footprint is
    exact, but its capture name remains in use and cannot be allocated anew. -/
def ownerlessWorld : World Nat Nat Nat Nat Nat Unit :=
  { exampleWorld with holder := fun _ ↦ none }

theorem ownerless_exact_capture_still_not_fresh :
    Authenticated ownerlessWorld exampleLedger (fun _ _ ↦ False) ∧
    ExactFootprints ownerlessWorld exampleLedger (fun _ _ ↦ False) ∧
    (∀ owner, ownerlessWorld.holder owner ≠ some (.capture 8)) ∧
    ownerlessWorld.ledger 8 = some () ∧
    exampleLedger 20 = some (readyEntry oldSubject () [] []) ∧
    ¬ FreshLiveCapture exampleLedger 8 := by
  constructor
  · intro key entry lookup _
    by_cases same : key = 20
    · subst key
      have equal : readyEntry oldSubject () [] [] = entry := by
        apply Option.some.inj
        simpa [exampleLedger, oldSubject, put] using lookup
      subst entry
      constructor
      · rfl
      · intro _ impossible
        exact False.elim impossible
    · have absent : exampleLedger key = none := by simp [exampleLedger, put, oldSubject, same]
      rw [absent] at lookup
      contradiction
  · constructor
    · intro _ _ _ _ owner
      simp [ownerlessWorld]
    · constructor
      · intro owner
        simp [ownerlessWorld]
      · constructor
        · rfl
        · constructor
          · simp [exampleLedger, put, oldSubject]
          · exact empty_footprint_does_not_imply_capture_freshness.2

/-- Authentication validates only advertised owners; omitting an actual owner
    is not detected without an independent completeness premise. -/
theorem hidden_owner_counterexample :
    Authenticated exampleWorld exampleLedger (fun _ _ ↦ False) ∧
      exampleWorld.holder 9 = some (.capture 8) ∧ ¬ (False : Prop) := by
  constructor
  · intro key entry lookup _
    by_cases same : key = 20
    · subst key
      have equal : readyEntry oldSubject () [] [] = entry := by
        apply Option.some.inj
        simpa [exampleLedger, oldSubject, put] using lookup
      subst entry
      constructor
      · rfl
      · intro _ impossible
        exact False.elim impossible
    · have absent : exampleLedger key = none := by simp [exampleLedger, put, oldSubject, same]
      rw [absent] at lookup
      contradiction
  · exact ⟨rfl, id⟩

end GenericAuthorityBridge

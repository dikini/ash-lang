import GenericAuthorityBridge
import GenericCleanupCloseRefinement

/-!
A one-owner experiment linking selected owner authority to the microstep close
adapter. The close contract explicitly removes that owner from the modeled holder
map, while retaining all other fields and owners. Its precondition requires the
selected capture's footprint to be exactly this one owner. References may still
point at the removed owner; their validity and cleanup implementation are not
proved. Nothing here establishes Ash-machine simulation or multi-owner cleanup.
-/

namespace GenericOwnedCleanup

open GenericReplayBridge GenericReplayIdentity GenericLink GenericProductCompletion
open GenericAuthorityBridge GenericCleanupMicrosteps GenericCleanupCloseRefinement

variable {Owner Frame Capture Ref Evidence State Key Support Request Effect : Type}

structure World (Owner Frame Capture Ref Evidence State Key Support Request : Type) where
  authority : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State
  action : GenericCleanupCloseRefinement.World Key Capture Support Request

def removeOwner [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State) (owner : Owner) :
    GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State :=
  { w with holder := fun other ↦ if other = owner then none else w.holder other }

theorem remove_same [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State) (owner : Owner) :
    (removeOwner w owner).holder owner = none := by simp [removeOwner]

theorem remove_other [DecidableEq Owner]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (owner other : Owner) (different : other ≠ owner) :
    (removeOwner w owner).holder other = w.holder other := by simp [removeOwner, different]

/-- Exact single-owner footprint of the subject's capture. -/
def SingleOwner (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (capture : Capture) (owner : Owner) : Prop :=
  w.holder owner = some (.capture capture) ∧
    ∀ other, w.holder other = some (.capture capture) → other = owner

/-- One-owner completed micro-run together with the actual holder-map update.
    The selected registry identity must still be present at close. -/
def closeContract [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop) :
    CloseContract Key Capture Support
      (World Owner Frame Capture Ref Evidence State Key Support Request) (Observation Request Effect) where
  run key capture support before trace after :=
    before.authority.ledger capture = some () ∧
    SingleOwner before.authority capture (ownerOf support) ∧
    (GenericCleanupCloseRefinement.closeContract Key Capture Support Request Effect allowed).run
      key capture support before.action trace after.action ∧
    after.authority = removeOwner before.authority (ownerOf support)
  discharged key capture support world :=
    (GenericCleanupCloseRefinement.closeContract Key Capture Support Request Effect allowed).discharged
      key capture support world.action ∧
    world.authority.holder (ownerOf support) = none
  allowed := allowed
  runDischarges := by
    intro key capture support before trace after run
    constructor
    · exact (GenericCleanupCloseRefinement.closeContract Key Capture Support Request Effect allowed).runDischarges
        key capture support before.action trace after.action run.2.2.1
    · rw [run.2.2.2]
      exact remove_same before.authority (ownerOf support)
  runAllowed := by
    intro key capture support before trace after run event member
    exact (GenericCleanupCloseRefinement.closeContract Key Capture Support Request Effect allowed).runAllowed
      key capture support before.action trace after.action run.2.2.1 event member

/-- A sole selected owner is exactly the capture's footprint after transfer. -/
theorem single_selection [DecidableEq Capture]
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (inside : Frame → Bool) (capture : Capture) (owner : Owner)
    (fresh : GenericTransfer.Fresh capture w)
    (selected : Selected w inside owner)
    (sole : ∀ other, Selected w inside other → other = owner) :
    SingleOwner (selectedWorld w inside capture) capture owner := by
  constructor
  · exact (new_footprint_exact w inside capture (fun _ _ ↦ False) fresh owner).mp (by
      simpa [updateFootprint] using selected)
  · intro other held
    apply sole other
    have h := (new_footprint_exact w inside capture (fun _ _ ↦ False) fresh other).mpr held
    simpa [updateFootprint] using h

/-- Close removes precisely the selected holder and preserves every other
    holder. In particular, no other captured owner is silently removed. -/
theorem close_owner_accounting [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (key : Key) (capture : Capture) (support : Support)
    (before after : World Owner Frame Capture Ref Evidence State Key Support Request)
    (trace : List (Observation Request Effect))
    (run : (closeContract ownerOf allowed).run key capture support before trace after) :
    before.authority.holder (ownerOf support) = some (.capture capture) ∧
    after.authority.holder (ownerOf support) = none ∧
    (∀ other, other ≠ ownerOf support → after.authority.holder other = before.authority.holder other) ∧
    startCount trace = 1 ∧ finishCount trace = 1 := by
  refine ⟨run.2.1.1, ?_, ?_, ?_⟩
  · rw [run.2.2.2]
    exact remove_same before.authority (ownerOf support)
  · intro other ne
    rw [run.2.2.2]
    exact remove_other before.authority (ownerOf support) other ne
  · exact close_run_accounting allowed key capture support before.action after.action trace run.2.2.1

/-- When close completes, no holder remains in the single-owner capture. -/
theorem close_empties_capture [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (key : Key) (capture : Capture) (support : Support)
    (before after : World Owner Frame Capture Ref Evidence State Key Support Request)
    (trace : List (Observation Request Effect))
    (run : (closeContract ownerOf allowed).run key capture support before trace after) :
    ∀ owner, after.authority.holder owner ≠ some (.capture capture) := by
  intro owner held
  by_cases eq : owner = ownerOf support
  · subst owner
    rw [(close_owner_accounting ownerOf allowed key capture support before after trace run).2.1] at held
    contradiction
  · have same := (close_owner_accounting ownerOf allowed key capture support before after trace run).2.2.1 owner eq
    rw [same] at held
    exact eq (run.2.1.2 owner held)


/-- A predicate is preserved by each of the three externally supplied replay
    stages. These are independent obligations: the product does not derive
    authority preservation from the continuation interface. -/
structure ReplayPreserves
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture W Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → W → W → Prop)
    (P : W → Prop) : Prop where
  enter : ∀ reply support before branch pending after,
    contract.enter subject.key subject.capture subject.mode reply support before branch pending after →
    P before → P after
  branch : ∀ branch before after, branchRun branch before after → P before → P after
  settle : ∀ reply answer pending branch before residual after,
    contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after →
    P before → P after

/-- Every individual replay-product step preserves a supplied framed invariant
    when entry, branch completion and settlement each preserve it. -/
theorem replay_step_preserves [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture W Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → W → W → Prop) (outer : List GenericDemand.Expr)
    (P : W → Prop) (framed : ReplayPreserves contract subject branchRun P)
    {before after} {events}
    (step : GenericDemandControl.Step contract subject branchRun outer before events after)
    (valid : P before.state.world) : P after.state.world := by
  cases step with
  | administrative => exact valid
  | administrativeConsumed => exact valid
  | replayEnter _ _ _ _ _ _ _ _ _ _ _ entered => exact framed.enter _ _ _ _ _ _ entered valid
  | branchDone _ _ _ _ _ _ _ _ _ _ run _ => exact framed.branch _ _ _ run valid
  | replayReturn _ _ _ _ _ _ _ _ _ _ _ _ _ settled =>
    exact framed.settle _ _ _ _ _ _ _ settled valid

/-- A replay-only path whose entries satisfy the completion model's guards. -/
inductive Prefix [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture W Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → W → W → Prop)
    (outer : List GenericDemand.Expr) :
    GenericDemandControl.Machine Cert Key Capture W Support Reply → List GenericDemand.Event →
      GenericDemandControl.Machine Cert Key Capture W Support Reply → Prop where
  | refl (machine) : Prefix contract subject branchRun outer machine [] machine
  | cons (step : GenericDemandControl.Step contract subject branchRun outer first head middle)
      (guard : ReplayGuard subject first)
      (tail : Prefix contract subject branchRun outer middle rest last) :
      Prefix contract subject branchRun outer first (head ++ rest) last

theorem prefix_preserves [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture W Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → W → W → Prop) (outer : List GenericDemand.Expr)
    (P : W → Prop) (framed : ReplayPreserves contract subject branchRun P)
    {before after} {events} (path : Prefix contract subject branchRun outer before events after)
    (valid : P before.state.world) : P after.state.world := by
  induction path with
  | refl => exact valid
  | cons step _ _ ih => exact ih (replay_step_preserves contract subject branchRun outer P framed step valid)

theorem prefix_lifts [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture W Support Reply Answer Owner)
    (close : CloseContract Key Capture Support W Obs)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → W → W → Prop) (outer : List GenericDemand.Expr)
    {before after} {events} (path : Prefix contract subject branchRun outer before events after) :
    GenericProductCompletion.Steps contract close subject branchRun outer
      (.active before) events [] (.active after) := by
  induction path with
  | refl => exact .refl _
  | cons step guard _ ih =>
    simpa using GenericProductCompletion.Steps.cons (.prior step guard) ih

/-- The live owner and the armed action name the same subject. This predicate
    is an obligation on each replay stage, not a conclusion about arbitrary
    branch behavior. -/
def OwnerReady (ownerOf : Support → Owner) (subject : Subject Key Capture Cert) (support : Support)
    (w : World Owner Frame Capture Ref Evidence State Key Support Request) : Prop :=
  w.authority.ledger subject.capture = some () ∧
  SingleOwner w.authority subject.capture (ownerOf support) ∧
  w.action = ⟨subject.key, subject.capture, support, .armed⟩

/-- The selected holder and armed micro-action begin with the same capture. -/
theorem selection_owner_ready [DecidableEq Capture]
    (ownerOf : Support → Owner) (subject : Subject Key Capture Cert) (support : Support)
    (w : GenericAuthorityBridge.World Owner Frame Capture Ref Evidence State)
    (inside : Frame → Bool) (fresh : GenericTransfer.Fresh subject.capture w)
    (selected : Selected w inside (ownerOf support))
    (sole : ∀ other, Selected w inside other → other = ownerOf support) :
    OwnerReady ownerOf subject support
      (⟨selectedWorld w inside subject.capture, ⟨subject.key, subject.capture, support, .armed⟩⟩ :
        World Owner Frame Capture Ref Evidence State Key Support Request) := by
  refine ⟨?_, single_selection w inside subject.capture (ownerOf support) fresh selected sole, rfl⟩
  simp [selectedWorld, GenericTransfer.install]


def afterClose [DecidableEq Owner] (ownerOf : Support → Owner) (support : Support)
    (before : World Owner Frame Capture Ref Evidence State Key Support Request) :
    World Owner Frame Capture Ref Evidence State Key Support Request :=
  ⟨removeOwner before.authority (ownerOf support), { before.action with phase := .done }⟩

theorem ready_micro_run [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (subject : Subject Key Capture Cert) (support : Support)
    (before : World Owner Frame Capture Ref Evidence State Key Support Request)
    (ready : OwnerReady ownerOf subject support before)
    (trace : List (Observation Request Effect))
    (micro : AdmittedSteps allowed .armed trace .done) :
    (closeContract ownerOf allowed).run subject.key subject.capture support before trace
      (afterClose ownerOf support before) := by
  refine ⟨ready.1, ready.2.1, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [ready.2.2]
  · rw [ready.2.2]
  · rw [ready.2.2]
  · rw [ready.2.2]
  · simpa [afterClose, ready.2.2] using micro

theorem product_steps_append [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture W Support Reply Answer Owner)
    (close : CloseContract Key Capture Support W Obs)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → W → W → Prop) (outer : List GenericDemand.Expr)
    {first middle last} {head tail log1 log2}
    (left : GenericProductCompletion.Steps contract close subject branchRun outer first head log1 middle)
    (right : GenericProductCompletion.Steps contract close subject branchRun outer middle tail log2 last) :
    GenericProductCompletion.Steps contract close subject branchRun outer first (head ++ tail) (log1 ++ log2) last := by
  induction left with
  | refl => exact right
  | cons step rest ih => simpa [List.append_assoc] using GenericProductCompletion.Steps.cons step (ih right)

/-- A guarded arbitrary replay prefix followed by a supplied completed
    one-owner micro-run gives one completed product path. The explicit replay
    frame laws carry the exact owner invariant from the prefix to close. -/
theorem owned_completed_product [DecidableEq Key] [DecidableEq Owner]
    (ownerOf : Support → Owner) (allowed : Observation Request Effect → Prop)
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture
      (World Owner Frame Capture Ref Evidence State Key Support Request) Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr →
      World Owner Frame Capture Ref Evidence State Key Support Request →
      World Owner Frame Capture Ref Evidence State Key Support Request → Prop)
    (outer : List GenericDemand.Expr) (support : Support)
    (initial : GenericDemandControl.Machine Cert Key Capture
      (World Owner Frame Capture Ref Evidence State Key Support Request) Support Reply)
    (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply)
    (before : World Owner Frame Capture Ref Evidence State Key Support Request)
    (demand policy : Language) (events : List GenericDemand.Event)
    (initialReady : OwnerReady ownerOf subject support initial.state.world)
    (framed : ReplayPreserves contract subject branchRun (OwnerReady ownerOf subject support))
    (path : Prefix contract subject branchRun outer initial events
      ⟨.action .close, [], ⟨ledger, before,
        GenericControlOwnership.clauseControl subject.key .ready [] outer⟩⟩)
    (lookup : ledger subject.key = some (readyEntry subject support demand policy))
    (guard : ReadyGuard subject.mode demand policy)
    (finishHead : [Use.close, Use.finish] ∈ demand)
    (trace : List (Observation Request Effect))
    (micro : AdmittedSteps allowed .armed trace .done) :
    let closed := put ledger subject.key (closedEntry subject support
      (derivative .close demand) (derivative .close policy))
    let finalLedger := put closed subject.key (doneEntry subject support)
    let after := afterClose ownerOf support before
    GenericProductCompletion.Steps contract (closeContract ownerOf allowed) subject branchRun outer
      (.active initial) (events ++ [.close, .finish]) trace
      (.finished ⟨.value, [], ⟨finalLedger, after, outer.map GenericControlOwnership.Item.frame⟩⟩) ∧
    before.authority.holder (ownerOf support) = some (.capture subject.capture) ∧
    after.authority.holder (ownerOf support) = none ∧
    (∀ other, other ≠ ownerOf support → after.authority.holder other = before.authority.holder other) ∧
    startCount trace = 1 ∧ finishCount trace = 1 := by
  dsimp only
  have ready : OwnerReady ownerOf subject support before :=
    prefix_preserves contract subject branchRun outer _ framed path initialReady
  have run := ready_micro_run ownerOf allowed subject support before ready trace micro
  have closeHead : ∃ tail, Use.close :: tail ∈ demand := ⟨[.finish], finishHead⟩
  have head : [Use.finish] ∈ derivative .close demand :=
    (mem_derivative .close demand [Use.finish]).mpr finishHead
  have cover := derivative_mono .close demand policy guard.1
  have discharged := (closeContract ownerOf allowed).runDischarges subject.key subject.capture support
    before trace (afterClose ownerOf support before) run
  have suffix : GenericProductCompletion.Steps contract (closeContract ownerOf allowed) subject branchRun outer
      (.active ⟨.action .close, [], ⟨ledger, before,
        GenericControlOwnership.clauseControl subject.key .ready [] outer⟩⟩)
      [.close, .finish] trace
      (.finished ⟨.value, [], ⟨put (put ledger subject.key (closedEntry subject support
        (derivative .close demand) (derivative .close policy))) subject.key (doneEntry subject support),
        afterClose ownerOf support before, outer.map GenericControlOwnership.Item.frame⟩⟩) := by
    have rest : GenericProductCompletion.Steps contract (closeContract ownerOf allowed) subject branchRun outer
        (.active ⟨.value, [], ⟨put ledger subject.key (closedEntry subject support
          (derivative .close demand) (derivative .close policy)), afterClose ownerOf support before,
          GenericControlOwnership.clauseControl subject.key .consumed [] outer⟩⟩)
        [.finish] []
        (.finished ⟨.value, [], ⟨put (put ledger subject.key (closedEntry subject support
          (derivative .close demand) (derivative .close policy))) subject.key (doneEntry subject support),
          afterClose ownerOf support before, outer.map GenericControlOwnership.Item.frame⟩⟩) := by
      simpa using GenericProductCompletion.Steps.cons
        (GenericProductCompletion.Step.finishClosed _ _ support (derivative .close demand)
          (derivative .close policy) (put_same _ _ _) cover head discharged) (.refl _)
    simpa using GenericProductCompletion.Steps.cons
      (GenericProductCompletion.Step.closeCapture [] ledger before (afterClose ownerOf support before)
        support demand policy trace lookup guard closeHead run) rest
  have joined := product_steps_append contract (closeContract ownerOf allowed) subject branchRun outer
    (prefix_lifts contract (closeContract ownerOf allowed) subject branchRun outer path) suffix
  have accounting := close_owner_accounting ownerOf allowed subject.key subject.capture support
    before (afterClose ownerOf support before) trace run
  exact ⟨by simpa using joined, accounting⟩

end GenericOwnedCleanup

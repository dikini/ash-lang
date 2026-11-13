import Lean

/-!
Sequential clone-owned cleanup model governed by single-cleanup-preservation.md.
The owner acquisition and action completion are assumptions of this model, not
an implementation or correctness proof of Ash resource cloning.
-/
namespace SingleCleanup

structure Handler where
  id : Nat
  handlesAudit : Bool
  deriving DecidableEq, Repr

def selectAudit : List Handler → Option Nat
  | [] => none
  | h :: rest => if h.handlesAudit then some h.id else selectAudit rest

structure Context where
  selected : Handler
  outside : Handler
  required : Nat
  deriving DecidableEq, Repr

def Compatible (c : Context) : Prop :=
  selectAudit [c.selected, c.outside] = some c.required ∧
  selectAudit [c.outside] = some c.required

inductive Event where
  | branch (id : Nat)
  | template
  deriving DecidableEq, Repr

structure Ready where
  next : Nat
  closed : List Nat
  events : List Event
  deriving DecidableEq, Repr

structure Armed where
  owner : Nat
  savedRef : Nat
  after : Ready
  stack : List Handler
  deriving DecidableEq, Repr

structure Running where
  owner : Nat
  savedRef : Nat
  after : Ready
  stack : List Handler
  deriving DecidableEq, Repr

structure Closing where
  after : Ready
  stack : List Handler
  deriving DecidableEq, Repr

structure Done where
  next : Nat
  closed : List Nat
  events : List Event
  deriving DecidableEq, Repr

def initial : Ready := ⟨0, [], []⟩

def prepare (c : Context) (_ : Compatible c) (r : Ready) : Armed :=
  ⟨r.next, r.next, ⟨r.next + 1, r.closed, r.events⟩, [c.selected, c.outside]⟩

def startBranch (a : Armed) : Running := ⟨a.owner, a.savedRef, a.after, a.stack⟩

def finishBranch (b : Running) : Ready :=
  ⟨b.after.next, b.owner :: b.after.closed, Event.branch b.owner :: b.after.events⟩

def replay (c : Context) (h : Compatible c) (r : Ready) : Ready :=
  finishBranch (startBranch (prepare c h r))

def startClose (c : Context) (_ : Compatible c) (r : Ready) : Closing := ⟨r, [c.outside]⟩

def finishClose (cl : Closing) : Done :=
  ⟨cl.after.next, cl.after.closed, Event.template :: cl.after.events⟩

def answer (q : Bool) : Int := if q then 1 else 2

def replayMany (c : Context) (h : Compatible c) : List Bool → Ready → List Int × Ready
  | [], r => ([], r)
  | q :: qs, r =>
    let (answers, final) := replayMany c h qs (replay c h r)
    (answer q :: answers, final)

def ReadyInvariant (r : Ready) : Prop :=
  r.closed.Nodup ∧ (∀ i ∈ r.closed, i < r.next) ∧
  r.events = r.closed.map Event.branch

def BranchInvariant (c : Context) (owner savedRef : Nat) (after : Ready)
    (stack : List Handler) : Prop :=
  ReadyInvariant after ∧ owner ∉ after.closed ∧ savedRef = owner ∧ owner < after.next ∧
    stack = [c.selected, c.outside]

def DoneInvariant (d : Done) : Prop :=
  d.closed.Nodup ∧ (∀ i ∈ d.closed, i < d.next) ∧
    d.events = Event.template :: d.closed.map Event.branch

inductive State where
  | ready (r : Ready)
  | armed (a : Armed)
  | running (b : Running)
  | closing (cl : Closing)
  | done (d : Done)

inductive Step (c : Context) (h : Compatible c) : State → State → Prop where
  | prepareBranch (r) : Step c h (.ready r) (.armed (prepare c h r))
  | startAction (a) : Step c h (.armed a) (.running (startBranch a))
  | finishAction (b) : Step c h (.running b) (.ready (finishBranch b))
  | startTemplate (r) : Step c h (.ready r) (.closing (startClose c h r))
  | finishTemplate (cl) : Step c h (.closing cl) (.done (finishClose cl))

def StateInvariant (c : Context) : State → Prop
  | .ready r => ReadyInvariant r
  | .armed a => BranchInvariant c a.owner a.savedRef a.after a.stack
  | .running b => BranchInvariant c b.owner b.savedRef b.after b.stack
  | .closing cl => ReadyInvariant cl.after ∧ cl.stack = [c.outside]
  | .done d => DoneInvariant d

theorem initial_invariant : ReadyInvariant initial := by
  simp [ReadyInvariant, initial]

theorem next_is_fresh (r : Ready) (h : ReadyInvariant r) : r.next ∉ r.closed := by
  intro mem
  exact Nat.lt_irrefl r.next (h.2.1 r.next mem)

theorem prepared_invariant (c : Context) (h : Compatible c) (r : Ready)
    (hr : ReadyInvariant r) :
    let a := prepare c h r
    BranchInvariant c a.owner a.savedRef a.after a.stack := by
  rcases hr with ⟨nodup, bound, events⟩
  have fresh : r.next ∉ r.closed := by
    intro mem
    exact Nat.lt_irrefl r.next (bound r.next mem)
  simp only [prepare, BranchInvariant, ReadyInvariant]
  exact ⟨⟨nodup, fun i mem ↦ Nat.lt_succ_of_lt (bound i mem), events⟩,
    fresh, trivial, Nat.lt_succ_self r.next, trivial⟩

theorem finished_invariant (c : Context) (b : Running)
    (hb : BranchInvariant c b.owner b.savedRef b.after b.stack) :
    ReadyInvariant (finishBranch b) := by
  rcases hb with ⟨⟨nodup, bound, events⟩, fresh, _, ownerBound, _⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [finishBranch, List.nodup_cons, fresh, nodup]
  · intro i mem
    simp only [finishBranch, List.mem_cons] at mem ⊢
    rcases mem with eq | mem
    · subst i
      exact ownerBound
    · exact bound i mem
  · simp [finishBranch, events]

theorem step_preserves (c : Context) (h : Compatible c) (s t : State)
    (hs : StateInvariant c s) (step : Step c h s t) : StateInvariant c t := by
  cases step with
  | prepareBranch r => exact prepared_invariant c h r hs
  | startAction a => exact hs
  | finishAction b => exact finished_invariant c b hs
  | startTemplate r => exact ⟨hs, rfl⟩
  | finishTemplate cl =>
    rcases hs with ⟨⟨nodup, bound, events⟩, _⟩
    exact ⟨nodup, bound, by simp [finishClose, events]⟩

inductive Reachable (c : Context) (h : Compatible c) : State → Prop where
  | initial : Reachable c h (.ready initial)
  | step {s t} : Reachable c h s → Step c h s t → Reachable c h t

theorem reachable_invariant (c : Context) (h : Compatible c) (s : State)
    (hs : Reachable c h s) : StateInvariant c s := by
  induction hs with
  | initial => exact initial_invariant
  | step _ transition ih => exact step_preserves c h _ _ ih transition

theorem done_has_no_step (c : Context) (h : Compatible c) (d : Done) (s : State) :
    ¬ Step c h (.done d) s := by
  intro impossible
  cases impossible

theorem prepare_preserves_reference (c : Context) (h : Compatible c) (r : Ready) :
    (prepare c h r).owner = (prepare c h r).savedRef ∧
    (prepare c h r).owner = r.next ∧
    (prepare c h r).stack = [c.selected, c.outside] := by
  simp [prepare]

theorem prepare_is_fresh (c : Context) (h : Compatible c) (r : Ready)
    (hr : ReadyInvariant r) : (prepare c h r).owner ∉ r.closed := by
  simpa [prepare] using next_is_fresh r hr

theorem replay_preserves (c : Context) (h : Compatible c) (r : Ready)
    (hr : ReadyInvariant r) : ReadyInvariant (replay c h r) := by
  rcases hr with ⟨nodup, bound, events⟩
  have fresh : r.next ∉ r.closed := by
    intro mem
    exact Nat.lt_irrefl r.next (bound r.next mem)
  refine ⟨?_, ?_, ?_⟩
  · simp [replay, prepare, startBranch, finishBranch, List.nodup_cons, fresh, nodup]
  · intro i mem
    simp only [replay, prepare, startBranch, finishBranch, List.mem_cons] at mem ⊢
    rcases mem with eq | mem
    · subst i
      exact Nat.lt_succ_self r.next
    · exact Nat.lt_succ_of_lt (bound i mem)
  · simp [replay, prepare, startBranch, finishBranch, events]

theorem replay_stack_selects (c : Context) (h : Compatible c) (r : Ready) :
    selectAudit (startBranch (prepare c h r)).stack = some c.required := by
  simpa [prepare, startBranch] using h.1

theorem close_stack_selects (c : Context) (h : Compatible c) (r : Ready) :
    selectAudit (startClose c h r).stack = some c.required := by
  simpa [startClose] using h.2

theorem many_preserves (c : Context) (h : Compatible c) (qs : List Bool) (r : Ready)
    (hr : ReadyInvariant r) : ReadyInvariant (replayMany c h qs r).2 := by
  induction qs generalizing r with
  | nil => simpa [replayMany] using hr
  | cons q qs ih =>
    simpa [replayMany] using ih (replay c h r) (replay_preserves c h r hr)

theorem replay_reachable (c : Context) (h : Compatible c) (r : Ready)
    (hr : Reachable c h (.ready r)) : Reachable c h (.ready (replay c h r)) := by
  exact .step (.step (.step hr (.prepareBranch r)) (.startAction (prepare c h r)))
    (.finishAction (startBranch (prepare c h r)))

theorem many_reachable (c : Context) (h : Compatible c) (qs : List Bool) (r : Ready)
    (hr : Reachable c h (.ready r)) :
    Reachable c h (.ready (replayMany c h qs r).2) := by
  induction qs generalizing r with
  | nil => simpa [replayMany] using hr
  | cons q qs ih => simpa [replayMany] using ih (replay c h r) (replay_reachable c h r hr)

theorem closed_reachable (c : Context) (h : Compatible c) (qs : List Bool) :
    let r := (replayMany c h qs initial).2
    Reachable c h (.done (finishClose (startClose c h r))) := by
  have hr := many_reachable c h qs initial (Reachable.initial)
  exact .step (.step hr (.startTemplate _)) (.finishTemplate _)

theorem many_answers (c : Context) (h : Compatible c) (qs : List Bool) (r : Ready) :
    (replayMany c h qs r).1 = qs.map answer := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih => simp [replayMany, ih]

theorem many_closed_count (c : Context) (h : Compatible c) (qs : List Bool) (r : Ready) :
    (replayMany c h qs r).2.closed.length = r.closed.length + qs.length := by
  induction qs generalizing r with
  | nil => simp [replayMany]
  | cons q qs ih =>
    simp [replayMany, ih, replay, prepare, startBranch, finishBranch, Nat.add_comm,
      Nat.add_left_comm]

theorem completed_trace (c : Context) (h : Compatible c) (qs : List Bool) :
    let r := (replayMany c h qs initial).2
    let d := finishClose (startClose c h r)
    r.closed.Nodup ∧ d.events = Event.template :: r.closed.map Event.branch ∧
      d.events.length = qs.length + 1 := by
  have inv := many_preserves c h qs initial initial_invariant
  have count := many_closed_count c h qs initial
  have eventLength : (replayMany c h qs initial).2.events.length = qs.length := by
    rw [inv.2.2, List.length_map]
    simpa [initial] using count
  refine ⟨inv.1, ?_, ?_⟩
  · simp [finishClose, startClose, inv.2.2]
  · simp only [finishClose, startClose, List.length_cons, eventLength]

theorem replay_without_close_counterexample :
    let c : Context := ⟨⟨7, true⟩, ⟨8, false⟩, 7⟩
    selectAudit [c.selected, c.outside] = some c.required ∧
      selectAudit [c.outside] ≠ some c.required := by
  decide

theorem close_without_replay_counterexample :
    let c : Context := ⟨⟨8, true⟩, ⟨7, true⟩, 7⟩
    selectAudit [c.outside] = some c.required ∧
      selectAudit [c.selected, c.outside] ≠ some c.required := by
  decide

def exampleContext : Context := ⟨⟨4, false⟩, ⟨7, true⟩, 7⟩

theorem exampleCompatible : Compatible exampleContext := by
  simp [Compatible, exampleContext, selectAudit]

theorem two_branches_example :
    let result := replayMany exampleContext exampleCompatible [true, false] initial
    let doneState := finishClose (startClose exampleContext exampleCompatible result.2)
    result.1 = [1, 2] ∧
      doneState.events = [Event.template, Event.branch 1, Event.branch 0] := by
  decide

#print axioms prepare_is_fresh
#print axioms step_preserves
#print axioms reachable_invariant
#print axioms done_has_no_step
#print axioms replay_preserves
#print axioms many_preserves
#print axioms many_reachable
#print axioms closed_reachable
#print axioms many_answers
#print axioms completed_trace
#print axioms replay_without_close_counterexample
#print axioms close_without_replay_counterexample
#print axioms two_branches_example

end SingleCleanup

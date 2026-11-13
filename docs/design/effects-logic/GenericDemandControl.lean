import GenericDemandAdequacy
import GenericControlOwnership

/-!
A product of the toy expression control and the keyed ownership-control model.
The clause stack is encoded directly as the prefix of frames in clauseControl.
Replay entry and return update the same ownership state used by the existing
GenericControlOwnership.Step; the toy replay completes only on that return.
An external branch-completion relation supplies the intervening run, including
its resulting world. It is not an implementation or proof of branch evaluation.

The toy fragment has no values, substitutions, nested requests or actual Ash
syntax; this is not an Ash simulation, a complete progress theorem, or a proof
of availability, component laws or interpreter behavior.

Raw Step admits replay entry without a policy guard. The reached-cycle theorem
derives a guard for its own entry under its premises; it does not certify every
earlier entry on an arbitrary supplied path. There are no close or finish
transitions. Administrative steps can proceed at ready and consumed markers;
only a ready marker permits replay entry. branchRun produces no result:
the answer supplied to settlement is independent of branchRun, and the toy
value returned to the clause carries no answer. These are material omissions.
-/

namespace GenericDemandControl

open GenericLink GenericControlIntegration GenericReplayBridge GenericReplayIdentity
open GenericDemandAdequacy

variable {Cert Key Capture World Support Reply Answer Owner : Type}

structure Machine (Cert Key Capture World Support Reply : Type) where
  expression : GenericDemand.Expr
  stack : List GenericDemand.Expr
  state : GenericControlOwnership.State GenericDemand.Expr Cert Key Capture World Support Reply

/-- A transition carries the completed toy-use events, never replay entry. -/
inductive Step [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) :
    Machine Cert Key Capture World Support Reply → List GenericDemand.Event →
    Machine Cert Key Capture World Support Reply → Prop where
  | administrative (expression next : GenericDemand.Expr)
      (stack nextStack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (eval : GenericDemand.Step (fun _ ↦ True) expression stack none next nextStack) :
      Step contract subject branchRun outer
        ⟨expression, stack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩ []
        ⟨next, nextStack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .ready nextStack outer⟩⟩
  | administrativeConsumed (expression next : GenericDemand.Expr)
      (stack nextStack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (world : World)
      (support : Support) (demand policy : Language)
      (lookup : ledger subject.key = some
        (⟨subject, support, .consumed demand policy, .consumed⟩ :
          Entry GenericDemand.Expr Cert Key Capture Support Reply))
      (eval : GenericDemand.Step (fun _ ↦ True) expression stack none next nextStack) :
      Step contract subject branchRun outer
        ⟨expression, stack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed stack outer⟩⟩ []
        ⟨next, nextStack, ⟨ledger, world,
          GenericControlOwnership.clauseControl subject.key .consumed nextStack outer⟩⟩
  | replayEnter (stack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (before after : World)
      (support pending : Support) (demand policy : Language) (reply : Reply)
      (branch : Branch GenericDemand.Expr)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after) :
      Step contract subject branchRun outer
        ⟨.action .replay, stack, ⟨ledger, before,
          GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩ []
        ⟨.action .replay, stack,
          ⟨put ledger subject.key (runningEntry subject pending demand policy reply branch stack outer),
            after, GenericControlOwnership.runningControl subject.key branch stack outer⟩⟩
  | branchDone (stack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (before after : World)
      (pending : Support) (demand policy : Language) (reply : Reply) (branch : Branch GenericDemand.Expr)
      (lookup : ledger subject.key = some (runningEntry subject pending demand policy reply branch stack outer))
      (run : branchRun branch before after) (finished : contract.base.finished pending branch after) :
      Step contract subject branchRun outer
        ⟨.action .replay, stack,
          ⟨ledger, before, GenericControlOwnership.runningControl subject.key branch stack outer⟩⟩ []
        ⟨.action .replay, stack,
          ⟨ledger, after, GenericControlOwnership.Item.returnTo subject.key ::
            GenericControlOwnership.clauseControl subject.key .busy stack outer⟩⟩
  | replayReturn (stack : List GenericDemand.Expr)
      (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply) (before after : World)
      (pending residual : Support) (demand policy : Language) (reply : Reply) (answer : Answer)
      (branch : Branch GenericDemand.Expr)
      (lookup : ledger subject.key = some (runningEntry subject pending demand policy reply branch stack outer))
      (finished : contract.base.finished pending branch before)
      (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after) :
      Step contract subject branchRun outer
        ⟨.action .replay, stack,
          ⟨ledger, before, GenericControlOwnership.Item.returnTo subject.key ::
            GenericControlOwnership.clauseControl subject.key .busy stack outer⟩⟩ [.replay]
        ⟨.value, stack, ⟨put ledger subject.key (returnedEntry subject residual demand policy), after,
          GenericControlOwnership.clauseControl subject.key
            (GenericControlOwnership.returnedStatus subject.mode) stack outer⟩⟩

/-- A single product transition is reflected by the actual toy control steps.
    In particular replay enters and runs silently, and is completed at return. -/
theorem step_projects_toy [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr)
    {before after : Machine Cert Key Capture World Support Reply} {events : List GenericDemand.Event}
    (step : Step contract subject branchRun outer before events after) :
    GenericDemand.Steps (fun _ ↦ True) before.expression before.stack events after.expression after.stack := by
  cases step with
  | administrative expression next stack nextStack ledger world support demand policy lookup eval =>
    exact .cons eval (.refl next nextStack)
  | administrativeConsumed expression next stack nextStack ledger world support demand policy lookup eval =>
    exact .cons eval (.refl next nextStack)
  | replayEnter => exact .refl _ _
  | branchDone => exact .refl _ _
  | replayReturn stack => exact .cons (.completed .replay stack trivial) (.refl _ _)

inductive Steps [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr) :
    Machine Cert Key Capture World Support Reply → List GenericDemand.Event →
    Machine Cert Key Capture World Support Reply → Prop where
  | refl (state) : Steps contract subject branchRun outer state [] state
  | cons {first middle last : Machine Cert Key Capture World Support Reply}
      {head tail : List GenericDemand.Event}
      (step : Step contract subject branchRun outer first head middle)
      (rest : Steps contract subject branchRun outer middle tail last) :
      Steps contract subject branchRun outer first (head ++ tail) last

theorem toy_steps_append {succeeds : GenericDemand.Action → Prop}
    {a b c : GenericDemand.Expr} {sa sb sc : List GenericDemand.Expr}
    {first second : List GenericDemand.Event}
    (left : GenericDemand.Steps succeeds a sa first b sb)
    (right : GenericDemand.Steps succeeds b sb second c sc) :
    GenericDemand.Steps succeeds a sa (first ++ second) c sc := by
  induction left with
  | refl => exact right
  | cons step rest ih => simpa [List.append_assoc] using GenericDemand.Steps.cons step (ih right)

/-- Any product execution gives one corresponding toy control execution with
    exactly the same completed replay events. -/
theorem steps_project_toy [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer : List GenericDemand.Expr)
    {before after : Machine Cert Key Capture World Support Reply} {events : List GenericDemand.Event}
    (steps : Steps contract subject branchRun outer before events after) :
    GenericDemand.Steps (fun _ ↦ True) before.expression before.stack events after.expression after.stack := by
  induction steps with
  | refl => exact .refl _ _
  | cons step rest ih => exact toy_steps_append (step_projects_toy contract subject branchRun outer step) ih

/-- A reached replay expression, a policy-covered keyed ready slot, and actual
    entry/run/settlement relations yield one joined retained replay. All three
    product transitions share the same ledger slot and saved clause stack.
    The middle transition remains an abstract, supplied branch run with no
    returned value; the answer supplied to settlement is independent of it.
    The derived policy guard applies to this entry, not all earlier entries. -/
theorem reached_retained_replay_cycle [DecidableEq Key]
    (contract : KeyedContract GenericDemand.Expr Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (retained : subject.mode = .retained)
    (branchRun : Branch GenericDemand.Expr → World → World → Prop)
    (outer stack : List GenericDemand.Expr)
    (initial : Machine Cert Key Capture World Support Reply) (events : List GenericDemand.Event)
    (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply)
    (before enteredWorld finishedWorld after : World)
    (support pending remaining : Support) (policy : Language) (reply : Reply) (answer : Answer)
    (branch : Branch GenericDemand.Expr)
    (lookup : ledger subject.key = some (readyEntry subject support
      (residual (events.map encode) (translatedDemand initial.expression initial.stack))
      (residual (events.map encode) policy)))
    (reached : Steps contract subject branchRun outer initial events
      ⟨.action .replay, stack, ⟨ledger, before,
        GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩)
    (covered : ∀ trace ∈ translatedDemand initial.expression initial.stack, trace ∈ policy)
    (compatible : checkMode subject.mode (residual (events.map encode) policy) = true)
    (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending enteredWorld)
    (run : branchRun branch enteredWorld finishedWorld)
    (finished : contract.base.finished pending branch finishedWorld)
    (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch finishedWorld remaining after) :
    let demand := residual (events.map encode) (translatedDemand initial.expression initial.stack)
    let currentPolicy := residual (events.map encode) policy
    let runningLedger := put ledger subject.key (runningEntry subject pending demand currentPolicy reply branch stack outer)
    let ready := (⟨.action .replay, stack, ⟨ledger, before,
      GenericControlOwnership.clauseControl subject.key .ready stack outer⟩⟩ :
        Machine Cert Key Capture World Support Reply)
    let running := (⟨.action .replay, stack, ⟨runningLedger, enteredWorld,
      GenericControlOwnership.runningControl subject.key branch stack outer⟩⟩ :
        Machine Cert Key Capture World Support Reply)
    let returned := (⟨.action .replay, stack, ⟨runningLedger, finishedWorld,
      GenericControlOwnership.Item.returnTo subject.key ::
        GenericControlOwnership.clauseControl subject.key .busy stack outer⟩⟩ :
        Machine Cert Key Capture World Support Reply)
    let result := (⟨.value, stack, ⟨put runningLedger subject.key
      (returnedEntry subject remaining demand currentPolicy), after,
      GenericControlOwnership.clauseControl subject.key
        (GenericControlOwnership.returnedStatus subject.mode) stack outer⟩⟩ :
        Machine Cert Key Capture World Support Reply)
    PolicyStep (.ready demand currentPolicy) (awaiting subject.mode demand currentPolicy) ∧
    GenericControlOwnership.Step contract subject ready.state running.state ∧
    GenericControlOwnership.Step contract subject returned.state result.state ∧
    Steps contract subject branchRun outer ready [.replay] result ∧
    GenericControlOwnership.ClauseSync subject stack outer result.state ∧
    result.state.ledger subject.key = some (readyEntry subject remaining
      (residual ((events ++ [GenericDemand.Event.replay]).map encode)
        (translatedDemand initial.expression initial.stack))
      (residual ((events ++ [GenericDemand.Event.replay]).map encode) policy)) ∧
    Coverage (.ready
      (residual ((events ++ [GenericDemand.Event.replay]).map encode)
        (translatedDemand initial.expression initial.stack))
      (residual ((events ++ [GenericDemand.Event.replay]).map encode) policy)) ∧
    checkMode subject.mode
      (residual ((events ++ [GenericDemand.Event.replay]).map encode) policy) = true := by
  let demand := residual (events.map encode) (translatedDemand initial.expression initial.stack)
  let currentPolicy := residual (events.map encode) policy
  let runningLedger := put ledger subject.key (runningEntry subject pending demand currentPolicy reply branch stack outer)
  have runningLookup : runningLedger subject.key =
      some (runningEntry subject pending demand currentPolicy reply branch stack outer) := put_same _ _ _
  have toyPath := steps_project_toy contract subject branchRun outer reached
  obtain ⟨tail, head⟩ := reached_replay_head toyPath
  have coverage : Coverage (.ready demand currentPolicy) := residual_mono _ _ _ covered
  refine ⟨policy_entry subject.mode demand currentPolicy tail coverage compatible head, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .enter ledger before enteredWorld support pending demand currentPolicy reply branch stack outer lookup entered
  · exact .resumeReturn runningLedger finishedWorld after pending remaining demand currentPolicy
      reply answer branch stack outer runningLookup finished settled
  · apply Steps.cons (Step.replayEnter stack ledger before enteredWorld support pending demand currentPolicy
      reply branch lookup entered)
    apply Steps.cons (Step.branchDone stack runningLedger enteredWorld finishedWorld pending demand currentPolicy
      reply branch runningLookup run finished)
    apply Steps.cons (Step.replayReturn stack runningLedger finishedWorld after pending remaining demand currentPolicy
      reply answer branch runningLookup finished settled)
    exact .refl _
  · exact GenericControlOwnership.returned_control_synchronized subject runningLedger after remaining
      demand currentPolicy stack outer
  · dsimp only
    rw [put_same]
    simp [readyEntry, returnedEntry, returnedPhase, returned, retained, List.map_append,
      encode, residual_append, residual]
  · exact residual_mono _ _ _ covered
  · have accepted : checkMode .retained currentPolicy = true := by simpa [retained] using compatible
    have next := retained_derivative_compatible currentPolicy accepted
    simpa [retained, List.map_append, encode, residual_append, residual] using next

/- A resource-free instance checks that the joined cycle's component contracts
   are consistent. Its branch run carries no operational meaning. -/
def unitBranch : Branch GenericDemand.Expr := ⟨[], .value⟩

def unitContract : Contract GenericDemand.Expr Unit Unit Unit where
  certificate := fun _ ↦ some ()
  sourceCertificate := fun _ _ ↦ True
  sourceSegment := fun _ ↦ [.value]
  translateFrame := fun _ frame ↦ frame
  ready := fun _ _ ↦ True
  pending := fun _ _ _ ↦ True
  finished := fun _ _ _ ↦ True
  consumed := fun _ _ ↦ True
  framed := fun _ ↦ True
  enter := fun _ _ _ branch _ _ ↦ branch = unitBranch
  settle := fun _ _ _ _ _ _ ↦ True
  enterSound := by
    intro mode s before branch pending after expected ready framed entered cert
    subst branch
    exact ⟨trivial, trivial, rfl, rfl, trivial⟩
  settleSound := by
    intro mode pending branch before residual after finished framed settled
    cases mode <;> exact ⟨trivial, trivial⟩
  settleCertificate := by
    intro mode pending branch before residual after expected settled cert retained
    trivial

def unitKeyed : KeyedContract GenericDemand.Expr Unit Unit Unit Unit Unit Unit Unit Unit where
  base := unitContract
  source := fun _ ↦ unitBranch
  dependencies := fun _ ↦ []
  live := fun _ _ ↦ True
  enter := fun _ _ _ _ _ _ branch _ _ ↦ branch = unitBranch
  settle := fun _ _ _ _ _ _ _ _ _ _ ↦ True
  enterBase := by
    intro subject reply s before branch pending after entered
    exact entered
  settleBase := by
    intro subject reply answer pending branch before residual after settled
    exact settled
  resultDependencies := by
    intro subject reply answer pending branch before residual after finished settled owner member
    cases member

def unitSubject : Subject Unit Unit Unit := ⟨(), (), (), .retained⟩
def unitPolicy : Language := [[.replay, .close, .finish]]
def unitLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ ↦ none) ()
    (readyEntry unitSubject () (translatedDemand (.action .replay) [.action .close]) unitPolicy)
def unitInitial : Machine Unit Unit Unit Unit Unit Unit :=
  ⟨.action .replay, [.action .close], ⟨unitLedger, (),
    GenericControlOwnership.clauseControl () .ready [.action .close] []⟩⟩

/-- A concrete completed replay reaches the same ready ledger with advanced
    demand and policy, while the toy clause proceeds to its saved close. -/
theorem unit_cycle_inhabited :
    ∃ result, Steps unitKeyed unitSubject (fun _ _ _ ↦ True) [] unitInitial [.replay] result ∧
      result.expression = .value ∧ result.stack = [.action .close] ∧
      result.state.ledger () = some (readyEntry unitSubject () [[.close, .finish]] [[.close, .finish]]) := by
  let demand := translatedDemand (.action .replay) [.action .close]
  let runningLedger := put unitLedger ()
    (runningEntry unitSubject () demand unitPolicy () unitBranch [.action .close] [])
  let result : Machine Unit Unit Unit Unit Unit Unit := ⟨.value, [.action .close],
    ⟨put runningLedger () (returnedEntry unitSubject () demand unitPolicy), (),
      GenericControlOwnership.clauseControl () .ready [.action .close] []⟩⟩
  refine ⟨result, ?_, rfl, rfl, ?_⟩
  · apply Steps.cons (Step.replayEnter [.action .close] unitLedger () () () () demand unitPolicy ()
      unitBranch (put_same _ _ _) rfl)
    apply Steps.cons (Step.branchDone [.action .close] runningLedger () () () demand unitPolicy ()
      unitBranch (put_same _ _ _) trivial trivial)
    apply Steps.cons (Step.replayReturn [.action .close] runningLedger () () () () demand unitPolicy () ()
      unitBranch (put_same _ _ _) trivial trivial)
    exact .refl _
  · dsimp [result]
    rw [put_same]
    rfl

def unitMoveSubject : Subject Unit Unit Unit := ⟨(), (), (), .move⟩
def unitConsumedLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ ↦ none) () (returnedEntry unitMoveSubject () [[.replay, .finish]] [[.replay, .finish]])

/-- One keyed slot cannot simultaneously authorize a consumed entry and a
    ready replay entry. This is local to that slot. -/
theorem consumed_slot_not_ready
    (subject : Subject Key Capture Cert)
    (ledger : Ledger GenericDemand.Expr Cert Key Capture Support Reply)
    (support nextSupport : Support) (demand policy nextDemand nextPolicy : Language)
    (consumed : ledger subject.key = some
      (⟨subject, support, .consumed demand policy, .consumed⟩ :
        Entry GenericDemand.Expr Cert Key Capture Support Reply)) :
    ledger subject.key ≠ some (readyEntry subject nextSupport nextDemand nextPolicy) := by
  intro ready
  have entries := Option.some.inj (consumed.symm.trans ready)
  have phases := congrArg (fun entry : Entry GenericDemand.Expr Cert Key Capture Support Reply ↦ entry.phase) entries
  cases phases

/-- Ordinary saved-clause work can continue after a move-mode return, without
    making the consumed continuation available for replay. -/
theorem unit_consumed_can_return_let :
    Step unitKeyed unitMoveSubject (fun _ _ _ ↦ True) []
      ⟨.value, [.value], ⟨unitConsumedLedger, (),
        GenericControlOwnership.clauseControl () .consumed [.value] []⟩⟩ []
      ⟨.value, [], ⟨unitConsumedLedger, (),
        GenericControlOwnership.clauseControl () .consumed [] []⟩⟩ := by
  apply Step.administrativeConsumed .value .value [.value] [] unitConsumedLedger () ()
    [[.finish]] [[.finish]]
  · exact put_same _ _ _
  · exact .returnLet .value []

def unitTwoDemand : Language :=
  translatedDemand (.action .replay) [.action .replay, .action .close]

def unitTwoLedger : Ledger GenericDemand.Expr Unit Unit Unit Unit Unit :=
  put (fun _ ↦ none) () (readyEntry unitSubject () unitTwoDemand exactTwo)

def unitTwoInitial : Machine Unit Unit Unit Unit Unit Unit :=
  ⟨.action .replay, [.action .replay, .action .close], ⟨unitTwoLedger, (),
    GenericControlOwnership.clauseControl () .ready [.action .replay, .action .close] []⟩⟩

/-- Both replay entries in the example satisfy their policy-machine guards. -/
theorem unit_two_replay_guards :
    checkMode .retained exactTwo = true ∧
    PolicyStep (.ready unitTwoDemand exactTwo) (.running unitTwoDemand exactTwo) ∧
    PolicyStep (.ready (derivative .replay unitTwoDemand) (derivative .replay exactTwo))
      (.running (derivative .replay unitTwoDemand) (derivative .replay exactTwo)) := by
  refine ⟨by decide, .enter (tail := [.replay, .close, .finish]) (by decide),
    .enter (tail := [.close, .finish]) (by decide)⟩

/-- In the same two states, the stored demand is covered by its policy and
    retained mode is compatible with that policy. -/
theorem unit_two_full_guards :
    Coverage (.ready unitTwoDemand exactTwo) ∧
    checkMode .retained exactTwo = true ∧
    Coverage (.ready (derivative .replay unitTwoDemand) (derivative .replay exactTwo)) ∧
    checkMode .retained (derivative .replay exactTwo) = true := by
  have same : unitTwoDemand = exactTwo := rfl
  rw [same]
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro trace member
    exact member
  · intro trace member
    exact member

/-- Two successful retained replays execute through the same keyed clause
    boundary. After the first return, the saved let frame exposes the second
    replay. The second return leaves the same key ready for the close demanded
    next; close itself is not a transition in this model. The branch and
    component operations are the resource-free abstract unit instance. -/
theorem unit_two_replays_same_clause :
    ∃ result, Steps unitKeyed unitSubject (fun _ _ _ ↦ True) [] unitTwoInitial
        [.replay, .replay] result ∧
      result.expression = .value ∧ result.stack = [.action .close] ∧
      result.state.control = GenericControlOwnership.clauseControl () .ready [.action .close] [] ∧
      result.state.ledger () = some (readyEntry unitSubject () [[.close, .finish]] [[.close, .finish]]) := by
  let demand₁ := derivative .replay unitTwoDemand
  let policy₁ := derivative .replay exactTwo
  let running₀ := put unitTwoLedger ()
    (runningEntry unitSubject () unitTwoDemand exactTwo () unitBranch
      [.action .replay, .action .close] [])
  let ready₁ := put running₀ () (returnedEntry unitSubject () unitTwoDemand exactTwo)
  let running₁ := put ready₁ ()
    (runningEntry unitSubject () demand₁ policy₁ () unitBranch [.action .close] [])
  let result : Machine Unit Unit Unit Unit Unit Unit := ⟨.value, [.action .close],
    ⟨put running₁ () (returnedEntry unitSubject () demand₁ policy₁), (),
      GenericControlOwnership.clauseControl () .ready [.action .close] []⟩⟩
  have firstReady : unitTwoLedger () = some (readyEntry unitSubject () unitTwoDemand exactTwo) :=
    put_same _ _ _
  have secondReady : ready₁ () = some (readyEntry unitSubject () demand₁ policy₁) := by
    dsimp [ready₁]
    rw [put_same]
    rfl
  refine ⟨result, ?_, rfl, rfl, rfl, ?_⟩
  · apply Steps.cons (Step.replayEnter [.action .replay, .action .close] unitTwoLedger
      () () () () unitTwoDemand exactTwo () unitBranch firstReady rfl)
    apply Steps.cons (Step.branchDone [.action .replay, .action .close] running₀ () () ()
      unitTwoDemand exactTwo () unitBranch (put_same _ _ _) trivial trivial)
    apply Steps.cons (Step.replayReturn [.action .replay, .action .close] running₀ () () () ()
      unitTwoDemand exactTwo () () unitBranch (put_same _ _ _) trivial trivial)
    apply Steps.cons (Step.administrative .value (.action .replay)
      [.action .replay, .action .close] [.action .close] ready₁ () () demand₁ policy₁
      secondReady (.returnLet _ _))
    apply Steps.cons (Step.replayEnter [.action .close] ready₁ () () () () demand₁ policy₁ ()
      unitBranch secondReady rfl)
    apply Steps.cons (Step.branchDone [.action .close] running₁ () () () demand₁ policy₁ ()
      unitBranch (put_same _ _ _) trivial trivial)
    apply Steps.cons (Step.replayReturn [.action .close] running₁ () () () () demand₁ policy₁ () ()
      unitBranch (put_same _ _ _) trivial trivial)
    exact .refl _
  · dsimp [result]
    rw [put_same]
    rfl

end GenericDemandControl

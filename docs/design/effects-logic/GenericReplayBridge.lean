import GenericLink

/-!
Conditional replay bridge for the bounded witness calculus. A component supplies
realization and settlement relations and proves their local laws. This file
connects those laws to the policy ledger and the suspended control shape.
It does not model evaluation inside a branch, effect traces, close, progress,
recursive capture, or a simulation of Ash. The abstract source-certificate
predicate is not proved to identify an original selected frame. Component
contracts contain no continuation key, policy, reply, or answer, so this
composes separate facts; it does not prove they refer to one runtime execution.
-/

namespace GenericReplayBridge

open GenericLink

variable {Frame Cert Key World Support : Type}

/-- The selected handler remains the last frame of the realized segment. -/
structure Branch (Frame : Type) where
  inner : List Frame
  selected : Frame

def Branch.frames (branch : Branch Frame) : List Frame := branch.inner ++ [branch.selected]

def Certified (certificate : Frame → Option Cert) (expected : Cert)
    (branch : Branch Frame) : Prop := certificate branch.selected = some expected

inductive Item (Frame Key : Type) where
  | frame (value : Frame)
  | returnTo (key : Key)
  | busy (key : Key)
  deriving DecidableEq

def savedControl (key : Key) (clausePrefix outer : List Frame) : List (Item Frame Key) :=
  clausePrefix.map Item.frame ++ [Item.busy key] ++ outer.map Item.frame

def runningControl (branch : Branch Frame) (key : Key) (clausePrefix outer : List Frame) :
    List (Item Frame Key) :=
  branch.frames.map Item.frame ++ Item.returnTo key :: savedControl key clausePrefix outer

/-- The return-marker pop leaves every saved frame in place. This is only the
    structural pop, not evaluation of the branch that reaches the marker. -/
inductive ControlReturn (key : Key) : List (Item Frame Key) → List (Item Frame Key) → Prop where
  | pop (clausePrefix outer : List Frame) :
      ControlReturn key (Item.returnTo key :: savedControl key clausePrefix outer)
        (savedControl key clausePrefix outer)

/-- Enter restores the selected frame in the segment above the saved clause. -/
theorem selected_handler_installed (certificate : Frame → Option Cert) (expected : Cert)
    (branch : Branch Frame) (key : Key) (clausePrefix outer : List Frame)
    (certified : Certified certificate expected branch) :
    ∃ selected, Item.frame selected ∈ runningControl branch key clausePrefix outer ∧
      certificate selected = some expected := by
  refine ⟨branch.selected, ?_, certified⟩
  simp [runningControl, Branch.frames]

/-- Local laws are assumptions about real component operations, not interface declarations.
    `finished` is established by a separate branch-evaluation argument at the return marker.
    `framed` permits valid mutation of outside state; it is not store equality. -/
structure Contract (Frame Cert World Support : Type) where
  certificate : Frame → Option Cert
  sourceCertificate : Support → Cert → Prop
  sourceSegment : Support → List Frame
  translateFrame : Support → Frame → Frame
  ready : Support → World → Prop
  pending : Support → Branch Frame → World → Prop
  finished : Support → Branch Frame → World → Prop
  consumed : Support → World → Prop
  framed : World → Prop
  enter : Mode → Support → World → Branch Frame → Support → World → Prop
  settle : Mode → Support → Branch Frame → World → Support → World → Prop
  enterSound : ∀ mode s before branch pendingSupport after expected,
    ready s before → framed before → enter mode s before branch pendingSupport after →
    sourceCertificate s expected →
    pending pendingSupport branch after ∧ framed after ∧ Certified certificate expected branch ∧
      branch.frames = (sourceSegment s).map (translateFrame s) ∧
      sourceCertificate pendingSupport expected
  settleSound : ∀ mode pending branch before residual after,
    finished pending branch before → framed before →
    settle mode pending branch before residual after →
    framed after ∧ match mode with
      | .move => consumed residual after
      | .retained => ready residual after
  settleCertificate : ∀ mode pending branch before residual after expected,
    settle mode pending branch before residual after → sourceCertificate pending expected →
    mode = .retained → sourceCertificate residual expected

def awaiting (mode : Mode) (demand policy : Language) : PolicyState :=
  match mode with
  | .move => .moveRunning demand policy
  | .retained => .running demand policy

def returned (mode : Mode) (demand policy : Language) : PolicyState :=
  match mode with
  | .move => .consumed (derivative .replay demand) (derivative .replay policy)
  | .retained => .ready (derivative .replay demand) (derivative .replay policy)

/-- Mode compatibility supplies the stricter move guard at the actual entry. -/
theorem policy_entry (mode : Mode) (demand policy : Language) (tail : List Use)
    (covered : Coverage (.ready demand policy)) (compatible : checkMode mode policy = true)
    (demanded : Use.replay :: tail ∈ demand) :
    PolicyStep (.ready demand policy) (awaiting mode demand policy) := by
  cases mode with
  | move => exact move_compatible_policy_entry covered compatible demanded
  | retained => exact .enter demanded

theorem policy_return (mode : Mode) (demand policy : Language) :
    PolicyStep (awaiting mode demand policy) (returned mode demand policy) := by
  cases mode with
  | move => exact .moveReturn
  | retained => exact .returnReplay

/-- Every accepted retained trace remains mode-compatible after one replay. -/
theorem retained_derivative_compatible (policy : Language)
    (compatible : checkMode .retained policy = true) :
    checkMode .retained (derivative .replay policy) = true := by
  apply (check_mode_correct .retained _).mpr
  intro trace member
  have original : Use.replay :: trace ∈ policy :=
    (mem_derivative .replay policy trace).mp member
  have shape := (check_mode_correct .retained policy).mp compatible _ original
  exact shape

def replayDerivatives : Nat → Language → Language
  | 0, policy => policy
  | n + 1, policy => replayDerivatives n (derivative .replay policy)

/-- The finite-policy result applies after any finite number of derivatives;
    once the finite policy is empty, compatibility holds vacuously. -/
theorem retained_replay_derivatives_compatible (count : Nat) (policy : Language)
    (compatible : checkMode .retained policy = true) :
    checkMode .retained (replayDerivatives count policy) = true := by
  induction count generalizing policy with
  | zero => exact compatible
  | succ count ih => exact ih _ (retained_derivative_compatible policy compatible)

/-- A successful move has no further demanded replay or close. -/
theorem move_residual_is_final (demand policy : Language)
    (covered : Coverage (.ready demand policy)) (compatible : checkMode .move policy = true) :
    ∀ suffix ∈ derivative .replay demand, suffix = [Use.finish] := by
  intro suffix member
  exact move_compatibility_supplies_guard demand policy covered compatible suffix
    ((mem_derivative .replay demand suffix).mp member)

/-- Entry follows from the supplied component laws and a completed entry relation.
    Interpreter validity is not represented separately. -/
theorem entry_bridge (contract : Contract Frame Cert World Support)
    (mode : Mode) (s : Support) (before : World) (branch : Branch Frame)
    (pending : Support) (after : World) (expected : Cert)
    (key : Key) (clausePrefix outer : List Frame) (demand policy : Language)
    (tail : List Use) (ready : contract.ready s before)
    (outside : contract.framed before)
    (entry : contract.enter mode s before branch pending after)
    (retainedCertificate : contract.sourceCertificate s expected)
    (covered : Coverage (.ready demand policy)) (compatible : checkMode mode policy = true)
    (demanded : Use.replay :: tail ∈ demand) :
    contract.pending pending branch after ∧ contract.framed after ∧
    branch.frames = (contract.sourceSegment s).map (contract.translateFrame s) ∧
    contract.sourceCertificate pending expected ∧
    (∃ selected, Item.frame selected ∈ runningControl branch key clausePrefix outer ∧
      contract.certificate selected = some expected) ∧
    PolicyStep (.ready demand policy) (awaiting mode demand policy) ∧
    Coverage (awaiting mode demand policy) := by
  obtain ⟨branchPending, outsideAfter, certified, ordered, pendingCertificate⟩ :=
    contract.enterSound mode s before branch pending after expected ready outside entry
      retainedCertificate
  have step := policy_entry mode demand policy tail covered compatible demanded
  exact ⟨branchPending, outsideAfter, ordered, pendingCertificate,
    selected_handler_installed contract.certificate expected branch key clausePrefix outer certified,
    step, policy_step_preserves_coverage step covered⟩

/-- Settlement restores the saved clause and gives the mode-specific residual ledger.
    Reaching the return marker and establishing `finished` remain separate obligations. -/
theorem return_bridge (contract : Contract Frame Cert World Support)
    (mode : Mode) (pending : Support) (branch : Branch Frame) (before : World)
    (residual : Support) (after : World) (expected : Cert) (key : Key)
    (clausePrefix outer : List Frame)
    (demand policy : Language) (finished : contract.finished pending branch before)
    (outside : contract.framed before)
    (settled : contract.settle mode pending branch before residual after)
    (pendingCertificate : contract.sourceCertificate pending expected)
    (covered : Coverage (awaiting mode demand policy)) :
    contract.framed after ∧
    (match mode with
      | .move => contract.consumed residual after
      | .retained => contract.ready residual after) ∧
    (mode = .retained → contract.sourceCertificate residual expected) ∧
    PolicyStep (awaiting mode demand policy) (returned mode demand policy) ∧
    Coverage (returned mode demand policy) ∧
    ControlReturn key (Item.returnTo key :: savedControl key clausePrefix outer)
      (savedControl key clausePrefix outer) := by
  obtain ⟨outsideAfter, status⟩ :=
    contract.settleSound mode pending branch before residual after finished outside settled
  have step := policy_return mode demand policy
  have residualCertificate := contract.settleCertificate mode pending branch before residual
    after expected settled pendingCertificate
  cases mode with
  | move =>
    exact ⟨outsideAfter, status, residualCertificate, step,
      policy_step_preserves_coverage step covered, .pop clausePrefix outer⟩
  | retained =>
    exact ⟨outsideAfter, status, residualCertificate, step,
      policy_step_preserves_coverage step covered, .pop clausePrefix outer⟩

/-! A tiny inhabited contract checks that the generic premises are consistent.
It contains no resources, interpreter effects, or meaningful outside state. -/

def exampleContract : Contract Nat Nat Nat Nat where
  certificate := some
  sourceCertificate := Eq
  sourceSegment := fun s ↦ [1, 2, s]
  translateFrame := fun _ frame ↦ frame
  ready := fun _ world ↦ world = 0
  pending := fun _ _ world ↦ world = 0
  finished := fun _ _ world ↦ world = 0
  consumed := fun _ world ↦ world = 1
  framed := fun _ ↦ True
  enter := fun _ s _ branch pending after ↦
    branch.inner = [1, 2] ∧ branch.selected = s ∧ pending = s ∧ after = 0
  settle := fun mode pending _ _ residual after ↦
    residual = pending ∧ after = (match mode with | .move => 1 | .retained => 0)
  enterSound := by
    intro mode s before branch pending after expected _ _ entered selected
    rcases entered with ⟨inner, eq, rfl, rfl⟩
    subst expected
    exact ⟨rfl, trivial, by simpa [Certified] using eq, by simp [Branch.frames, inner, eq], rfl⟩
  settleSound := by
    intro mode pending branch before residual after _ _ settled
    rcases settled with ⟨_, rfl⟩
    cases mode <;> simp
  settleCertificate := by
    intro mode pending branch before residual after expected settled source _
    exact settled.1.trans source

def exampleBranch : Branch Nat := ⟨[1, 2], 7⟩

/-- A retained branch under the exact-two policy passes the generic entry bridge. -/
theorem retained_entry_example :
    ∃ selected, Item.frame selected ∈ runningControl exampleBranch 9 [8] [6] ∧
      exampleContract.certificate selected = some 7 := by
  have result := entry_bridge exampleContract .retained 7 0 exampleBranch 7 0 7
    9 [8] [6] exactTwo exactTwo [.replay, .close, .finish]
    (by rfl) (by trivial) (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl)
    (by intro trace member; exact member) (by decide) (by decide)
  exact result.2.2.2.2.1

/-- Both mode-specific settlement conclusions can be realized by this toy contract. -/
theorem settlement_examples :
    exampleContract.consumed 7 1 ∧ exampleContract.ready 7 0 := by
  have moved := return_bridge exampleContract .move 7 exampleBranch 0 7 1 7
    9 [8] [6] oneShot oneShot (by rfl) (by trivial) (by exact ⟨rfl, rfl⟩) (by rfl)
    (by intro trace member; exact member)
  have retained := return_bridge exampleContract .retained 7 exampleBranch 0 7 0 7
    9 [8] [6] exactTwo exactTwo (by rfl) (by trivial) (by exact ⟨rfl, rfl⟩) (by rfl)
    (by intro trace member; exact member)
  exact ⟨moved.2.1, retained.2.1⟩

end GenericReplayBridge

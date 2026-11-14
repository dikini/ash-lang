import GenericReplayBridge

/-!
One-key replay/ledger adapter for the bounded generic witness model. Component
realization and settlement remain external relations with explicit local laws.
`Reply` and `Answer` are Lean-level types; this is not a proof of Ash typing.
The model excludes nested or concurrent captures, effect traces, branch
evaluation, and runtime owner extraction. In particular, the component
relations' implementation must really respect the key and capture arguments.
The ledger map supplies at most one entry per key. It does not ensure that
every entry's stored key matches its lookup key or that different keys cannot
name the same owned capture. Those require separate global invariants.
-/

namespace GenericReplayIdentity

open GenericLink GenericReplayBridge

variable {Frame Cert Key Capture World Support Reply Answer Owner : Type}

/-- Immutable replay identity; the source capture is not inferred from a type. -/
structure Subject (Key Capture Cert : Type) where
  key : Key
  capture : Capture
  certificate : Cert
  mode : Mode

inductive Phase (Frame Key Reply : Type) where
  | ready
  | running (reply : Reply) (branch : Branch Frame) (saved : List (Item Frame Key))
  | consumed

structure Entry (Frame Cert Key Capture Support Reply : Type) where
  subject : Subject Key Capture Cert
  support : Support
  policy : PolicyState
  phase : Phase Frame Key Reply

abbrev Ledger (Frame Cert Key Capture Support Reply : Type) :=
  Key → Option (Entry Frame Cert Key Capture Support Reply)

def put [DecidableEq Key] (ledger : Ledger Frame Cert Key Capture Support Reply)
    (key : Key) (entry : Entry Frame Cert Key Capture Support Reply) :
    Ledger Frame Cert Key Capture Support Reply :=
  fun k ↦ if k = key then some entry else ledger k

theorem put_same [DecidableEq Key] (ledger : Ledger Frame Cert Key Capture Support Reply)
    (key : Key) (entry : Entry Frame Cert Key Capture Support Reply) :
    put ledger key entry key = some entry := by simp [put]

theorem put_other [DecidableEq Key] (ledger : Ledger Frame Cert Key Capture Support Reply)
    (key other : Key) (entry : Entry Frame Cert Key Capture Support Reply)
    (different : other ≠ key) : put ledger key entry other = ledger other := by
  simp [put, different]

def readyEntry (subject : Subject Key Capture Cert) (support : Support)
    (demand policy : Language) : Entry Frame Cert Key Capture Support Reply :=
  ⟨subject, support, .ready demand policy, .ready⟩

def runningEntry (subject : Subject Key Capture Cert) (support : Support)
    (demand policy : Language) (reply : Reply) (branch : Branch Frame)
    (clausePrefix outer : List Frame) : Entry Frame Cert Key Capture Support Reply :=
  ⟨subject, support, awaiting subject.mode demand policy,
    .running reply branch (savedControl subject.key clausePrefix outer)⟩

def returnedPhase (mode : Mode) : Phase Frame Key Reply :=
  match mode with
  | .move => .consumed
  | .retained => .ready

def returnedEntry (subject : Subject Key Capture Cert) (support : Support)
    (demand policy : Language) : Entry Frame Cert Key Capture Support Reply :=
  ⟨subject, support, returned subject.mode demand policy, returnedPhase subject.mode⟩

/-- One ledger key cannot name two different immutable capture subjects. -/
theorem slot_subject_unique (ledger : Ledger Frame Cert Key Capture Support Reply)
    (key : Key) (left right : Entry Frame Cert Key Capture Support Reply)
    (leftLookup : ledger key = some left) (rightLookup : ledger key = some right) :
    left.subject = right.subject := by
  have same : left = right := Option.some.inj (leftLookup.symm.trans rightLookup)
  exact congrArg (fun entry : Entry Frame Cert Key Capture Support Reply ↦ entry.subject) same

/-- A running slot cannot also be a ready slot. -/
theorem running_not_ready (ledger : Ledger Frame Cert Key Capture Support Reply)
    (subject : Subject Key Capture Cert) (pending support : Support)
    (demand policy demand' policy' : Language) (reply : Reply) (branch : Branch Frame)
    (clausePrefix outer : List Frame)
    (running : ledger subject.key =
      some (runningEntry subject pending demand policy reply branch clausePrefix outer)) :
    ledger subject.key ≠ some (readyEntry subject support demand' policy') := by
  intro ready
  have same : runningEntry subject pending demand policy reply branch clausePrefix outer =
      (readyEntry subject support demand' policy' : Entry Frame Cert Key Capture Support Reply) :=
    Option.some.inj (running.symm.trans ready)
  have phase := congrArg (fun entry : Entry Frame Cert Key Capture Support Reply ↦ entry.phase) same
  cases phase

/-- A result is valid only while every owner in its supplied dependency list remains live. -/
def ResultSafe (dependencies : Answer → List Owner) (live : World → Owner → Prop)
    (answer : Answer) (world : World) : Prop :=
  ∀ owner ∈ dependencies answer, live world owner

/-- The indexed operations and local laws must be supplied by actual components.
    The laws connect the keyed operations to the separate generic replay contract.
    The dependency producer and liveness predicate are themselves assumptions. -/
structure KeyedContract (Frame Cert Key Capture World Support Reply Answer Owner : Type) where
  base : Contract Frame Cert World Support
  source : Capture → Branch Frame
  dependencies : Answer → List Owner
  live : World → Owner → Prop
  enter : Key → Capture → Mode → Reply → Support → World → Branch Frame → Support → World → Prop
  settle : Key → Capture → Mode → Reply → Answer → Support → Branch Frame → World → Support → World → Prop
  enterBase : ∀ (subject : Subject Key Capture Cert) reply s before branch pending after,
    enter subject.key subject.capture subject.mode reply s before branch pending after →
    base.enter subject.mode s before branch pending after
  settleBase : ∀ (subject : Subject Key Capture Cert) reply answer pending branch before residual after,
    settle subject.key subject.capture subject.mode reply answer pending branch before residual after →
    base.settle subject.mode pending branch before residual after
  resultDependencies : ∀ (subject : Subject Key Capture Cert) reply answer pending branch
      before residual after,
    base.finished pending branch before →
    settle subject.key subject.capture subject.mode reply answer pending branch before residual after →
    ResultSafe dependencies live answer after

/-- Source authenticity is a separate obligation on the actual capture. -/
def SourceBound (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (support : Support) : Prop :=
  contract.base.certificate (contract.source subject.capture).selected = some subject.certificate ∧
  contract.base.sourceSegment support = (contract.source subject.capture).frames ∧
  contract.base.sourceCertificate support subject.certificate

/-- A retained template remains bound to the original source segment.
    These are additional component laws, not consequences of certificate transport. -/
structure SegmentLaws
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner) : Prop where
  entry : ∀ (subject : Subject Key Capture Cert) reply support before branch pending after,
    contract.enter subject.key subject.capture subject.mode reply support before branch pending after →
    contract.base.sourceSegment support = (contract.source subject.capture).frames →
    contract.base.sourceSegment pending = (contract.source subject.capture).frames
  retained : ∀ (subject : Subject Key Capture Cert) reply answer pending branch before residual after,
    subject.mode = .retained →
    contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after →
    contract.base.sourceSegment pending = (contract.source subject.capture).frames →
    contract.base.sourceSegment residual = (contract.source subject.capture).frames

theorem source_bound_after_entry
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (laws : SegmentLaws contract) (subject : Subject Key Capture Cert) (reply : Reply)
    (support : Support) (before : World) (branch : Branch Frame) (pending : Support) (after : World)
    (bound : SourceBound contract subject support) (ready : contract.base.ready support before)
    (framed : contract.base.framed before)
    (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after) :
    SourceBound contract subject pending := by
  have entry := contract.enterBase subject reply support before branch pending after entered
  have sound := contract.base.enterSound subject.mode support before branch pending after
    subject.certificate ready framed entry bound.2.2
  exact ⟨bound.1, laws.entry subject reply support before branch pending after entered bound.2.1,
    sound.2.2.2.2⟩

theorem source_bound_after_retained_return
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (laws : SegmentLaws contract) (subject : Subject Key Capture Cert) (reply : Reply)
    (answer : Answer) (pending : Support) (branch : Branch Frame) (before : World)
    (residual : Support) (after : World) (retained : subject.mode = .retained)
    (bound : SourceBound contract subject pending)
    (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after) :
    SourceBound contract subject residual := by
  have settlement := contract.settleBase subject reply answer pending branch before residual after settled
  have cert := contract.base.settleCertificate subject.mode pending branch before residual after
    subject.certificate settlement bound.2.2 retained
  exact ⟨bound.1, laws.retained subject reply answer pending branch before residual after
    retained settled bound.2.1, cert⟩

/-- A transition commits the keyed entry only after looking up that exact ready slot. -/
inductive EntryStep [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply) :
    Ledger Frame Cert Key Capture Support Reply → World → World →
      Ledger Frame Cert Key Capture Support Reply → Prop where
  | start {ledger before after} (support pending : Support) (branch : Branch Frame)
      (clausePrefix outer : List Frame)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after) :
      EntryStep contract subject demand policy reply ledger before after
        (put ledger subject.key (runningEntry subject pending demand policy reply branch clausePrefix outer))

/-- A return transition must read the exact running slot, including reply and branch. -/
inductive ReturnStep [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
    (answer : Answer) :
    Ledger Frame Cert Key Capture Support Reply → World → World →
      Ledger Frame Cert Key Capture Support Reply → Prop where
  | settle {ledger before after} (pending residual : Support) (branch : Branch Frame)
      (clausePrefix outer : List Frame)
      (lookup : ledger subject.key =
        some (runningEntry subject pending demand policy reply branch clausePrefix outer))
      (finished : contract.base.finished pending branch before)
      (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after) :
      ReturnStep contract subject demand policy reply answer ledger before after
        (put ledger subject.key (returnedEntry subject residual demand policy))

/-- Entry preserves every other ledger slot and installs the same keyed subject,
    reply, branch, source-certificate and suspended clause in its running slot. -/
theorem entry_preserves_key [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (ledger : Ledger Frame Cert Key Capture Support Reply) (subject : Subject Key Capture Cert)
    (support : Support) (demand policy : Language) (reply : Reply)
    (before : World) (branch : Branch Frame) (pending : Support) (after : World)
    (clausePrefix outer : List Frame) (tail : List Use)
    (lookup : ledger subject.key = some (readyEntry subject support demand policy))
    (sourceBound : SourceBound contract subject support)
    (ready : contract.base.ready support before) (framed : contract.base.framed before)
    (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after)
    (covered : Coverage (.ready demand policy))
    (compatible : checkMode subject.mode policy = true)
    (demanded : Use.replay :: tail ∈ demand) :
    let next := put ledger subject.key
      (runningEntry subject pending demand policy reply branch clausePrefix outer)
    EntryStep contract subject demand policy reply ledger before after next ∧
    next subject.key = some (runningEntry subject pending demand policy reply branch clausePrefix outer) ∧
    (∀ other, other ≠ subject.key → next other = ledger other) ∧
    contract.base.pending pending branch after ∧ contract.base.framed after ∧
    branch.frames = ((contract.source subject.capture).frames).map
      (contract.base.translateFrame support) ∧
    contract.base.certificate (contract.source subject.capture).selected =
      contract.base.certificate branch.selected ∧
    contract.base.sourceCertificate pending subject.certificate ∧
    PolicyStep (.ready demand policy) (awaiting subject.mode demand policy) ∧
    Coverage (awaiting subject.mode demand policy) := by
  have relation := contract.enterBase subject reply support before branch pending after entered
  obtain ⟨p, f, ordered, pendingCert, _, policyStep, policyCoverage⟩ :=
    entry_bridge contract.base subject.mode support before branch pending after subject.certificate
      subject.key clausePrefix outer demand policy tail ready framed relation sourceBound.2.2
      covered compatible demanded
  have selected := contract.base.enterSound subject.mode support before branch pending after
    subject.certificate ready framed relation sourceBound.2.2 |>.2.2.1
  refine ⟨.start support pending branch clausePrefix outer lookup entered,
    put_same _ _ _, fun other different ↦ put_other _ _ _ _ different, p, f, ?_, ?_,
    pendingCert, policyStep, policyCoverage⟩
  · simpa [sourceBound.2.1] using ordered
  · exact sourceBound.1.trans selected.symm

/-- Return uses the reply and capture in the running slot. It updates that slot,
    preserves other slots, and validates the answer's supplied owner dependencies.
    Branch completion and the keyed settlement remain explicit premises. -/
theorem return_preserves_key [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (ledger : Ledger Frame Cert Key Capture Support Reply) (subject : Subject Key Capture Cert)
    (pending : Support) (demand policy : Language) (reply : Reply) (answer : Answer)
    (branch : Branch Frame) (before : World) (residual : Support) (after : World)
    (clausePrefix outer : List Frame)
    (lookup : ledger subject.key =
      some (runningEntry subject pending demand policy reply branch clausePrefix outer))
    (finished : contract.base.finished pending branch before)
    (framed : contract.base.framed before)
    (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after)
    (pendingCert : contract.base.sourceCertificate pending subject.certificate)
    (covered : Coverage (awaiting subject.mode demand policy)) :
    let next := put ledger subject.key (returnedEntry subject residual demand policy)
    ReturnStep contract subject demand policy reply answer ledger before after next ∧
    next subject.key = some (returnedEntry subject residual demand policy) ∧
    (∀ other, other ≠ subject.key → next other = ledger other) ∧
    contract.base.framed after ∧
    (subject.mode = .move → contract.base.consumed residual after) ∧
    (subject.mode = .retained → contract.base.ready residual after) ∧
    (subject.mode = .retained → contract.base.sourceCertificate residual subject.certificate) ∧
    ResultSafe contract.dependencies contract.live answer after ∧
    Coverage (returned subject.mode demand policy) ∧
    ControlReturn subject.key
      (Item.returnTo subject.key :: savedControl subject.key clausePrefix outer)
      (savedControl subject.key clausePrefix outer) := by
  have relation := contract.settleBase subject reply answer pending branch before residual after settled
  obtain ⟨f, _status, cert, _, coverage, restore⟩ :=
    return_bridge contract.base subject.mode pending branch before residual after subject.certificate
      subject.key clausePrefix outer demand policy finished framed relation pendingCert covered
  refine ⟨.settle pending residual branch clausePrefix outer lookup finished settled,
    put_same _ _ _, fun other different ↦ put_other _ _ _ _ different,
    f, ?_, ?_, cert, contract.resultDependencies subject reply answer pending branch before
      residual after finished settled, coverage, restore⟩
  · intro isMove
    have localLaw := contract.base.settleSound subject.mode pending branch before residual after
      finished framed relation
    rw [isMove] at localLaw
    exact localLaw.2
  · intro isRetained
    have localLaw := contract.base.settleSound subject.mode pending branch before residual after
      finished framed relation
    rw [isRetained] at localLaw
    exact localLaw.2

/-- Premises that make a raw entry admissible in this bounded model. -/
structure EntryReady
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (support : Support) (demand policy : Language)
    (world : World) : Prop where
  source : SourceBound contract subject support
  component : contract.base.ready support world
  framed : contract.base.framed world
  coverage : Coverage (.ready demand policy)
  compatible : checkMode subject.mode policy = true
  demanded : ∃ tail, Use.replay :: tail ∈ demand

/-- Unlike EntryStep, this constructor includes every entry theorem premise.
    It remains an abstract transition, not an Ash operational rule. -/
inductive CertifiedEntryStep [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply) :
    Ledger Frame Cert Key Capture Support Reply → World → World →
      Ledger Frame Cert Key Capture Support Reply → Prop where
  | start {ledger before after} (support pending : Support) (branch : Branch Frame)
      (clausePrefix outer : List Frame)
      (lookup : ledger subject.key = some (readyEntry subject support demand policy))
      (ready : EntryReady contract subject support demand policy before)
      (entered : contract.enter subject.key subject.capture subject.mode reply support before branch pending after) :
      CertifiedEntryStep contract subject demand policy reply ledger before after
        (put ledger subject.key (runningEntry subject pending demand policy reply branch clausePrefix outer))

/-- Every certified entry is a raw entry and preserves the linked facts. -/
theorem certified_entry_preserves [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
    (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (step : CertifiedEntryStep contract subject demand policy reply ledger before after next) :
    EntryStep contract subject demand policy reply ledger before after next ∧
    ∃ support pending branch clausePrefix outer,
      ledger subject.key = some (readyEntry subject support demand policy) ∧
      next = put ledger subject.key (runningEntry subject pending demand policy reply branch clausePrefix outer) ∧
      next subject.key = some (runningEntry subject pending demand policy reply branch clausePrefix outer) ∧
      (∀ other, other ≠ subject.key → next other = ledger other) ∧
      contract.base.pending pending branch after ∧ contract.base.framed after ∧
      branch.frames = ((contract.source subject.capture).frames).map
        (contract.base.translateFrame support) ∧
      contract.base.certificate (contract.source subject.capture).selected =
        contract.base.certificate branch.selected ∧
      contract.base.sourceCertificate pending subject.certificate ∧
      PolicyStep (.ready demand policy) (awaiting subject.mode demand policy) ∧
      Coverage (awaiting subject.mode demand policy) := by
  cases step with
  | start support pending branch clausePrefix outer lookup ready entered =>
    obtain ⟨tail, demanded⟩ := ready.demanded
    have result := entry_preserves_key contract ledger subject support demand policy reply before
      branch pending after clausePrefix outer tail lookup ready.source ready.component ready.framed
      entered ready.coverage ready.compatible demanded
    exact ⟨result.1, support, pending, branch, clausePrefix, outer, lookup, rfl, result.2⟩

/-- Premises needed at the actual return marker. -/
structure ReturnReady
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (pending : Support) (branch : Branch Frame)
    (demand policy : Language) (world : World) : Prop where
  finished : contract.base.finished pending branch world
  framed : contract.base.framed world
  certificate : contract.base.sourceCertificate pending subject.certificate
  coverage : Coverage (awaiting subject.mode demand policy)

inductive CertifiedReturnStep [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply)
    (answer : Answer) :
    Ledger Frame Cert Key Capture Support Reply → World → World →
      Ledger Frame Cert Key Capture Support Reply → Prop where
  | settle {ledger before after} (pending residual : Support) (branch : Branch Frame)
      (clausePrefix outer : List Frame)
      (lookup : ledger subject.key =
        some (runningEntry subject pending demand policy reply branch clausePrefix outer))
      (ready : ReturnReady contract subject pending branch demand policy before)
      (settled : contract.settle subject.key subject.capture subject.mode reply answer pending branch before residual after) :
      CertifiedReturnStep contract subject demand policy reply answer ledger before after
        (put ledger subject.key (returnedEntry subject residual demand policy))

/-- Every certified return is a raw return and preserves the linked facts. -/
theorem certified_return_preserves [DecidableEq Key]
    (contract : KeyedContract Frame Cert Key Capture World Support Reply Answer Owner)
    (subject : Subject Key Capture Cert) (demand policy : Language) (reply : Reply) (answer : Answer)
    (ledger next : Ledger Frame Cert Key Capture Support Reply) (before after : World)
    (step : CertifiedReturnStep contract subject demand policy reply answer ledger before after next) :
    ReturnStep contract subject demand policy reply answer ledger before after next ∧
    ∃ pending residual branch clausePrefix outer,
      ledger subject.key = some (runningEntry subject pending demand policy reply branch clausePrefix outer) ∧
      next = put ledger subject.key (returnedEntry subject residual demand policy) ∧
      next subject.key = some (returnedEntry subject residual demand policy) ∧
      (∀ other, other ≠ subject.key → next other = ledger other) ∧
      contract.base.framed after ∧
      (subject.mode = .move → contract.base.consumed residual after) ∧
      (subject.mode = .retained → contract.base.ready residual after) ∧
      (subject.mode = .retained → contract.base.sourceCertificate residual subject.certificate) ∧
      ResultSafe contract.dependencies contract.live answer after ∧
      Coverage (returned subject.mode demand policy) ∧
      ControlReturn subject.key
        (Item.returnTo subject.key :: savedControl subject.key clausePrefix outer)
        (savedControl subject.key clausePrefix outer) := by
  cases step with
  | settle pending residual branch clausePrefix outer lookup ready settled =>
    have result := return_preserves_key contract ledger subject pending demand policy reply answer
      branch before residual after clausePrefix outer lookup ready.finished ready.framed settled
      ready.certificate ready.coverage
    exact ⟨result.1, pending, residual, branch, clausePrefix, outer, lookup, rfl, result.2⟩

/-! A small keyed instance establishes that the component assumptions are
inhabited. Its sole valid owner is an abstract constant; it is not an Ash
resource, and does not establish real dependency extraction or liveness. -/

def exampleKeyed : KeyedContract Nat Nat Nat Nat Nat Nat Bool Nat Nat where
  base := exampleContract
  source := fun capture ↦ ⟨[1, 2], capture⟩
  dependencies := fun answer ↦ [answer]
  live := fun _ owner ↦ owner = 7
  enter := fun key capture mode reply s before branch pending after ↦
    key = 9 ∧ capture = 7 ∧ reply = true ∧
      exampleContract.enter mode s before branch pending after
  settle := fun key capture mode reply answer pending branch before residual after ↦
    key = 9 ∧ capture = 7 ∧ reply = true ∧ answer = 7 ∧
      exampleContract.settle mode pending branch before residual after
  enterBase := by
    intro subject reply s before branch pending after entered
    exact entered.2.2.2
  settleBase := by
    intro subject reply answer pending branch before residual after settled
    exact settled.2.2.2.2
  resultDependencies := by
    intro subject reply answer pending branch before residual after _ settled owner member
    have answerEq : answer = 7 := settled.2.2.2.1
    have ownerEq : owner = answer := by simpa using member
    exact ownerEq.trans answerEq

/-- The source-segment transport assumptions are inhabited in this toy model. -/
theorem exampleSegmentLaws : SegmentLaws exampleKeyed where
  entry := by
    intro subject reply support before branch pending after entered bound
    rcases entered with ⟨_, _, _, _, _, rfl, _⟩
    exact bound
  retained := by
    intro subject reply answer pending branch before residual after _ settled bound
    rcases settled with ⟨_, _, _, _, rfl, _⟩
    exact bound

def exampleSubject : Subject Nat Nat Nat := ⟨9, 7, 7, .retained⟩

def exampleLedger : Ledger Nat Nat Nat Nat Nat Bool :=
  put (fun _ ↦ none) 9 (readyEntry exampleSubject 7 exactTwo exactTwo)

/-- The exact capture, reply and certificate can satisfy the entry premises. -/
theorem example_entry :
    EntryStep exampleKeyed exampleSubject exactTwo exactTwo true exampleLedger 0 0
      (put exampleLedger 9 (runningEntry exampleSubject 7 exactTwo exactTwo true exampleBranch [8] [6])) := by
  apply EntryStep.start 7 7 exampleBranch [8] [6]
  · exact put_same _ _ _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A raw transition alone does not establish policy or demand permission. -/
theorem raw_entry_without_demand :
    EntryStep exampleKeyed exampleSubject [] [] true
      (put (fun _ ↦ none) 9 (readyEntry exampleSubject 7 [] [])) 0 0
      (put (put (fun _ ↦ none) 9 (readyEntry exampleSubject 7 [] [])) 9
        (runningEntry exampleSubject 7 [] [] true exampleBranch [8] [6])) ∧
    ¬ ∃ tail, Use.replay :: tail ∈ ([] : Language) := by
  constructor
  · apply EntryStep.start 7 7 exampleBranch [8] [6]
    · exact put_same _ _ _
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp

/-- The inhabited example also meets the source and policy premises of the bridge. -/
theorem example_entry_bridge :
    EntryStep exampleKeyed exampleSubject exactTwo exactTwo true exampleLedger 0 0
      (put exampleLedger 9 (runningEntry exampleSubject 7 exactTwo exactTwo true exampleBranch [8] [6])) := by
  have result := entry_preserves_key exampleKeyed exampleLedger exampleSubject 7 exactTwo exactTwo
    true 0 exampleBranch 7 0 [8] [6] [.replay, .close, .finish]
    (by exact put_same _ _ _) (by exact ⟨rfl, rfl, rfl⟩) (by rfl) (by trivial)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by intro trace member; exact member) (by decide) (by decide)
  exact result.1

/-- The certified wrapper is also inhabited for this particular finite policy. -/
theorem example_certified_entry :
    CertifiedEntryStep exampleKeyed exampleSubject exactTwo exactTwo true exampleLedger 0 0
      (put exampleLedger 9 (runningEntry exampleSubject 7 exactTwo exactTwo true exampleBranch [8] [6])) := by
  apply CertifiedEntryStep.start 7 7 exampleBranch [8] [6]
  · exact put_same _ _ _
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl, trivial, (by intro _ member; exact member), (by decide),
      ⟨[.replay, .close, .finish], by decide⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GenericReplayIdentity

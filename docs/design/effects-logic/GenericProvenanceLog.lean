import GenericRequestProvenance
import GenericLogIntegrity

/-!
A chronological bridge between independently labeled microsteps and the
existing event-projection log format. Request entries use `some` and event
entries use `none`; event entries are not requests and do not claim causal
attribution. The encoding retains the request/event ordering and each
request's supplied state-derived candidate list. The microstep relation and
candidate extractor remain assumptions about the modeled component, not
claims about Ash.

The second experiment shows why pairing every request with one contiguous
list of its causally attributed events cannot express every nested run.
-/

namespace GenericProvenanceLog

open GenericRequestProvenance GenericEffectTrace
open GenericCleanupContext

variable {State Event : Type}

/-- Entries distinguish an actual request from an independent emitted event. -/
def encode (candidatesAt : State → List Candidate) :
    List (Located State Event) → List (Option Entry × List Event)
  | [] => []
  | (state, .request effect) :: rest =>
      (some ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩, []) ::
        encode candidatesAt rest
  | (_, .emit event) :: rest => (none, [event]) :: encode candidatesAt rest
  | (_, .silent) :: rest => encode candidatesAt rest

/-- Removing event-only entries recovers the exact state-specific request log. -/
theorem exact_requests (candidatesAt : State → List Candidate)
    (trace : List (Located State Event)) :
    (encode candidatesAt trace).filterMap Prod.fst = record candidatesAt trace := by
  induction trace with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨state, label⟩
      cases label <;> simp [encode, record, ih]

/-- GenericEffectTrace's existing projection gives exactly the actual event sequence. -/
theorem exact_events (candidatesAt : State → List Candidate)
    (trace : List (Located State Event)) :
    eventsOf (encode candidatesAt trace) = events trace := by
  induction trace with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨state, label⟩
      simp only [eventsOf] at ih
      cases label <;> simp [encode, eventsOf, events, ih]

inductive Visible (Event : Type) where
  | request (entry : Entry)
  | emit (event : Event)
  deriving DecidableEq, Repr

/-- The input trace's chronological projection, excluding unobservable silent steps. -/
def visible (candidatesAt : State → List Candidate) :
    List (Located State Event) → List (Visible Event)
  | [] => []
  | (state, .request effect) :: rest =>
      .request ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩ ::
        visible candidatesAt rest
  | (_, .emit event) :: rest => .emit event :: visible candidatesAt rest
  | (_, .silent) :: rest => visible candidatesAt rest

/-- Interpret optional request cells without treating event cells as fake requests. -/
def decode : List (Option Entry × List Event) → List (Visible Event)
  | [] => []
  | (request, output) :: rest =>
      (match request with | some item => [.request item] | none => []) ++
        output.map Visible.emit ++ decode rest

/-- Request/event interleaving is preserved, not merely their separate projections. -/
theorem exact_chronology (candidatesAt : State → List Candidate)
    (trace : List (Located State Event)) :
    decode (encode candidatesAt trace) = visible candidatesAt trace := by
  induction trace with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨state, label⟩
      cases label <;> simp [encode, decode, visible, ih]

/-- Every request cell comes from an actual request transition in the modeled run. -/
theorem encoded_request_origin (candidatesAt : State → List Candidate)
    {step : State → Label Event → State → Prop} {before after : State}
    {trace : List (Located State Event)} (run : Run step before after trace)
    {entry : Entry} (member : entry ∈ (encode candidatesAt trace).filterMap Prod.fst) :
    ∃ state effect next, step state (.request effect) next ∧
      entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩ := by
  rw [exact_requests] at member
  exact recorded_step candidatesAt run member

/-- The same run can use the existing log projection without losing actual requests. -/
theorem account_trace (candidatesAt : State → List Candidate)
    {step : State → Label Event → State → Prop} {before after : State}
    {trace : List (Located State Event)} (run : Run step before after trace) :
    ∃ log, eventsOf log = events trace ∧
      log.filterMap Prod.fst = record candidatesAt trace ∧
      decode log = visible candidatesAt trace ∧
      (∀ entry ∈ log.filterMap Prod.fst, ∃ state effect next,
        step state (.request effect) next ∧
          entry = ⟨effect, candidatesAt state, resolve effect (candidatesAt state)⟩) := by
  refine ⟨encode candidatesAt trace, exact_events candidatesAt trace,
    exact_requests candidatesAt trace, exact_chronology candidatesAt trace, ?_⟩
  intro entry member
  exact encoded_request_origin candidatesAt run member

end GenericProvenanceLog

namespace GenericGroupedLogCounterexample

/-- Output labels carry a supplied causal request identity. -/
inductive Mark where
  | request (identity : Nat)
  | emit (identity event : Nat)
  deriving DecidableEq, Repr

/-- Standard request/output pairs describe one contiguous block per request. -/
def flatten : List (Nat × List Nat) → List Mark
  | [] => []
  | (identity, output) :: rest =>
      .request identity :: output.map (.emit identity) ++ flatten rest

/-- Check whether every output belongs to the most recently listed request. -/
def contiguous : Option Nat → List Mark → Bool
  | _, [] => true
  | _, .request identity :: rest => contiguous (some identity) rest
  | current, .emit identity _ :: rest => current == some identity && contiguous current rest

theorem outputs_preserve_contiguous (identity : Nat) (output : List Nat) (rest : List Mark) :
    contiguous (some identity) (output.map (.emit identity) ++ rest) =
      contiguous (some identity) rest := by
  induction output with
  | nil => rfl
  | cons event tail ih => simp [contiguous, ih]

theorem grouped_is_contiguous (log : List (Nat × List Nat)) (current : Option Nat) :
    contiguous current (flatten log) = true := by
  induction log generalizing current with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨identity, output⟩
      simp only [flatten, List.cons_append, contiguous, outputs_preserve_contiguous]
      exact ih (some identity)

/-- Request 1 emits after request 2 has run, as after a nested handler returns. -/
def nested : List Mark := [.request 1, .request 2, .emit 1 9]

theorem nested_cannot_be_grouped : ¬ ∃ log, flatten log = nested := by
  rintro ⟨log, same⟩
  have valid := grouped_is_contiguous log none
  rw [same] at valid
  contradiction

end GenericGroupedLogCounterexample

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Engine

/-! # Replay, recorded traces, and the decision register -/

@[expose] public section

namespace Parliament

variable {D : MotionDomain}

/-- The first rejected input together with its successfully replayed prefix. -/
structure ReplayError (D : MotionDomain) where
  /-- Zero-based index of the rejected input in the supplied journal. -/
  index : Nat
  /-- First input that failed validation. -/
  input : Input D
  /-- Rejection returned by that input. -/
  error : Rejection
  /-- State reached immediately before rejection. -/
  state : AssemblyState D
  /-- Successfully applied inputs preceding the rejection. -/
  acceptedPrefix : List (Input D)
  /-- Events produced by the accepted prefix only. -/
  events : List Event

/-- Replay stops at the first rejection and preserves the accepted prefix. -/
def replay (rules : Rules) (s : AssemblyState D) : List (Input D) →
    Except (ReplayError D) (AssemblyState D × List Event)
  | [] => .ok (s, [])
  | input :: inputs =>
    match step rules s input with
    | .error error => .error ⟨0, input, error, s, [], []⟩
    | .ok (next, events) =>
      match replay rules next inputs with
      | .ok (last, later) => .ok (last, events ++ later)
      | .error error => .error { error with
          index := error.index + 1, acceptedPrefix := input :: error.acceptedPrefix,
          events := events ++ error.events }

/-- Inductive finite composition of recorded steps, preserving event order. -/
inductive RecordedTrace (rules : Rules) : AssemblyState D → List (Input D) →
    AssemblyState D → List Event → Prop where
  | nil (s : AssemblyState D) : RecordedTrace rules s [] s []
  | cons {s mid last : AssemblyState D} {input : Input D} {inputs : List (Input D)}
      {events later : List Event}
      (head : RecordedStep rules s input mid events)
      (tail : RecordedTrace rules mid inputs last later) :
      RecordedTrace rules s (input :: inputs) last (events ++ later)

theorem replay_sound (rules : Rules) (s : AssemblyState D) (inputs : List (Input D))
    (last : AssemblyState D) (events : List Event)
    (h : replay rules s inputs = .ok (last, events)) :
    RecordedTrace rules s inputs last events := by
  induction inputs generalizing s events with
  | nil =>
    cases h
    exact .nil _
  | cons input inputs ih =>
    cases hs : step rules s input with
    | error error => simp [replay, hs] at h
    | ok result =>
      rcases result with ⟨mid, first⟩
      cases ht : replay rules mid inputs with
      | error error => simp [replay, hs, ht] at h
      | ok result =>
        rcases result with ⟨last', later⟩
        have he : (last', first ++ later) = (last, events) := by
          simpa [replay, hs, ht] using h
        cases he
        exact .cons (step_sound rules s mid input first hs) (ih mid later ht)

theorem replay_complete {rules : Rules} {s last : AssemblyState D}
    {inputs : List (Input D)} {events : List Event}
    (h : RecordedTrace rules s inputs last events) :
    replay rules s inputs = .ok (last, events) := by
  induction h with
  | nil s => rfl
  | cons head tail ih => simp [replay, step_complete _ _ _ _ _ head, ih]

theorem replay_iff (rules : Rules) (s : AssemblyState D) (inputs : List (Input D))
    (last : AssemblyState D) (events : List Event) :
    replay rules s inputs = .ok (last, events) ↔ RecordedTrace rules s inputs last events :=
  ⟨replay_sound rules s inputs last events, replay_complete⟩

theorem RecordedTrace.wellFormed {rules : Rules} {s last : AssemblyState D}
    {inputs : List (Input D)} {events : List Event}
    (h : RecordedTrace rules s inputs last events) (initial : s.WellFormed) : last.WellFormed := by
  induction h with
  | nil _ => exact initial
  | cons head tail ih => exact ih head.wellFormed

theorem RecordedTrace.append {rules : Rules} {s mid last : AssemblyState D}
    {first second : List (Input D)} {events later : List Event}
    (h : RecordedTrace rules s first mid events) (h' : RecordedTrace rules mid second last later) :
    RecordedTrace rules s (first ++ second) last (events ++ later) := by
  induction h with
  | nil _ => exact h'
  | cons head tail ih => simpa [List.append_assoc] using RecordedTrace.cons head (ih h')

theorem replay_deterministic {rules : Rules} {s a b : AssemblyState D}
    {inputs : List (Input D)} {ea eb : List Event}
    (ha : replay rules s inputs = .ok (a, ea)) (hb : replay rules s inputs = .ok (b, eb)) :
    a = b ∧ ea = eb := Prod.mk.inj (Except.ok.inj (ha.symm.trans hb))

/-- A rejection retains exactly a successfully replayable prefix and the failing transaction. -/
theorem replay_error_prefix (rules : Rules) (inputs : List (Input D))
    (s : AssemblyState D) (error : ReplayError D)
    (h : replay rules s inputs = .error error) :
    replay rules s error.acceptedPrefix = .ok (error.state, error.events) ∧
      step rules error.state error.input = .error error.error ∧
      error.index = error.acceptedPrefix.length := by
  induction inputs generalizing s error with
  | nil => simp [replay] at h
  | cons input inputs ih =>
    cases hs : step rules s input with
    | error reason =>
      simp only [replay, hs, Except.error.injEq] at h
      subst error
      exact ⟨rfl, hs, rfl⟩
    | ok result =>
      rcases result with ⟨mid, first⟩
      cases ht : replay rules mid inputs with
      | ok result => simp [replay, hs, ht] at h
      | error later =>
        simp only [replay, hs, ht, Except.error.injEq] at h
        subst error
        obtain ⟨hp, hf, hi⟩ := ih mid later ht
        exact ⟨by simp [replay, hs, hp], hf, by simpa using hi⟩

/-- Resolved wording and outcomes in chronological order, paired with `minutes` for rendering. -/
def decisionRegister (s : AssemblyState D) : List (DecisionRecord D) := s.history.reverse

/-- Events suitable for a decision register. Wording is resolved from the command journal. -/
def Event.isMinute : Event → Bool
  | .proposed .. | .stated _ | .ruled .. | .appealResolved .. | .decided .. |
    .consentGranted _ | .withdrawn _ | .suspended .. | .resumed _ | .expired _ |
    .opened .. | .recessed _ | .adjourned _ | .noted _ | .minutesApproved .. => true
  | _ => false

/-- Project a journal's events to its decision and business register. -/
def minutes (events : List Event) : List Event := events.filter Event.isMinute

theorem minutes_append (a b : List Event) : minutes (a ++ b) = minutes a ++ minutes b := by
  simp [minutes]

theorem speech_not_in_minutes (events : List Event) (q : QuestionId) (m : MemberId) :
    Event.spoke q m ∉ minutes events := by
  simp [minutes, Event.isMinute]

end Parliament

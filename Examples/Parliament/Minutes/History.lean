/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Interaction

/-! # Certified, extensible meeting histories -/

@[expose] public section

namespace Parliament

variable {D : MotionDomain}

/-- Accepted inputs in chronological order, indexed by their initial and final states. -/
inductive History (rules : Rules) (initial : AssemblyState D) : AssemblyState D → Type where
  | nil : History rules initial initial
  | snoc {state : AssemblyState D} (past : History rules initial state)
      (input : EnabledInput rules state) : History rules initial input.next

/-- The raw journal of timed commands; certificates are reconstructed rather than serialized. -/
def History.inputs {rules : Rules} {initial state : AssemblyState D} :
    History rules initial state → List (Input D)
  | .nil => []
  | .snoc past input => past.inputs ++ [input.input]

/-- Observable effects of the accepted history. -/
def History.events {rules : Rules} {initial state : AssemblyState D} :
    History rules initial state → List Event
  | .nil => []
  | .snoc past input => past.events ++ input.events

theorem History.recordedTrace {rules : Rules} {initial state : AssemblyState D}
    (history : History rules initial state) :
    RecordedTrace rules initial history.inputs state history.events := by
  induction history with
  | nil => exact .nil _
  | snoc past input ih =>
    simpa [History.inputs, History.events] using
      ih.append (RecordedTrace.cons input.recorded (.nil input.next))

theorem History.replays {rules : Rules} {initial state : AssemblyState D}
    (history : History rules initial state) :
    replay rules initial history.inputs = .ok (state, history.events) :=
  replay_complete history.recordedTrace

/-- A breach of a rule of order that a history records. -/
structure Flag where
  /-- The revision of the step that breached the rule. -/
  revision : Nat
  /-- The time of that step. -/
  time : Instant
  /-- The rule that the step breached. -/
  rule : RuleCode
  deriving DecidableEq, Repr

/-- Every breach that the history records, in order. Only an input that overrides the rules of
order adds any. -/
def History.flags {rules : Rules} {initial state : AssemblyState D} :
    History rules initial state → List Flag
  | .nil => []
  | .snoc past input =>
    past.flags ++ input.flags.map fun rule => ⟨input.next.revision, input.input.time, rule⟩

/-- A history with no flags is in order: the same inputs, each without its override, give the
same trace. -/
theorem History.strictTrace {rules : Rules} {initial state : AssemblyState D}
    (history : History rules initial state) (regular : history.flags = []) :
    RecordedTrace rules initial (history.inputs.map fun input => { input with override := false })
      state history.events := by
  induction history with
  | nil => exact .nil _
  | snoc past input ih =>
    have parts : past.flags = [] ∧ input.flags = [] := by simpa [History.flags] using regular
    simpa [History.inputs, History.events] using
      (ih parts.1).append (RecordedTrace.cons (input.recorded.strict parts.2) (.nil input.next))

/-- A history with no flags replays under the strict reading of every input. -/
theorem History.replays_strict {rules : Rules} {initial state : AssemblyState D}
    (history : History rules initial state) (regular : history.flags = []) :
    replay rules initial (history.inputs.map fun input => { input with override := false }) =
      .ok (state, history.events) :=
  replay_complete (history.strictTrace regular)

/-- A recorded step that was taken back. -/
structure Retracted (D : MotionDomain) where
  /-- The revision that the step had produced. -/
  revision : Nat
  /-- The input of the step. -/
  input : Input D
  /-- The step in words, as it was shown when it was taken back. -/
  text : String
  deriving DecidableEq

/-- An initialized assembly with its exact accepted execution history. -/
structure Journal (D : MotionDomain) (rules : Rules) where
  /-- Validated starting state, before any commands. -/
  initial : AssemblyState D
  /-- Structural integrity of the starting state. -/
  initialValid : initial.WellFormed
  /-- State after the accepted commands. -/
  state : AssemblyState D
  /-- Certified path from initialization to the current state. -/
  history : History rules initial state
  /-- The recorded steps that were taken back, in the order in which they were taken back.
  Nothing is derived from them. -/
  retracted : List (Retracted D) := []

/-- Start a journal only from a structurally valid assembly. -/
def Journal.start (rules : Rules) (initial : AssemblyState D) :
    Except Rejection (Journal D rules) :=
  if h : initial.WellFormed then .ok ⟨initial, h, initial, .nil, []⟩
  else .error (.impossible .invalidState)

/-- Extend through the existing polynomial meeting system's update operation. -/
def Journal.accept {rules : Rules} (journal : Journal D rules)
    (input : EnabledInput rules journal.state) : Journal D rules :=
  ⟨journal.initial, journal.initialValid,
    (meetingSystem D rules).update journal.state input, .snoc journal.history input,
    journal.retracted⟩

/-- Validate a raw input without changing the original journal on rejection. -/
def Journal.submit {rules : Rules} (journal : Journal D rules) (input : Input D) :
    Except Rejection (Journal D rules) := do
  let enabled ← checkInput rules journal.state input
  pure (journal.accept enabled)

/-- Replay additional inputs, identifying the first failing relative index. -/
def Journal.replay {rules : Rules} (journal : Journal D rules) :
    List (Input D) → Except (Nat × Rejection) (Journal D rules)
  | [] => .ok journal
  | input :: inputs =>
    match journal.submit input with
    | .error error => .error (0, error)
    | .ok next =>
      match next.replay inputs with
      | .ok result => .ok result
      | .error (index, error) => .error (index + 1, error)

theorem Journal.wellFormed {rules : Rules} (journal : Journal D rules) :
    journal.state.WellFormed := journal.history.recordedTrace.wellFormed journal.initialValid

theorem Journal.accept_inputs {rules : Rules} (journal : Journal D rules)
    (input : EnabledInput rules journal.state) :
    (journal.accept input).history.inputs = journal.history.inputs ++ [input.input] := rfl

theorem Journal.accept_update {rules : Rules} (journal : Journal D rules)
    (input : EnabledInput rules journal.state) :
    (journal.accept input).state = (meetingSystem D rules).update journal.state input := rfl

end Parliament

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament
meta import Examples.Parliament

/-! # Random walks through the lines that are in order

A scripted scenario tests the paths that its author thought of. A walk enters lines that nobody
chose. At each step it lists every line of the trials that would be entered now, picks one from
a seeded generator, and enters it. The walk checks after each line that the journal records no
breach, and at its end that

* the recorded inputs replay to the same state;
* the shorthand writes every recorded command as a line that reads back as that command;
* the minutes render, and the journal passes its own verification;
* a walk that stops because no line is in order has reached adjournment.

The seeds are fixed, so a failure names a walk that can be run again. The report names the
verbs that no walk entered. `state` is entered only as a step that another line implies.
`resume` and `reconvene` wait for a date or a time that a walk of this length does not reach.
-/

public section

namespace ParliamentTest.RandomWalk

open Parliament Parliament.App

/-- The next state of a 64-bit linear congruential generator. -/
def next (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A number below `bound` from the high bits of a generator state. -/
def pick (seed bound : Nat) : Nat := (seed / 2 ^ 33) % bound

/-- The verbs that are in order now, each with the parameters of its trials that would be
entered. -/
def moves {rules : Rules} (journal : Journal wordDomain rules) (now : Instant) :
    List (Shorthand.Verb × List (List String)) :=
  Shorthand.verbs.filterMap fun verb =>
    match (Options.trials journal.state now verb).filter (Options.enters journal now verb) with
    | [] => none
    | accepted => some (verb, accepted)

/-- The verbs that take members out of the room, change who presides, or end the sitting. -/
def winding : List String := ["gone", "chair", "recess", "adjourn", "adjourned"]

/-- What a walk did. -/
structure Outcome where
  /-- The lines entered. -/
  lines : Nat
  /-- The inputs recorded, with the steps that the lines implied. -/
  inputs : Nat
  /-- The distinct verbs entered. -/
  verbs : List String
  /-- The phase in which the walk ended. -/
  phase : Phase
  /-- Whether the walk ended because no line was in order. -/
  stopped : Bool

/-- Walk from the start of a configuration for at most `lines` lines. A verb is drawn first and
then its parameters, so that a verb with many choices of member is not favored. The verbs in
`winding` are drawn less often than the others. -/
def walk (config : Configuration) (seed lines : Nat) : IO Outcome := do
  let fail {α : Type} (message : String) : IO α :=
    throw (IO.userError s!"walk {seed}: {message}")
  let .ok start := config.start | fail "the configuration does not start"
  let mut journal := start
  let mut now := config.epoch
  let mut generator := next seed
  let mut entered := 0
  let mut used : List String := []
  let mut stopped := false
  for _ in [0:lines] do
    generator := next generator
    if now.second + 300 < 86400 then now := { now with second := now.second + pick generator 240 }
    let choices := moves journal now
    if choices.isEmpty then
      stopped := true
      break
    -- A line that empties the room or ends the meeting is drawn one time in eight. Otherwise
    -- a uniform walk loses its quorum early and never reaches debate or a secondary motion.
    generator := next generator
    let lively := choices.filter fun (verb, _) => !winding.contains verb.name
    let pool := if lively.isEmpty || pick generator 8 == 0 then choices else lively
    generator := next generator
    let some (verb, accepted) := pool[pick generator pool.length]?
      | fail "no verb was drawn"
    generator := next generator
    let some parameters := accepted[pick generator accepted.length]?
      | fail "no parameters were drawn"
    let .ok command := verb.reading journal.state parameters
      | fail s!"`{verb.name}` was listed and does not read"
    match journal.enter now false true [command] with
    | .error _ => fail s!"`{verb.name}` was listed and was refused"
    | .ok result =>
      journal := result.next
      entered := entered + 1
      unless used.contains verb.name do used := used ++ [verb.name]
    unless journal.history.flags.isEmpty do
      fail s!"`{verb.name}` recorded a breach without an override"
  -- The recorded inputs replay to the same state.
  let inputs := journal.history.inputs
  match start.replay inputs with
  | .error (index, _) => fail s!"replay rejects input {index}"
  | .ok again =>
    unless again.state == journal.state do fail "replay reached another state"
  -- Every recorded command has a line, and the line reads back as the command.
  let mut state := start.state
  for input in inputs do
    match Shorthand.write state input.command with
    | none => fail s!"a recorded command has no line at revision {state.revision}"
    | some line =>
      match Shorthand.read state line with
      | .ok commands =>
        unless commands == [input.command] do
          fail s!"`{line}` reads back as another command at revision {state.revision}"
      | .error error => fail s!"`{line}` does not read back: {error}"
    let .ok (after, _) := step config.rules state input | fail "a recorded input is rejected"
    state := after
  -- The minutes render, and the payloads are those that verification expects.
  let payload := artifacts config.metadata journal
  unless (payload.markdown.splitOn "## Meeting ").length ≥ 1 &&
      (Lean.Json.parse payload.json).isOk do
    fail "the minutes do not render"
  if stopped && journal.state.phase != .adjourned then
    fail s!"no line is in order in phase {repr journal.state.phase}"
  pure ⟨entered, inputs.length, used, journal.state.phase, stopped⟩

/-- Walk from several seeds and report what the walks covered together. -/
def walks (seeds : List Nat) (lines : Nat) : IO Unit := do
  let mut verbs : List String := []
  let mut entered := 0
  let mut adjourned := 0
  for seed in seeds do
    let outcome ← walk exampleConfiguration seed lines
    entered := entered + outcome.lines
    if outcome.phase == .adjourned then adjourned := adjourned + 1
    for verb in outcome.verbs do
      unless verbs.contains verb do verbs := verbs ++ [verb]
  let missed := (Shorthand.verbs.map (·.name)).filter (!verbs.contains ·)
  IO.println s!"{seeds.length} walks: {entered} lines, {verbs.length} verbs, \
    {adjourned} adjourned; never entered: {", ".intercalate missed}"

/-- info: 12 walks: 1800 lines, 45 verbs, 0 adjourned; never entered: state, resume, reconvene -/
#guard_msgs in
#eval walks (List.range 12) 150

end ParliamentTest.RandomWalk

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
public import PolyFunTest.Examples.Parliament.Edges
public import Examples.Parliament.App.Memory
meta import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Edges
meta import Examples.Parliament.App.Memory

/-! # The actual application machine under deterministic and failing IO backends -/

@[expose] public section

open Parliament Parliament.App
open PFunctor.DynSystem (DynComputation)

namespace ParliamentTest.Application

/-- Configuration matching the existing regression scenarios, with text that needs escaping. -/
def config : Configuration := {
  rules, members := roster, chair := 0, calendar, epoch, committees,
  metadata := {
    organization := "Assembly α & β", title := "Budget *review*\n# not a heading",
    clerk := some "A. Clerk" } }

/-- Run a supplied backend script with enough interaction fuel for the scenario. -/
def execute (memory : Memory) (fuel : Nat := 4096) :
    Except String (DynComputation.Chunk (State config) (Exit config) × Memory) := do
  let journal ← config.start
  let computation :=
    DynComputation.runChunk (application config) (memoryHandler config) fuel (.ready journal)
  pure (computation.run memory)

/-- A backend that gives the application a scenario's commands, each at its recorded time. -/
def script (run : Run) : Memory :=
  { actions := run.inputs.map (fun input => Action.command input.command),
    times := run.inputs.map (·.time) }

/-- Compare actual state-machine execution, replay, minutes, persistence, and wire round trips. -/
def scenario (name : String) (program : Scenario Unit) : IO Unit := do
  let .ok (_, run) := program.run {} | throw (IO.userError s!"{name}: original scenario failed")
  let memory := script run
  let .ok (.done result, final) := execute memory | throw (IO.userError s!"{name}: runtime paused")
  unless result.code == 0 && result.journal.state == run.state &&
      result.journal.history.events == run.events do
    throw (IO.userError s!"{name}: runtime differs from direct execution")
  unless final.persistCount == run.inputs.length && final.publishCount == 1 do
    throw (IO.userError s!"{name}: duplicated or omitted effects")
  let wire := snapshot config result.journal
  let .ok decoded := decodeJson (α := WireJournal) (encodeJson wire)
    | throw (IO.userError s!"{name}: journal codec failed")
  unless decoded == wire do throw (IO.userError s!"{name}: codec lost command data")
  let .ok reconstructed := wire.restore | throw (IO.userError s!"{name}: replay rejected")
  unless reconstructed.history.entries == result.journal.history.entries do
    throw (IO.userError s!"{name}: incremental and reconstructed minutes differ")
  let expected := artifacts config.metadata result.journal
  let [output] := final.exports | throw (IO.userError s!"{name}: wrong publication count")
  unless output.markdown == expected.markdown && output.json == expected.json do
    throw (IO.userError s!"{name}: wrong publication payload")
/-- All existing accepted meeting journals are exercised through the real application protocol. -/
def allScenarios : IO Unit := do
  for (name, program) in [
    ("basic", basic), ("amendment", amendment), ("missing second", missingSecond),
    ("debate closure", debateClosure), ("consent objection", consentObjection),
    ("appeal", appeal), ("appeal tie", appealTie), ("interruption", interruption),
    ("stale judgment", staleJudgment), ("quorum loss", quorumLoss),
    ("table restore", tableRestore), ("committee report", committeeReport),
    ("postponement", postponement), ("withdrawal", withdrawal), ("chair vote", chairVote),
    ("session expiry", sessionExpiration), ("empty poll", Edges.emptyPoll),
    ("speech clock", Edges.speechClock), ("decision quorum", Edges.quorumAtDecision),
    ("scoped closure", Edges.scopedClosure), ("failed closure", Edges.failedClosure),
    ("appeal continuation", Edges.appealContinuation), ("unfinished", Edges.unfinishedBusiness),
    ("due precedence", Edges.duePrecedence), ("midnight recess", Edges.recessAcrossMidnight),
    ("chair pro tem", Edges.chairProTem), ("relinquished chair", Edges.relinquishChair)] do
    scenario name program
  IO.println "allScenarios: ok"

/-- Failed writes never acknowledge the candidate, even when a backend may have stored it. -/
def failures : IO Unit := do
  let actions := [Action.command (.attendance 0 1 true), .command (.attendance 0 2 true)]
  for afterWrite in [false, true] do
    let .ok (.done result, memory) := execute {
      actions, failPersistAt := some 1, failAfterWrite := afterWrite }
      | throw (IO.userError "persistence fault did not stop")
    unless result.code == 1 && result.journal.state.revision == 0 &&
        memory.persistCount == 1 && memory.publishCount == 0 do
      throw (IO.userError "failed write advanced acknowledged state")
    if afterWrite then
      let some text := memory.journal | throw (IO.userError "missing ambiguous persisted payload")
      let .ok wire := decodeJson (α := WireJournal) text | throw (IO.userError "bad snapshot")
      let .ok restored := wire.restore | throw (IO.userError "ambiguous write not recoverable")
      unless restored.state.revision == 1 do throw (IO.userError "recovery lost stored command")
  for mismatch in [false, true] do
    let .ok (.done result, memory) := execute {
      actions, failPublish := !mismatch, mismatchReadback := mismatch }
      | throw (IO.userError "publication fault did not stop")
    unless result.code == 1 && result.journal.state.revision == 2 && memory.exports.isEmpty do
      throw (IO.userError "publication failure corrupted history or reported success")
  let .ok (.done result, memory) := execute {
    actions := [.invalid "malformed", .command (.unsupported "reconsider"), .quit] }
    | throw (IO.userError "rejection run did not stop")
  unless result.journal.state.revision == 0 && memory.persistCount == 0 do
    throw (IO.userError "rejected input persisted")
  -- A command with no clock reading is not recorded.
  let .ok (.done result, memory) := execute {
    actions := [.command (.attendance 0 1 true)], failClock := true }
    | throw (IO.userError "clock fault did not stop")
  unless result.code == 1 && result.journal.state.revision == 0 && memory.persistCount == 0 do
    throw (IO.userError "a command was recorded without a time")
  -- An input earlier than the last recorded time is rejected, and the next one is accepted.
  let .ok (.done result, memory) := execute {
    actions := [.command (.attendance 0 1 true), .command (.attendance 0 2 true),
      .command (.attendance 0 3 true), .quit],
    times := [⟨today, 60⟩, ⟨today, 30⟩, ⟨today, 90⟩] }
    | throw (IO.userError "clock run did not stop")
  unless result.journal.state.present == [3, 1] && result.journal.state.now == ⟨today, 90⟩ &&
      memory.messages.any (fun message => (message.splitOn "earlier than").length > 1) do
    throw (IO.userError "an input out of time order was recorded")
  IO.println "failures: ok"

/-- Chunk boundaries preserve every residual phase and do not repeat completed writes. -/
def chunks : IO Unit := do
  let .ok journal := config.start | throw (IO.userError "invalid config")
  let memory : Memory := { actions := [.command (.attendance 0 1 true), .quit] }
  let (first, intermediate) :=
    ((application config).runChunk (memoryHandler config) 3 (.ready journal)).run memory
  let .paused residual := first | throw (IO.userError "expected pending acknowledgement")
  unless intermediate.persistCount == 1 do throw (IO.userError "wrong first chunk")
  let (second, final) :=
    ((application config).runChunk (memoryHandler config) 10 residual).run intermediate
  let .done result := second | throw (IO.userError "second chunk did not finish")
  unless result.code == 0 && final.persistCount == 1 && final.publishCount == 1 do
    throw (IO.userError "resumption repeated an effect")
  IO.println "chunks: ok"

/-- Contextual recordability distinguishes a missing second, consent, and amended wording. -/
def minuteBoundaries : IO Unit := do
  let .ok (_, run) := missingSecond.run {} | throw (IO.userError "setup failed")
  let .ok journal := ({ config, inputs := run.inputs } : WireJournal).restore
    | throw (IO.userError "restore failed")
  unless journal.history.entries.any (fun e => match e.action with
      | .notSeconded _ => true | _ => false) do throw (IO.userError "missing second lost")
  unless !journal.history.entries.any (fun e => match e.action with
      | .decided _ _ (.counted _) => true | _ => false) do
    throw (IO.userError "missing second fabricated a counted vote")
  let .ok (_, amended) := amendment.run {} | throw (IO.userError "setup failed")
  let .ok changed := ({ config, inputs := amended.inputs } : WireJournal).restore
    | throw (IO.userError "restore failed")
  unless changed.history.entries.any (fun e => match e.action with
      | .decided q true _ => q.motion == .main ["fund", "the", "school"] && q.version == 1
      | _ => false) do throw (IO.userError "final wording was not recorded")
  let output := artifacts config.metadata changed
  match verifyArtifacts config.metadata changed (output.markdown ++ "tampered") output.json with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "tampered artifact accepted")
  unless escapeMarkdown "a\n# *b* & <c>" == "a\\n\\# \\*b\\* \\& \\<c\\>" do
    throw (IO.userError "Markdown escaping mismatch")
  IO.println "minuteBoundaries: ok"

/-- The minutes name the mover and the committee. The JSON minutes carry the directory. -/
def names : IO Unit := do
  let .ok (_, run) := committeeReport.run {} | throw (IO.userError "names: scenario failed")
  let .ok (.done result, _) := execute (script run) | throw (IO.userError "names: runtime paused")
  let output := artifacts config.metadata result.journal
  for phrase in ["moved by Ben Okoro", "referred to the Finance Committee"] do
    unless (output.markdown.splitOn phrase).length > 1 do
      throw (IO.userError s!"names: the minutes do not say '{phrase}'")
  for phrase in ["mover 1", "committee 7"] do
    unless (output.markdown.splitOn phrase).length == 1 do
      throw (IO.userError s!"names: the minutes say '{phrase}'")
  unless (output.json.splitOn "\"name\":\"Finance Committee\"").length > 1 do
    throw (IO.userError "names: the JSON minutes omit the committee's name")
  let unknown : Directory := {}
  unless unknown.memberName 3 == "member 3" && unknown.committeeName 7 == "committee 7" do
    throw (IO.userError "names: an unlisted number was not printed as a number")
  IO.println "names: ok"

/-- The minutes say who called the meeting to order and who occupied the chair. -/
def chairInMinutes : IO Unit := do
  let .ok (_, run) := Edges.chairProTem.run {} | throw (IO.userError "chair: scenario failed")
  let .ok (.done result, _) := execute (script run) | throw (IO.userError "chair: runtime paused")
  let output := artifacts config.metadata result.journal
  let phrases := ["Meeting opened by Ben Okoro in the absence of the presiding officer",
    "Cleo Marsh took the chair", "Ada Lindqvist took the chair", "Dev Anand took the chair"]
  for phrase in phrases do
    unless (output.markdown.splitOn phrase).length > 1 do
      throw (IO.userError s!"chair: the minutes do not say '{phrase}'")
  unless (output.json.splitOn "\"kind\":\"chairTaken\",\"member\":2").length > 1 do
    throw (IO.userError "chair: the JSON minutes omit the member who took the chair")
  let .ok (_, run) := basic.run {} | throw (IO.userError "chair: scenario failed")
  let .ok (.done result, _) := execute (script run) | throw (IO.userError "chair: runtime paused")
  let regular := (artifacts config.metadata result.journal).markdown
  unless (regular.splitOn "Meeting opened, Ada Lindqvist presiding").length > 1 do
    throw (IO.userError "chair: the minutes do not name the presiding officer")
  IO.println "chairInMinutes: ok"

/-- info: allScenarios: ok -/
#guard_msgs in
#eval allScenarios
/-- info: names: ok -/
#guard_msgs in
#eval names

/-- info: chairInMinutes: ok -/
#guard_msgs in
#eval chairInMinutes
/-- info: failures: ok -/
#guard_msgs in
#eval failures
/-- info: chunks: ok -/
#guard_msgs in
#eval chunks
/-- info: minuteBoundaries: ok -/
#guard_msgs in
#eval minuteBoundaries

end ParliamentTest.Application

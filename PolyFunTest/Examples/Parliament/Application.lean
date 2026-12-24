/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
public import PolyFunTest.Examples.Parliament.Edges
public import PolyFunTest.Examples.Parliament.Irregular
public import PolyFunTest.Examples.Parliament.Relaxed
public import PolyFunTest.Examples.Parliament.Voting
public import Examples.Parliament.App.Memory
meta import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Edges
meta import PolyFunTest.Examples.Parliament.Irregular
meta import PolyFunTest.Examples.Parliament.Relaxed
meta import PolyFunTest.Examples.Parliament.Voting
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

/-- Run a supplied backend script under a configuration, with enough interaction fuel for the
scenario. -/
def executeUnder (config : Configuration) (memory : Memory) (fuel : Nat := 4096) :
    Except String (DynComputation.Chunk (State config) (Exit config) × Memory) := do
  let journal ← config.start
  let computation :=
    DynComputation.runChunk (application config) (memoryHandler config) fuel (.ready journal)
  pure (computation.run memory)

/-- Run a supplied backend script under the regression configuration. -/
def execute (memory : Memory) (fuel : Nat := 4096) :
    Except String (DynComputation.Chunk (State config) (Exit config) × Memory) :=
  executeUnder config memory fuel

/-- A backend that gives the application a scenario's commands, each at its recorded time. -/
def script (run : Run) : Memory :=
  { actions := run.inputs.map (fun input => Action.enter [input.command] input.override),
    times := run.inputs.map (·.time) }

/-- Compare actual state-machine execution, replay, minutes, persistence, and wire round trips. -/
def scenario (name : String) (program : Scenario Unit) : IO Unit := do
  let .ok (_, run) := program.run {} | throw (IO.userError s!"{name}: original scenario failed")
  let config : Configuration := { config with rules := run.rules }
  let memory := script run
  let .ok (.done result, final) := executeUnder config memory
    | throw (IO.userError s!"{name}: runtime paused")
  unless result.code == 0 && result.journal.state == run.state &&
      result.journal.history.events == run.events &&
      result.journal.history.flags.map (·.rule) == run.flags do
    throw (IO.userError s!"{name}: runtime differs from direct execution")
  unless final.persistCount == run.inputs.length && final.publishCount == 1 do
    throw (IO.userError s!"{name}: duplicated or omitted effects")
  let wire := snapshot config result.journal
  let .ok decoded := decodeJson (α := WireJournal) (encodeJson wire)
    | throw (IO.userError s!"{name}: journal codec failed")
  unless decoded == wire do throw (IO.userError s!"{name}: codec lost command data")
  let .ok reconstructed := wire.restore | throw (IO.userError s!"{name}: replay rejected")
  unless reconstructed.history.entries == result.journal.history.entries &&
      reconstructed.history.flags == result.journal.history.flags do
    throw (IO.userError s!"{name}: incremental and reconstructed minutes or flags differ")
  let expected := artifacts config.metadata result.journal
  let [output] := final.exports | throw (IO.userError s!"{name}: wrong publication count")
  unless output.markdown == expected.markdown && output.json == expected.json do
    throw (IO.userError s!"{name}: wrong publication payload")
/-- Every meeting journal of the regression tests, by name. -/
def scenarios : List (String × Scenario Unit) := [
    ("basic", basic), ("amendment", amendment), ("missing second", missingSecond),
    ("implied admission", impliedAdmission), ("explicit ruling", explicitRuling),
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
    ("chair pro tem", Edges.chairProTem), ("relinquished chair", Edges.relinquishChair),
    ("chair adjourns", Edges.chairAdjourns), ("notes", Edges.notes),
    ("approval", Edges.approval),
    ("adjourned over business", Irregular.adjournedOverBusiness),
    ("without second", Irregular.withoutSecond), ("without quorum", Irregular.withoutQuorum),
    ("chair and voter", Irregular.chairAndVoter), ("limits", Irregular.limits),
    ("small board", Relaxed.smallBoard), ("relaxed override", Relaxed.relaxedOverride),
    ("unlimited debate", Relaxed.unlimitedDebate), ("voice vote", Voting.voiceVote),
    ("counted vote", Voting.countedVote), ("two-thirds count", Voting.twoThirdsCount),
    ("announced limits", Voting.announcedLimits)]

/-- All accepted meeting journals are exercised through the real application protocol. -/
def allScenarios : IO Unit := do
  for (name, program) in scenarios do
    scenario name program
  IO.println "allScenarios: ok"

/-- The shorthand writes a line for a command, and reads the line back as the same command in
the same state. The check runs over every input of every journal. Only a secondary amendment
has no line. -/
def shorthand : IO Unit := do
  let mut written := 0
  let mut total := 0
  for (name, program) in scenarios do
    let .ok (_, run) := program.run {} | throw (IO.userError s!"{name}: scenario failed")
    let mut state := initial
    for input in run.inputs do
      total := total + 1
      match Shorthand.write state input.command with
      | some line =>
        written := written + 1
        match Shorthand.read state line with
        | .ok commands =>
          unless commands == [input.command] do
            throw (IO.userError s!"{name}: '{line}' is read as another command")
        | .error error => throw (IO.userError s!"{name}: '{line}' is not read: {error}")
      | none =>
        unless input.command matches .propose _ (.secondary ..) do
          throw (IO.userError s!"{name}: input {total} has no line")
      let .ok (next, _) := step run.rules state input
        | throw (IO.userError s!"{name}: replay rejected")
      state := next
  -- A word names a member when it is, or begins, a word of exactly one name.
  let names := initial.directory
  let reads (line : String) (expected : Command wordDomain) : Bool :=
    match Shorthand.read initial line with
    | .ok commands => commands == [expected]
    | .error _ => false
  let fails (line phrase : String) : Bool :=
    match Shorthand.read initial line with
    | .ok _ => false
    | .error error => (error.splitOn phrase).length > 1
  unless reads "floor Okoro" (.requestFloor 1) && reads "floor   cl" (.requestFloor 2) &&
      reads "floor 3" (.requestFloor 3) && reads "refer ben finance" (.propose 1 (.refer 7)) &&
      reads "move eli fund the library" (.propose 4 (.main ["fund", "the", "library"])) &&
      reads "amend dev 0 2 1 museum" (.propose 3 (.primary 0 ⟨2, 1, ["museum"]⟩)) &&
      reads "postpone ada 2026-02-01" (.propose 0 (.postpone ⟨2026, 2, 1⟩)) &&
      reads "point cleo floor the speaker strays" (.pointOfOrder 2 "the speaker strays"
        .releaseFloor) && reads "count 3 2" (.count 0 ⟨3, 2⟩) &&
      reads "convene 2026-03-15" (.nextMeeting 0
        { nextRegular := ⟨2026, 3, 15⟩, meeting := 1, session := 1 } true) &&
      reads "convene" (.nextMeeting 0 { nextRegular := ⟨2026, 2, 15⟩, meeting := 1 } false) do
    throw (IO.userError "shorthand: a line was read as the wrong command")
  unless fails "floor zed" "no member is named 'zed'" && fails "floor" "Usage: floor MEMBER" &&
      fails "rule yes fine" "no request awaits a ruling" && fails "appeal ben" "no ruling" &&
      fails "postpone ada tomorrow" "expected a date" && fails "sing" "not a verb" &&
      fails "" "empty line" && fails "count 3" "Usage: count YES NO" &&
      fails "convene tomorrow" "expected a date as YYYY-MM-DD" do
    throw (IO.userError "shorthand: a line that cannot be read was read")
  -- An amendment names its place by words of the main motion. The words must name one place.
  let text := ["fund", "the", "library", "and", "the", "park"]
  let moved : AssemblyState wordDomain :=
    { initial with proposal := some { id := 0, maker := 1, motion := .main text } }
  let amends (line : String) (edit : WordEdit) : Bool :=
    match Shorthand.read moved line with
    | .ok commands => commands == [.propose 3 (.primary 0 edit)] &&
        Shorthand.write moved (.propose 3 (.primary 0 edit)) == some line
    | .error _ => false
  let refused (line phrase : String) : Bool :=
    match Shorthand.read moved line with
    | .ok _ => false
    | .error error => (error.splitOn phrase).length > 1
  unless amends "strike dev library insert museum" ⟨2, 1, ["museum"]⟩ &&
      amends "strike dev and the park" ⟨3, 3, []⟩ &&
      amends "insert dev new after fund the" ⟨2, 0, ["new"]⟩ &&
      amends "insert dev fully before fund" ⟨0, 0, ["fully"]⟩ &&
      amends "add dev by May" ⟨6, 0, ["by", "May"]⟩ do
    throw (IO.userError "shorthand: an amendment by phrase was read or written wrongly")
  -- An insertion is written with the fewest words that name its place, and a place that no
  -- words name is written by numbers.
  unless Shorthand.read moved "insert dev new before the park" ==
        .ok [.propose 3 (.primary 0 ⟨4, 0, ["new"]⟩)] &&
      Shorthand.write moved (.propose 3 (.primary 0 ⟨4, 0, ["new"]⟩)) ==
        some "insert dev new after and" &&
      Shorthand.write moved (.propose 3 (.primary 0 ⟨1, 1, []⟩)) == some "amend dev 0 1 1" do
    throw (IO.userError "shorthand: an amendment was written in a form that names no place")
  unless refused "strike dev the" "'the' occurs more than once in the motion" &&
      refused "strike dev museum" "the motion does not contain 'museum'" &&
      refused "strike dev library insert" "say which words to insert" &&
      refused "insert dev public" "say where to insert" &&
      refused "add dev" "say which words to add" &&
      fails "strike dev library" "no main motion is pending" do
    throw (IO.userError "shorthand: an amendment that names no place was read")
  unless Shorthand.memberWord names 1 == "ben" && Shorthand.memberWord names 9 == "9" &&
      Shorthand.committeeWord names 7 == "finance" do
    throw (IO.userError "shorthand: a name was written wrongly")
  unless Shorthand.verbs.all (fun verb => (Shorthand.help.splitOn s!"  {verb.name}").length > 1) &&
      (Shorthand.verbs.map (·.name)).Nodup do
    throw (IO.userError "shorthand: the help and the table differ")
  IO.println s!"shorthand: {written} of {total} inputs written and read back"

/-- Failed writes never acknowledge the candidate, even when a backend may have stored it. -/
def failures : IO Unit := do
  let actions := [Action.enter [.attendance 0 1 true], .enter [.attendance 0 2 true]]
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
    actions := [.invalid "malformed", .enter [.unsupported "reconsider"], .quit] }
    | throw (IO.userError "rejection run did not stop")
  unless result.journal.state.revision == 0 && memory.persistCount == 0 do
    throw (IO.userError "rejected input persisted")
  -- A command with no clock reading is not recorded.
  let .ok (.done result, memory) := execute {
    actions := [.enter [.attendance 0 1 true]], failClock := true }
    | throw (IO.userError "clock fault did not stop")
  unless result.code == 1 && result.journal.state.revision == 0 && memory.persistCount == 0 do
    throw (IO.userError "a command was recorded without a time")
  -- An input earlier than the last recorded time is rejected, and the next one is accepted.
  let .ok (.done result, memory) := execute {
    actions := [.enter [.attendance 0 1 true], .enter [.attendance 0 2 true],
      .enter [.attendance 0 3 true], .quit],
    times := [⟨today, 60⟩, ⟨today, 30⟩, ⟨today, 90⟩] }
    | throw (IO.userError "clock run did not stop")
  unless result.journal.state.present == [3, 1] && result.journal.state.now == ⟨today, 90⟩ &&
      memory.messages.any (fun message => (message.splitOn "earlier than").length > 1) do
    throw (IO.userError "an input out of time order was recorded")
  IO.println "failures: ok"

/-- Chunk boundaries preserve every residual phase and do not repeat completed writes. -/
def chunks : IO Unit := do
  let .ok journal := config.start | throw (IO.userError "invalid config")
  let memory : Memory := { actions := [.enter [.attendance 0 1 true], .quit] }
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
  for phrase in ["Ben Okoro moved “fund the library”", "referred to the Finance Committee"] do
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

/-- The status names the rules that the assembly does not apply. A configuration that takes a
rule out of force which is not optional is refused. -/
def rulesInForce : IO Unit := do
  let board : Configuration := { config with rules := Relaxed.boardRules }
  let .ok (.done _, final) := executeUnder board { actions := [.status, .quit] }
    | throw (IO.userError "rules: runtime paused")
  unless final.messages.any (fun message => (message.splitOn "suspended bundles. Not in force: \
      floor-required, floor-occupied, chair-impartial, second-required, speech-limit, \
      right-to-debate, chair-vote.").length > 1) do
    throw (IO.userError "rules: the status does not list the rules that are not in force")
  let .ok (.done _, strict) := execute { actions := [.status, .quit] }
    | throw (IO.userError "rules: runtime paused")
  if strict.messages.any (fun message => (message.splitOn "Not in force").length > 1) then
    throw (IO.userError "rules: an assembly that applies every rule lists some")
  let lawless : Configuration := { config with rules := { rules with notInForce := [.quorum] } }
  unless lawless.start matches .error "invalid configuration: the rule 'quorum' is always in \
      force and cannot be listed in notInForce" do
    throw (IO.userError "rules: the quorum was taken out of force")
  let wire := encodeJson board
  unless (wire.splitOn "\"notInForce\":[\"second-required\",\"speech-limit\"").length == 2 &&
      decodeJson (α := Configuration) wire == .ok board do
    throw (IO.userError "rules: the configuration codec lost the rules")
  unless (decodeJson (α := Rules) "{\"quorum\":1,\"ordinaryBasis\":\"cast\",\
      \"speechesPerQuestion\":2,\"speechSeconds\":600,\"provenance\":\"\",\
      \"notInForce\":[\"no-such-rule\"]}") matches .error _ do
    throw (IO.userError "rules: an unknown rule was read")
  IO.println "rules: ok"

/-- A step that is out of order is refused, then recorded with an override. The audit lists the
breach and the minutes do not. -/
def audit : IO Unit := do
  let setup : Scenario Unit := do
    start
    floorFor 1
    send (.propose 1 (.main ["plant", "trees"]))
  let .ok (_, run) := setup.run {} | throw (IO.userError "audit: scenario failed")
  let before := script run
  let memory := { before with
    actions := before.actions ++ [.enter [.stateQuestion 0], .enter [.stateQuestion 0] true,
      .audit, .quit],
    times := before.times ++ [run.now, run.now] }
  let .ok (.done result, final) := execute memory | throw (IO.userError "audit: runtime paused")
  let said (phrase : String) := final.messages.any fun message =>
    (message.splitOn phrase).length > 1
  unless said "Rejected: out of order: a motion needs a second before the chair states it \
      [second-required, RONR 4:9-14]. Enter `!` to record it as it happened" do
    throw (IO.userError "audit: the rejection does not offer the override")
  let revision := run.state.revision + 1
  unless said s!"Recorded revision {revision} out of order: second-required [RONR 4:9-14]." do
    throw (IO.userError "audit: the acceptance does not name the breach")
  unless said s!"1 recorded breach of the rules of order:\nrevision {revision}, \
      2026-01-15 00:00: second-required: a motion needs a second before the chair states it \
      [RONR 4:9-14]" do
    throw (IO.userError "audit: the audit does not list the breach")
  unless result.journal.history.flags == [⟨revision, run.now, .secondRequired⟩] do
    throw (IO.userError "audit: wrong flags in the history")
  let output := artifacts config.metadata result.journal
  for phrase in ["second-required", "breach", "out of order"] do
    unless (output.markdown.splitOn phrase).length == 1 &&
        (output.json.splitOn phrase).length == 1 do
      throw (IO.userError s!"audit: the minutes say '{phrase}'")
  -- The journal stores the override, and a journal without it does not replay.
  let wire := snapshot config result.journal
  unless (encodeJson wire |>.splitOn "\"override\":true").length == 2 do
    throw (IO.userError "audit: the journal does not store the override")
  let strict : WireJournal := { wire with
    inputs := wire.inputs.map fun (input : Input wordDomain) => { input with override := false } }
  match strict.restore with
  | .ok _ => throw (IO.userError "audit: a breach replayed without its override")
  | .error _ => pure ()
  -- A history with no flags says so.
  let .ok (_, regular) := basic.run {} | throw (IO.userError "audit: scenario failed")
  let .ok (.done result, _) := execute (script regular)
    | throw (IO.userError "audit: runtime paused")
  unless auditText result.journal == "No recorded step breaches a rule of order." do
    throw (IO.userError "audit: a regular meeting has flags")
  IO.println "audit: ok"

/-- The minutes say who called the meeting to order and who occupied the chair. -/
def chairInMinutes : IO Unit := do
  let .ok (_, run) := Edges.chairProTem.run {} | throw (IO.userError "chair: scenario failed")
  let .ok (.done result, _) := execute (script run) | throw (IO.userError "chair: runtime paused")
  let output := artifacts config.metadata result.journal
  let phrases := ["called to order at 00:00 by Ben Okoro, in the absence of the presiding officer",
    "Cleo Marsh took the chair", "Ada Lindqvist took the chair", "Dev Anand took the chair",
    "The meeting adjourned at 00:00."]
  for phrase in phrases do
    unless (output.markdown.splitOn phrase).length > 1 do
      throw (IO.userError s!"chair: the minutes do not say '{phrase}'")
  unless (output.json.splitOn "\"kind\":\"chairTaken\",\"member\":2").length > 1 do
    throw (IO.userError "chair: the JSON minutes omit the member who took the chair")
  let .ok (_, run) := basic.run {} | throw (IO.userError "chair: scenario failed")
  let .ok (.done result, _) := execute (script run) | throw (IO.userError "chair: runtime paused")
  let regular := (artifacts config.metadata result.journal).markdown
  unless (regular.splitOn "called to order at 00:00, Ada Lindqvist presiding.").length > 1 do
    throw (IO.userError "chair: the minutes do not name the presiding officer")
  IO.println "chairInMinutes: ok"

/-- The minutes say how each vote was taken. A voice vote has no numbers, and a counted vote
has the number on each side. -/
def votesInMinutes : IO Unit := do
  let minutes (program : Scenario Unit) : IO (String × String) := do
    let .ok (_, run) := program.run {} | throw (IO.userError "votes: scenario failed")
    let .ok (.done result, _) := execute (script run)
      | throw (IO.userError "votes: runtime paused")
    let output := artifacts config.metadata result.journal
    pure (output.markdown, output.json)
  let (markdown, json) ← minutes Voting.voiceVote
  unless (markdown.splitOn "The motion was adopted by voice vote.").length > 1 &&
      (json.splitOn "\"method\":\"voice\"").length > 1 do
    throw (IO.userError "votes: the minutes do not record the voice vote")
  let (markdown, _) ← minutes Voting.countedVote
  unless (markdown.splitOn "The motion was lost by counted vote (2 yes, 3 no).").length > 1 do
    throw (IO.userError "votes: the minutes do not record the count")
  IO.println "votesInMinutes: ok"

/-- The Markdown minutes are prose: a heading for each meeting, a paragraph for each recorded
action, a line for a meeting that has not adjourned, and the unresolved business. -/
def proseMinutes : IO Unit := do
  let minutes (program : Scenario Unit) : IO String := do
    let .ok (_, run) := program.run {} | throw (IO.userError "prose: scenario failed")
    let .ok (.done result, _) := execute (script run)
      | throw (IO.userError "prose: runtime paused")
    pure (artifacts config.metadata result.journal).markdown
  let quotes (name text : String) (phrases : List String) : IO Unit := do
    for phrase in phrases do
      unless (text.splitOn phrase).length > 1 do
        throw (IO.userError s!"prose: the minutes of {name} do not say '{phrase}'")
  let count (text phrase : String) : Nat := (text.splitOn phrase).length - 1
  -- Three meetings give three headings, and only the last is unfinished.
  let expiry ← minutes sessionExpiration
  quotes "session expiry" expiry ["## Meeting 0, 2026-01-15\n\n", "## Meeting 1, 2026-02-15\n\n",
    "## Meeting 2, 2026-03-15\n\nAt 00:00, a suspended question expired: Ben Okoro moved \
      “fund the library” (question 0).\n\n", "## Unresolved business\n\nNone.\n"]
  unless count expiry "The meeting adjourned at 00:00." == 2 &&
      count expiry "The meeting had not adjourned when this draft was made." == 1 do
    throw (IO.userError "prose: wrong closing lines")
  -- An appeal has one paragraph, which states its result. A tie sustains the chair.
  let reversed ← minutes appeal
  quotes "appeal" reversed ["At 00:00, the chair ruled the motion out of order \
    (ruling 3, germaneness). Reason: scripted ruling\n\n", "Dev Anand appealed from ruling 3 \
    (question 4). The decision of the chair was reversed by counted vote (1 yes, 2 no).\n\n",
    "moved “fund the museum” (question 0, as amended)."]
  let tied ← minutes appealTie
  quotes "appeal tie" tied ["The decision of the chair was sustained by counted vote \
    (1 yes, 1 no).", "## Unresolved business\n\n- Ben Okoro moved “fund the library” \
    (question 0).\n"]
  unless count reversed "ruling 3" == 2 && count tied "ruling 3" == 2 do
    throw (IO.userError "prose: the result of an appeal is stated twice")
  -- A later day prints its date with the time, and supplied text stays escaped.
  let later ← minutes postponement
  quotes "postponement" later ["The question was postponed to 2026-01-16.\n\n",
    "At 2026-01-16 00:00, the assembly took up again the question: Ben Okoro moved"]
  let referred ← minutes committeeReport
  quotes "committee report" referred ["# Assembly α \\& β\n\n",
    "\n\nBudget \\*review\\*\\n\\# not a heading\n\nDraft minutes, not approved. \
      Source: journal revision 39.\n\nClerk: A\\. Clerk\n\n",
    "moved to refer to the Finance Committee (question 4).",
    "moved to amend question 0 by striking out “library” and inserting “museum” \
      (question 2)."]
  -- A note is a paragraph of its own, in its place among the actions, with its text escaped.
  let noted ← minutes Edges.notes
  quotes "notes" noted ["presiding.\n\nAt 00:00: The treasurer reported a balance of \
    \\$1,204\\.17\\.\n\n", "At 00:00: A guest spoke on the library\\.\n\nAt 00:00: Ben Okoro \
    moved “fund the library”", "The meeting adjourned at 00:00.\n\n## Unresolved"]
  -- An approval is a paragraph of the meeting that made it. The head and the approved meeting
  -- say that its minutes are approved, and the draft of one meeting has its own head.
  let approved ← minutes Edges.approval
  quotes "approval" approved ["Minutes. Approved: meeting 0. Not approved: meeting 1. Source:",
    "## Meeting 0, 2026-01-15\n\nThese minutes were approved as corrected on 2026-02-15.\n\n",
    "the minutes of meeting 0 were approved as corrected: the vote was 3 to 1\n\n"]
  -- An amendment is worded by the motion that it amends. Without that wording it is worded
  -- by the numbers of the words.
  let text := ["fund", "the", "library", "and", "the", "park"]
  unless amendmentText text ⟨3, 3, []⟩ == "striking out “and the park”" &&
      amendmentText text ⟨2, 1, ["*museum*"]⟩ escapeMarkdown ==
        "striking out “library” and inserting “\\*museum\\*”" &&
      amendmentText text ⟨6, 0, ["by", "May"]⟩ == "adding “by May”" &&
      amendmentText text ⟨0, 0, ["fully"]⟩ == "inserting “fully” before “fund”" &&
      amendmentText text ⟨4, 0, ["new"]⟩ == "inserting “new” after “and”" do
    throw (IO.userError "prose: an amendment is worded wrongly")
  let amendment : Question wordDomain :=
    { id := 2, maker := 3, motion := .primary 0 ⟨2, 1, ["museum"]⟩ }
  unless movedText initial.directory amendment ==
        "Dev Anand moved to amend question 0: replace 1 word starting at 2 with museum \
          (question 2)." &&
      movedText initial.directory amendment (some text) ==
        "Dev Anand moved to amend question 0 by striking out “library” and inserting \
          “museum” (question 2)." do
    throw (IO.userError "prose: an amendment is cited wrongly")
  let unescaped : Question wordDomain := { id := 5, maker := 1, motion := .main ["# *bold*"] }
  unless movedText initial.directory unescaped ==
      "Ben Okoro moved “\\# \\*bold\\*” (question 5)." do
    throw (IO.userError "prose: supplied wording is not escaped")
  IO.println "proseMinutes: ok"

/-- A line is entered whole or not at all, with the routine steps that it implies. -/
def lines : IO Unit := do
  let setup : Scenario Unit := start
  let .ok (_, run) := setup.run {} | throw (IO.userError "lines: scenario failed")
  let before := script run
  let wording : Motion wordDomain := .main ["plant", "trees"]
  let entered (actions : List Action) : IO (Exit config × Memory) := do
    let memory := { before with
      actions := before.actions ++ actions ++ [.quit],
      times := before.times ++ actions.map fun _ => run.now }
    let .ok (.done result, final) := execute memory | throw (IO.userError "lines: paused")
    pure (result, final)
  let added (result : Exit config) : List (Input wordDomain) :=
    result.journal.history.inputs.drop run.inputs.length
  let said (final : Memory) (phrase : String) : Bool :=
    final.messages.any fun message => (message.splitOn phrase).length > 1
  -- A motion implies that its mover sought the floor and was recognized.
  let (result, final) ← entered [.enter [.propose 1 wording] false true]
  unless (added result).map (·.command) ==
      [.requestFloor 1, .recognize 0 1, .propose 1 wording] &&
      final.persistCount == before.actions.length + 1 &&
      said final s!"Accepted revisions {run.state.revision + 1} to {run.state.revision + 3}:\
        \n  floor ben (implied)\n  recognize ben (implied)\n  move ben plant trees" do
    throw (IO.userError "lines: a motion does not imply recognition")
  -- Entered exactly, the same command is rejected, and nothing is implied.
  let (result, final) ← entered [.enter [.propose 1 wording]]
  unless (added result).isEmpty && said final "Rejected: out of order:" &&
      said final "floor-required" do
    throw (IO.userError "lines: an exact entry implied a step")
  -- A declared result implies that the question was stated and put. The motion has no
  -- second, so the implied statement is refused and the line enters nothing.
  let moved : Action := .enter [.propose 1 wording] false true
  let (result, final) ← entered [moved, .enter [.declare 0 true] false true]
  unless (added result).length == 3 && final.persistCount == before.actions.length + 1 &&
      said final "Rejected at `state`, a step that the line implies: out of order: a motion \
        needs a second before the chair states it [second-required, RONR 4:9-14]. Enter `!` \
        to record it as it happened" do
    throw (IO.userError "lines: an implied step that is out of order was not refused")
  -- With an override, only the step that breaches a rule is recorded as an override.
  let (result, final) ← entered [moved, .enter [.declare 0 true] true true]
  unless ((added result).drop 3).map (fun input => (input.command, input.override)) ==
      [(.stateQuestion 0, true), (.openVote 0, false), (.declare 0 true, false)] &&
      result.journal.history.flags.map (·.rule) == [.secondRequired] &&
      said final "\n  state (implied; out of order: second-required [RONR 4:9-14])\
        \n  put (implied)\n  carried" do
    throw (IO.userError "lines: the override is not confined to the breaching step")
  -- A seconded motion is stated, put, and voted on by two members in one line.
  let (result, _) ← entered [moved, .enter [.second 2],
    .enter [.vote 1 .yes, .vote 2 .yes] false true, .enter [.announce 0] false true]
  unless ((added result).drop 4).map (·.command) ==
      [.stateQuestion 0, .openVote 0, .vote 1 .yes, .vote 2 .yes, .announce 0] &&
      result.journal.state.pending.isEmpty do
    throw (IO.userError "lines: votes do not imply that the question was put")
  -- Unanimous consent: no objection implies that the chair stated the motion and asked.
  let (result, _) ← entered [moved, .enter [.second 2], .enter [.closeConsent 0] false true]
  unless ((added result).drop 4).map (·.command) ==
      [.stateQuestion 0, .seekConsent 0, .closeConsent 0] do
    throw (IO.userError "lines: consent does not imply the request for it")
  -- Debate follows the statement, and a speaker yields to the next.
  let (result, _) ← entered [moved, .enter [.second 2], .enter [.speak 1] false true,
    .enter [.speak 2] false true, .enter [.openVote 0] false true]
  unless ((added result).drop 4).map (·.command) ==
      [.stateQuestion 0, .requestFloor 1, .recognize 0 1, .speak 1,
        .yieldFloor 1, .requestFloor 2, .recognize 0 2, .speak 2, .yieldFloor 2, .openVote 0] do
    throw (IO.userError "lines: debate does not imply the statement and the floor")
  -- A line of several commands is entered whole or not at all.
  let (result, final) ← entered [.enter [.attendance 0 1 false, .attendance 0 9 true]]
  unless (added result).isEmpty && result.journal.state.present == run.state.present &&
      said final "Rejected at `here 9`: " && said final "Nothing from this line was entered" do
    throw (IO.userError "lines: a refused line was entered in part")
  -- A step that is in order is not recorded as an override, and an empty line enters nothing.
  let (result, final) ← entered [.enter [.attendance 0 1 false] true, .enter []]
  unless (added result).map (·.override) == [false] && said final "Nothing was entered." do
    throw (IO.userError "lines: a step in order was recorded as an override")
  -- The shorthand reads several members as one command each.
  unless Shorthand.read initial "here ada ben 3" ==
      .ok [.attendance 0 0 true, .attendance 0 1 true, .attendance 0 3 true] &&
      Shorthand.read initial "yes ben cleo" == .ok [.vote 1 .yes, .vote 2 .yes] &&
      Shorthand.read initial "second ben cleo" != .ok [.second 1, .second 2] do
    throw (IO.userError "lines: several members are read wrongly")
  IO.println "lines: ok"

/-- `undo` takes recorded steps back. The journal returns to what it was and keeps the steps. -/
def undo : IO Unit := do
  let setup : Scenario Unit := start
  let .ok (_, run) := setup.run {} | throw (IO.userError "undo: scenario failed")
  let before := script run
  let revision := run.state.revision
  let entered (actions : List Action) (failAt : Option Nat := none) :
      IO (Exit config × Memory) := do
    let memory := { before with
      actions := before.actions ++ actions ++ [.quit],
      times := before.times ++ actions.map fun _ => run.now,
      failPersistAt := failAt.map (before.actions.length + ·) }
    let .ok (.done result, final) := execute memory | throw (IO.userError "undo: paused")
    pure (result, final)
  let said (final : Memory) (phrase : String) : Bool :=
    final.messages.any fun message => (message.splitOn phrase).length > 1
  let moved (word : String) : Action := .enter [.propose 1 (.main ["plant", word])] false true
  -- A line of three steps is taken back whole. The state and the inputs are those from before.
  let (result, final) ← entered [moved "tres", .undo 3]
  unless result.journal.history.inputs == run.inputs && result.journal.state == run.state &&
      final.persistCount == before.actions.length + 2 do
    throw (IO.userError "undo: the journal did not return to what it was")
  unless result.journal.retracted.map (fun step => (step.revision, step.text)) ==
      [(revision + 3, "move ben plant tres"), (revision + 2, "recognize ben"),
        (revision + 1, "floor ben")] &&
      result.journal.entered.length == run.inputs.length + 3 &&
      said final s!"Took back revisions {revision + 1} to {revision + 3}:\
        \n  floor ben\n  recognize ben\n  move ben plant tres" do
    throw (IO.userError "undo: the steps that were taken back are not kept")
  -- The stored journal gives the same journal back, with the steps that were taken back.
  let some text := final.journal | throw (IO.userError "undo: nothing was stored")
  let .ok (wire : WireJournal) := decodeJson text | throw (IO.userError "undo: unreadable")
  let .ok restored := wire.restore | throw (IO.userError "undo: the stored journal is refused")
  unless wire.inputs == run.inputs && restored.retracted == result.journal.retracted &&
      encodeJson wire == text do
    throw (IO.userError "undo: the stored journal differs")
  -- A journal from which nothing was taken back is stored as before.
  let (_, plain) ← entered []
  unless plain.journal.all fun stored => (stored.splitOn "retracted").length == 1 do
    throw (IO.userError "undo: a journal with nothing taken back mentions it")
  -- The line is entered again, corrected, at the revisions that the slip had.
  let (result, final) ← entered [moved "tres", .undo 1, moved "trees"]
  unless result.journal.state.revision == revision + 3 &&
      result.journal.state.proposal.map (·.motion) == some (.main ["plant", "trees"]) &&
      result.journal.retracted.map (·.text) == ["move ben plant tres"] &&
      said final s!"Took back revision {revision + 3}: move ben plant tres" do
    throw (IO.userError "undo: the corrected line was not entered")
  -- Nothing is taken back when the journal has fewer steps, or when none is asked for.
  let (result, final) ← entered [.undo 0, .undo (run.inputs.length + 1)]
  unless result.journal.history.inputs == run.inputs && result.journal.retracted.isEmpty &&
      final.persistCount == before.actions.length && said final "Nothing was taken back." &&
      said final s!"The journal has {run.inputs.length} recorded steps, so \
        {run.inputs.length + 1} cannot be taken back." do
    throw (IO.userError "undo: steps that the journal does not have were taken back")
  -- A draft of a revision that was taken back is set aside. The corrected line is published
  -- at the same revision, and the earlier draft is kept.
  let (result, final) ← entered [moved "tres", .export, .undo 1, moved "trees"]
  unless result.code == 0 && final.setAside.map (·.revision) == [revision + 3] &&
      final.exports.map (·.revision) == [revision + 3] &&
      final.exports.all (fun output => (output.markdown.splitOn "plant trees").length > 1) &&
      final.setAside.all (fun output => (output.markdown.splitOn "plant tres").length > 1) do
    throw (IO.userError "undo: the draft of a revision that was taken back is in the way")
  -- When the shorter journal cannot be stored, the steps stay.
  let (result, _) ← entered [moved "tres", .undo 3] (failAt := some 2)
  unless result.code == 1 && result.journal.history.inputs.length == run.inputs.length + 3 &&
      result.journal.retracted.isEmpty do
    throw (IO.userError "undo: steps were taken back without being stored")
  IO.println "undo: ok"

/-- `?` lists the lines that are in order now, and `?` before a line reads the line and records
nothing. -/
def options : IO Unit := do
  let setup : Scenario Unit := start
  let .ok (_, run) := setup.run {} | throw (IO.userError "options: scenario failed")
  let before := script run
  let wording : Motion wordDomain := .main ["plant", "trees"]
  let asked : List Action := [.options, .attempt [.propose 1 wording] true,
    .attempt [.declare 0 true] true, .attempt [.propose 1 wording]]
  let memory := { before with
    actions := before.actions ++ asked ++ [.quit],
    times := before.times ++ asked.map fun _ => run.now }
  let .ok (.done result, final) := execute memory | throw (IO.userError "options: paused")
  let said (phrase : String) : Bool :=
    final.messages.any fun message => (message.splitOn phrase).length > 1
  -- Asking records nothing.
  unless result.journal.history.inputs == run.inputs &&
      final.persistCount == before.actions.length do
    throw (IO.userError "options: a question about a line was recorded")
  unless said "In order now:\n  here MEMBER...: every member" &&
      said "\n  move MEMBER WORDS: " && said "\n  adjourned\n" && !said "\n  second MEMBER" &&
      said "In order. Nothing was recorded. The line would enter:\
        \n  floor ben (implied)\n  recognize ben (implied)\n  move ben plant trees" &&
      said "Would be rejected at `put`, a step that the line implies: not possible: " &&
      said "Would be rejected: out of order: a member needs the floor" do
    throw (IO.userError "options: wrong answers")
  -- The member in the chair does not move, and every other member may.
  let listed := Options.inOrder result.journal run.now
  let movers := ((listed.find? (·.verb.name == "move")).map (·.members)).getD []
  unless movers.length + 1 == roster.length && !movers.contains "ada" do
    throw (IO.userError s!"options: wrong movers {movers}")
  -- In every scenario, each verb that is listed has a line that the shorthand reads and the
  -- journal enters.
  let mut lines := 0
  for (name, program) in scenarios do
    let .ok (_, run) := program.run {} | throw (IO.userError s!"options: {name} failed")
    let config : Configuration := { config with rules := run.rules }
    let .ok start := config.start | throw (IO.userError s!"options: {name} did not start")
    let .ok journal := start.replay run.inputs
      | throw (IO.userError s!"options: {name} did not replay")
    for entry in Options.inOrder journal run.now do
      let some parameters := (Options.trials journal.state run.now entry.verb).find?
          (Options.enters journal run.now entry.verb)
        | throw (IO.userError s!"options: {name}: {entry.verb.name} has no line")
      let line := " ".intercalate (entry.verb.name :: parameters)
      let .ok commands := Shorthand.read journal.state line
        | throw (IO.userError s!"options: {name}: `{line}` is not read")
      let .ok _ := journal.enter run.now false true commands
        | throw (IO.userError s!"options: {name}: `{line}` is listed and is not entered")
      lines := lines + 1
  unless lines > 4 * scenarios.length do
    throw (IO.userError s!"options: only {lines} lines were listed")
  IO.println "options: ok"

/-- The audit says what can still be done about each recorded breach. -/
def standing : IO Unit := do
  unless RuleCode.all.filter (·.standing == .cured) == [.secondRequired] &&
      RuleCode.all.filter (·.standing == .continuing) == [.quorum, .voterEligible] &&
      RuleCode.all.all (fun rule => (rule.remedy.splitOn "[RONR ").length == 2) do
    throw (IO.userError "standing: the rules are classed wrongly")
  let audited (program : Scenario Unit) : IO String := do
    let .ok (_, run) := program.run {} | throw (IO.userError "standing: scenario failed")
    let config : Configuration := { config with rules := run.rules }
    let .ok start := config.start | throw (IO.userError "standing: no start")
    let .ok journal := start.replay run.inputs | throw (IO.userError "standing: no replay")
    pure (auditText journal)
  let count (text phrase : String) : Nat := (text.splitOn phrase).length - 1
  -- Two decisions without a quorum continue, and a motion without a second is cured.
  let quorum ← audited Irregular.withoutQuorum
  let second ← audited Irregular.withoutSecond
  unless count quorum "\n  continuing: the action is void unless the assembly ratifies it" == 2 &&
      count second "\n  cured: the lack of a second stops mattering" == 1 &&
      count second "continuing" == 0 do
    throw (IO.userError "standing: the audit classes a breach wrongly")
  IO.println "standing: ok"

/-- info: allScenarios: ok -/
#guard_msgs in
#eval allScenarios
/-- info: standing: ok -/
#guard_msgs in
#eval standing

/-- The draft of one meeting is the head and that meeting, and the whole draft is the head, the
meetings in order and the unresolved business. -/
def printedMeetings : IO Unit := do
  let .ok (_, run) := Edges.unfinishedBusiness.run {}
    | throw (IO.userError "printed: no scenario")
  let config : Configuration := { config with rules := run.rules }
  let .ok start := config.start | throw (IO.userError "printed: no start")
  let .ok journal := start.replay run.inputs | throw (IO.userError "printed: no replay")
  let head := renderHead config.metadata journal.state.revision
  let numbers := (meetingEntries journal).filterMap (·.head?.map (·.meeting))
  let parts := numbers.filterMap (renderMeetingMarkdown config.metadata journal)
  unless numbers == [0, 1] && parts.length == 2 && parts.all (·.startsWith head) &&
      (renderMarkdown config.metadata journal).startsWith
        (head ++ String.join (parts.map fun part => (part.drop head.length).toString)) &&
      (renderMeetingMarkdown config.metadata journal 2).isNone do
    throw (IO.userError "printed: the meetings do not make up the draft")
  IO.println "printedMeetings: ok"

/-- info: printedMeetings: ok -/
#guard_msgs in
#eval printedMeetings
/-- info: options: ok -/
#guard_msgs in
#eval options
/-- info: lines: ok -/
#guard_msgs in
#eval lines
/-- info: undo: ok -/
#guard_msgs in
#eval undo
/-- info: proseMinutes: ok -/
#guard_msgs in
#eval proseMinutes
/-- info: shorthand: 1152 of 1153 inputs written and read back -/
#guard_msgs in
#eval shorthand
/-- info: votesInMinutes: ok -/
#guard_msgs in
#eval votesInMinutes
/-- info: names: ok -/
#guard_msgs in
#eval names

/-- info: chairInMinutes: ok -/
#guard_msgs in
#eval chairInMinutes
/-- info: audit: ok -/
#guard_msgs in
#eval audit
/-- info: rules: ok -/
#guard_msgs in
#eval rulesInForce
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

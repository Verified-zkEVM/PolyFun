/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.App.Machine
public import Examples.Parliament.App.Shorthand
import Std.Time

/-! # Line-oriented terminal input: shorthand, guided prompts and JSON -/

@[expose] public section

namespace Parliament.App.Terminal

open Lean

/-- Display text and immediately flush the terminal prompt. -/
def print (text : String) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStr text
  stdout.flush

/-- EOF is explicit, including when the operator stops midway through a guided action. -/
def line (prompt : String) : IO (Option String) := do
  print prompt
  let text ← (← IO.getStdin).getLine
  if text.isEmpty then return none
  return some (text.trimAscii.toString)

/-- Required input in the guided parser; cancellation never creates a partial command. -/
def required (prompt : String) : ExceptT String IO String := do
  match ← line prompt with
  | none => throw "end of input during action; no command submitted"
  | some text => pure text

/-- Parse one typed JSON value used for a command parameter. -/
def value {α : Type} [FromJson α] (prompt : String) : ExceptT String IO α := do
  let text ← required prompt
  match decodeJson text with
  | .ok result => pure result
  | .error error => throw error

/-- Prompt for a Gregorian date. -/
def date : ExceptT String IO Date := do
  let text ← required "Date as YYYY-MM-DD: "
  match Date.ofIso? text with
  | some date => pure date
  | none => throw s!"expected a date as YYYY-MM-DD, got '{text}'"

/-- Prompt for a date and a time of day. -/
def instant (prompt : String) : ExceptT String IO Instant := do
  let text ← required prompt
  match Instant.ofIso? text with
  | some instant => pure instant
  | none => throw s!"expected a time as YYYY-MM-DDTHH:MM, got '{text}'"

/-- The time the operator has set, if any. While it is set, every input takes it. -/
abbrev Clock := IO.Ref (Option Instant)

/-- What the terminal keeps between lines. -/
structure Session where
  /-- The time the operator has set, if any. -/
  clock : Clock
  /-- The commands of the last line entered, and whether the line implies routine steps. A
  line that is only `!` enters them again with an override. -/
  last : IO.Ref (Option (List (Command wordDomain) × Bool))
  /-- The revisions at which this session has asked for a line, the latest first. Each is
  greater than the next. `undo` returns to the one before the latest. -/
  marks : IO.Ref (List Nat)

/-- The time of an input: the time the operator set, or else the local time of this machine. -/
def now (clock : Clock) : IO Instant := do
  if let some time ← clock.get then return time
  let wall ← Std.Time.PlainDateTime.now
  return ⟨⟨wall.date.year.toInt.toNat, wall.date.month.toNat, wall.date.day.toNat⟩,
    wall.time.hour.toNat * 3600 + wall.time.minute.toNat * 60 + wall.time.second.toNat⟩

/-- Set or release the operator's clock. `time now` returns to the clock of this machine. -/
def setClock (clock : Clock) (state : AssemblyState wordDomain) (text : String) : IO Action := do
  if text == "now" then
    clock.set none
    return .note "Inputs take the time of this machine's clock."
  match Instant.ofIso? text with
  | none => return .invalid s!"expected `time now` or `time YYYY-MM-DDTHH:MM`, got '{text}'"
  | some time =>
    if !decide time.Valid then return .invalid s!"'{text}' is not a valid date and time"
    clock.set (some time)
    let warning := if time < state.now then
      s!" This is earlier than the last recorded time, {state.now.iso}." else ""
    return .note s!"Inputs take the time {time.iso} until the next `time` line.{warning}"

/-- Guided motion construction retains structured word edits and question identities. -/
def motion : ExceptT String IO (Motion wordDomain) := do
  let kind ← required "Motion (main, primary, secondary, refer, postpone, previousQuestion, \
    table, takeFromTable, recess, adjourn, withdrawal, appeal): "
  match kind with
  | "main" => pure (.main (← value (α := List String) "Wording as a JSON array of words: "))
  | "primary" => pure (.primary (← value "Target question ID: ")
      (← value (α := WordEdit)
        "Edit as JSON {\"start\":0,\"count\":1,\"words\":[\"replacement\"]}: "))
  | "secondary" => pure (.secondary (← value "Target amendment ID: ")
      (← value (α := WordSecondary)
        "Secondary edit as JSON (wording/edit or narrow/offset,count): "))
  | "refer" => pure (.refer (← value "Committee ID: "))
  | "postpone" => pure (.postpone (← date))
  | "previousQuestion" => pure (.previousQuestion (← value "Last question ID in scope: "))
  | "table" => pure .table
  | "takeFromTable" => pure (.takeFromTable (← value "Tabled main question ID: "))
  | "recess" => pure (.recess (← instant "Recess ends at (YYYY-MM-DDTHH:MM): "))
  | "adjourn" => pure .adjourn
  | "withdrawal" => pure (.withdrawal (← value "Question ID: "))
  | "appeal" => pure (.appeal (← value "Ruling request ID: "))
  | _ => throw "unknown motion kind"

/-- Guided construction covers every public procedural command. -/
def command (name : String) : ExceptT String IO (Command wordDomain) := do
  if name == "unsupported" then return .unsupported (← required "Procedure name: ")
  if name == "note" then return .note (← required "Text: ")
  let actor ← value "Actor member ID: "
  match name with
  | "openMeeting" => pure (.openMeeting actor)
  | "advanceBusiness" => pure (.advanceBusiness actor)
  | "attendance" => pure (.attendance actor (← value "Member ID: ")
      (← value "Present (true/false): "))
  | "preside" => pure (.preside actor (← value "ID of the member who takes the chair: "))
  | "requestFloor" => pure (.requestFloor actor)
  | "recognize" => pure (.recognize actor (← value "Member ID: "))
  | "speak" => pure (.speak actor)
  | "yieldFloor" => pure (.yieldFloor actor)
  | "propose" => pure (.propose actor (← motion))
  | "second" => pure (.second actor)
  | "stateQuestion" => pure (.stateQuestion actor)
  | "lackSecond" => pure (.lackSecond actor)
  | "withdraw" => pure (.withdraw actor)
  | "pointOfOrder" => pure (.pointOfOrder actor (← required "Reason: ")
      (← value "Remedy as JSON string (none, releaseFloor, discardProposal, \
        cancelPoll, reopenDebate): "))
  | "answerJudgment" => pure (.answerJudgment actor (← value "Request ID: ")
      (← value "Issuance revision: ")
      ⟨← value "Allowed (true/false): ", ← required "Explanation: "⟩)
  | "continueAfterRuling" => pure (.continueAfterRuling actor)
  | "openVote" => pure (.openVote actor)
  | "vote" => pure (.vote actor (← value "Choice as JSON string (yes/no/abstain): "))
  | "announce" => pure (.announce actor)
  | "declare" => pure (.declare actor (← value "Adopted (true/false): "))
  | "count" => pure (.count actor ⟨← value "Votes in the affirmative: ",
      ← value "Votes in the negative: "⟩)
  | "seekConsent" => pure (.seekConsent actor)
  | "object" => pure (.object actor)
  | "closeConsent" => pure (.closeConsent actor)
  | "report" => pure (.report actor (← value "Committee ID: ") (← value "Main question ID: "))
  | "resumeDue" => pure (.resumeDue actor (← value "Main question ID: "))
  | "resumeRecess" => pure (.resumeRecess actor)
  | "declareAdjourned" => pure (.declareAdjourned actor)
  | "nextMeeting" => pure (.nextMeeting actor
      (← value "Calendar JSON (nextRegular, meeting, session, termsContinue): ")
      (← value "New session (true/false): "))
  | _ => throw "unknown command; enter help to list actions"

/-- All procedural names accepted by the guided terminal. -/
def commandNames : List String := ["openMeeting", "advanceBusiness", "attendance", "preside",
  "requestFloor", "recognize", "speak", "yieldFloor", "propose", "second", "stateQuestion",
  "lackSecond", "withdraw", "pointOfOrder", "answerJudgment", "continueAfterRuling", "openVote",
  "vote", "announce", "declare", "count", "seekConsent", "object", "closeConsent", "report",
  "resumeDue",
  "resumeRecess", "declareAdjourned", "nextMeeting", "note", "unsupported"]

/-- Read one line: a JSON object, the name of a command followed by guided parameters, or a
line of the shorthand. A JSON object and a guided command are entered exactly. A line of the
shorthand implies the routine steps that put it in order. -/
def commandLine (state : AssemblyState wordDomain) (text : String) :
    IO (Except String (List (Command wordDomain) × Bool)) := do
  if text.startsWith "{" then return (decodeJson text).map ([·], false)
  else if commandNames.contains text then return (← (command text).run).map ([·], false)
  else return (Shorthand.read state text).map (·, true)

/-- Show actual pending wording and outstanding interpretive information before requesting input.
A line that begins with `!` is entered with an override of the rules of order. -/
def readAction (session : Session) (state : AssemblyState wordDomain) : IO Action := do
  let names := state.directory
  let chair := if state.chairEmpty then "the chair is empty"
    else s!"{names.memberName state.chair} in the chair"
  print s!"\nMeeting {state.calendar.meeting}; revision {state.revision}; \
    {phaseText state.phase}; {chair}\n"
  let worded (question : Question wordDomain) : String :=
    questionText names question (amendedWording state question)
  for question in state.pending do print (worded question ++ "\n")
  if let some proposal := state.proposal then
    print ("Proposed: " ++ worded proposal ++ "\n")
  if let some request := state.judgment then
    print s!"Judgment {request.id}, issuance revision {request.revision}: {request.reason}\n"
  session.marks.modify fun marks => state.revision :: marks.filter (· < state.revision)
  let some text ← line
      "Action (help, ?, status, audit, judge, export, time, undo, quit, or a command): "
    | return .quit
  if text == "undo" then
    return match ← session.marks.get with
      | latest :: before :: _ => .undo (latest - before)
      | _ => .invalid "no line has been entered in this session that `undo` could take back. \
          `undo N` takes back the last N recorded steps"
  if text == "?" then return .options
  if text.startsWith "?" then
    return match ← commandLine state (text.drop 1).trimAscii.toString with
      | .ok (commands, imply) => .attempt commands imply
      | .error error => .invalid error
  if text.startsWith "undo " then
    return match (text.drop 5).trimAscii.toString.toNat? with
      | some steps => .undo steps
      | none => .invalid "expected a number of recorded steps. Usage: undo [N]"
  if text.startsWith "time " then
    return ← setClock session.clock state (text.drop 5).trimAscii.toString
  if text.startsWith "!" then
    let rest := (text.drop 1).trimAscii.toString
    let chosen ← if rest.isEmpty then
        pure (match ← session.last.get with
          | some previous => .ok previous
          | none => .error "no line has been entered that `!` could record")
      else commandLine state rest
    match chosen with
    | .ok (commands, imply) =>
      session.last.set (some (commands, imply))
      return .enter commands true imply
    | .error error => return .invalid error
  match text with
  | "quit" => return .quit
  | "export" => return .export
  | "judge" => return .judge
  | "status" => return .status
  | "audit" => return .audit
  | "help" =>
    print "One line records one thing that happens. A member is named by a word of the \
      member's name or by number.\n"
    print (Shorthand.help ++ "\n")
    print "A line implies the routine steps that put it in order: a member who moves or \
      speaks was recognized, and a question that is voted on was stated and put. The steps \
      are entered with the line, and the line is entered whole or not at all.\n"
    print "Every command also has a JSON form, and guided prompts under its name. Both are \
      entered exactly, with no implied step:\n"
    print (String.intercalate ", " commandNames ++ "\n")
    print "Each line takes the time of this machine's clock. `time YYYY-MM-DDTHH:MM` sets \
      the time by hand, and `time now` returns to the clock.\n"
    print "A step that breaches a rule of order is rejected. `!` alone enters the last \
      line again and records each such step with its breaches, and so does `!` before a \
      line. `audit` lists the recorded breaches.\n"
    print "`?` lists the lines that are in order now. `?` before a line says what the line \
      would enter, or why it would be rejected, and records nothing.\n"
    print "`undo` takes back the last line that was entered in this session, with the steps \
      that it implied. `undo N` takes back the last N recorded steps. The journal keeps what \
      was taken back, and `audit` lists it. Use it for a slip in the record. An assembly \
      reverses its own acts by motions.\n"
    return .status
  | _ =>
    match ← commandLine state text with
    | .ok (commands, imply) =>
      session.last.set (some (commands, imply))
      return .enter commands false imply
    | .error error => return .invalid error

/-- Human interpretation is an IO response to an exact request, with explicit cancellation. -/
def judgment (names : Directory) (request : JudgmentRequest wordDomain) :
    IO (Option (JudgmentReply request)) := do
  print s!"Judgment {request.id}: {issueText request.issue}\n{request.reason}\n"
  if let some q := request.proposal then print ("Proposal: " ++ questionText names q ++ "\n")
  for q in request.context do print ("Pending: " ++ questionText names q ++ "\n")
  for q in request.suspended do print ("Suspended: " ++ questionText names q ++ "\n")
  for decision in request.history.reverse do
    print s!"Prior decision ({if decision.adopted then "adopted" else "not adopted"}): \
      {questionText names decision.question}\n"
  let some text ← line "Ruling (allow, deny, cancel): " | return none
  if text == "cancel" then return none
  if text != "allow" && text != "deny" then
    print "Invalid ruling; cancelled without a reply.\n"
    return none
  let some reason ← line "Explanation: " | return none
  return some ⟨⟨text == "allow", reason⟩⟩

end Parliament.App.Terminal

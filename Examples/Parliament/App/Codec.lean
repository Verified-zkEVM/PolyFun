/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Minutes.Document
public import Lean

/-! # Versioned wire data; only commands and configuration are trusted after validation -/

@[expose] public section

namespace Parliament

open Lean

/-- An identifier is written as its number. -/
instance {kind : IdKind} : ToJson (Id kind) := ⟨fun id => toJson id.number⟩
instance {kind : IdKind} : FromJson (Id kind) := ⟨fun json => Id.mk <$> fromJson? json⟩

/-- A date is written as `YYYY-MM-DD`. -/
instance : ToJson Date := ⟨fun date => toJson date.iso⟩
instance : FromJson Date := ⟨fun json => do
  let text ← (fromJson? json : Except String String)
  match Date.ofIso? text with
  | some date => pure date
  | none => throw s!"expected a date as YYYY-MM-DD, got '{text}'"⟩

/-- An instant is written as `YYYY-MM-DDTHH:MM:SS`. -/
instance : ToJson Instant := ⟨fun instant => toJson instant.iso⟩
instance : FromJson Instant := ⟨fun json => do
  let text ← (fromJson? json : Except String String)
  match Instant.ofIso? text with
  | some instant => pure instant
  | none => throw s!"expected a time as YYYY-MM-DDTHH:MM:SS, got '{text}'"⟩

/-- A rule of order is written as its stable name. -/
instance : ToJson RuleCode := ⟨fun code => toJson code.name⟩
instance : FromJson RuleCode := ⟨fun json => do
  let text ← (fromJson? json : Except String String)
  match RuleCode.ofName? text with
  | some code => pure code
  | none => throw s!"unknown rule of order '{text}'"⟩

deriving instance ToJson, FromJson for Vote, Threshold, Denominator, Tally,
  Rules, Member, Committee, Calendar, WordEdit, WordSecondary, MotionKind, IssueKind, Remedy,
  Ruling, Disposition, BusinessClass, DecisionMethod

/-- Monomorphic motion encoding for the first executable's word domain. -/
inductive WireMotion where
  | main (text : List String)
  | primary (target : QuestionId) (edit : WordEdit)
  | secondary (target : QuestionId) (edit : WordSecondary)
  | refer (committee : CommitteeId)
  | postpone (dueDate : Date)
  | previousQuestion (through : QuestionId)
  | table
  | takeFromTable (target : QuestionId)
  | recess (ends : Instant)
  | adjourn
  | withdrawal (target : QuestionId)
  | appeal (ruling : RequestId)
  deriving ToJson, FromJson

/-- Erase the wire wrapper without changing any motion parameters. -/
def WireMotion.toMotion : WireMotion → Motion wordDomain
  | .main text => .main text
  | .primary target edit => .primary target edit
  | .secondary target edit => .secondary target edit
  | .refer committee => .refer committee
  | .postpone dueDate => .postpone dueDate
  | .previousQuestion through => .previousQuestion through
  | .table => .table
  | .takeFromTable target => .takeFromTable target
  | .recess ends => .recess ends
  | .adjourn => .adjourn
  | .withdrawal target => .withdrawal target
  | .appeal ruling => .appeal ruling

/-- Select the concrete word-domain wire representation. -/
def WireMotion.ofMotion : Motion wordDomain → WireMotion
  | .main text => .main text
  | .primary target edit => .primary target edit
  | .secondary target edit => .secondary target edit
  | .refer committee => .refer committee
  | .postpone dueDate => .postpone dueDate
  | .previousQuestion through => .previousQuestion through
  | .table => .table
  | .takeFromTable target => .takeFromTable target
  | .recess ends => .recess ends
  | .adjourn => .adjourn
  | .withdrawal target => .withdrawal target
  | .appeal ruling => .appeal ruling

theorem WireMotion.roundtrip (motion : Motion wordDomain) :
    (ofMotion motion).toMotion = motion := by cases motion <;> rfl

instance : ToJson (Motion wordDomain) := ⟨fun m => toJson (WireMotion.ofMotion m)⟩
instance : FromJson (Motion wordDomain) := ⟨fun j => WireMotion.toMotion <$> fromJson? j⟩

/-- Concrete command encoding; every current public command has a wire constructor. -/
inductive WireCommand where
  | openMeeting (actor : MemberId)
  | advanceBusiness (actor : MemberId)
  | attendance (actor member : MemberId) (present : Bool)
  | preside (actor member : MemberId)
  | requestFloor (actor : MemberId)
  | recognize (actor member : MemberId)
  | speak (actor : MemberId)
  | yieldFloor (actor : MemberId)
  | propose (actor : MemberId) (motion : Motion wordDomain)
  | second (actor : MemberId)
  | stateQuestion (actor : MemberId)
  | lackSecond (actor : MemberId)
  | withdraw (actor : MemberId)
  | pointOfOrder (actor : MemberId) (reason : String) (remedy : Remedy)
  | answerJudgment (actor : MemberId) (request : RequestId) (revision : Nat) (answer : Ruling)
  | continueAfterRuling (actor : MemberId)
  | openVote (actor : MemberId)
  | vote (actor : MemberId) (choice : Vote)
  | announce (actor : MemberId)
  | declare (actor : MemberId) (adopted : Bool)
  | count (actor : MemberId) (tally : Tally)
  | seekConsent (actor : MemberId)
  | object (actor : MemberId)
  | closeConsent (actor : MemberId)
  | report (actor : MemberId) (committee : CommitteeId) (question : QuestionId)
  | resumeDue (actor : MemberId) (question : QuestionId)
  | resumeRecess (actor : MemberId)
  | declareAdjourned (actor : MemberId)
  | approveMinutes (actor : MemberId) (meeting : Nat) (correction : String)
  | nextMeeting (actor : MemberId) (calendar : Calendar) (newSession : Bool)
  | note (text : String)
  | unsupported (name : String)
  deriving ToJson, FromJson

/-- Interpret a parsed wire command without adding implicit procedural actions. -/
def WireCommand.toCommand : WireCommand → Command wordDomain
  | .openMeeting a => .openMeeting a
  | .advanceBusiness a => .advanceBusiness a
  | .attendance a m p => .attendance a m p
  | .preside a m => .preside a m
  | .requestFloor a => .requestFloor a
  | .recognize a m => .recognize a m
  | .speak a => .speak a
  | .yieldFloor a => .yieldFloor a
  | .propose a m => .propose a m
  | .second a => .second a
  | .stateQuestion a => .stateQuestion a
  | .lackSecond a => .lackSecond a
  | .withdraw a => .withdraw a
  | .pointOfOrder a r m => .pointOfOrder a r m
  | .answerJudgment a r v answer => .answerJudgment a r v answer
  | .continueAfterRuling a => .continueAfterRuling a
  | .openVote a => .openVote a
  | .vote a v => .vote a v
  | .announce a => .announce a
  | .declare a adopted => .declare a adopted
  | .count a tally => .count a tally
  | .seekConsent a => .seekConsent a
  | .object a => .object a
  | .closeConsent a => .closeConsent a
  | .report a c q => .report a c q
  | .resumeDue a q => .resumeDue a q
  | .resumeRecess a => .resumeRecess a
  | .declareAdjourned a => .declareAdjourned a
  | .approveMinutes a meeting correction => .approveMinutes a meeting correction
  | .nextMeeting a c n => .nextMeeting a c n
  | .note text => .note text
  | .unsupported name => .unsupported name

/-- Encode a raw command with all identities and parameters preserved. -/
def WireCommand.ofCommand : Command wordDomain → WireCommand
  | .openMeeting a => .openMeeting a
  | .advanceBusiness a => .advanceBusiness a
  | .attendance a m p => .attendance a m p
  | .preside a m => .preside a m
  | .requestFloor a => .requestFloor a
  | .recognize a m => .recognize a m
  | .speak a => .speak a
  | .yieldFloor a => .yieldFloor a
  | .propose a m => .propose a m
  | .second a => .second a
  | .stateQuestion a => .stateQuestion a
  | .lackSecond a => .lackSecond a
  | .withdraw a => .withdraw a
  | .pointOfOrder a r m => .pointOfOrder a r m
  | .answerJudgment a r v answer => .answerJudgment a r v answer
  | .continueAfterRuling a => .continueAfterRuling a
  | .openVote a => .openVote a
  | .vote a v => .vote a v
  | .announce a => .announce a
  | .declare a adopted => .declare a adopted
  | .count a tally => .count a tally
  | .seekConsent a => .seekConsent a
  | .object a => .object a
  | .closeConsent a => .closeConsent a
  | .report a c q => .report a c q
  | .resumeDue a q => .resumeDue a q
  | .resumeRecess a => .resumeRecess a
  | .declareAdjourned a => .declareAdjourned a
  | .approveMinutes a meeting correction => .approveMinutes a meeting correction
  | .nextMeeting a c n => .nextMeeting a c n
  | .note text => .note text
  | .unsupported name => .unsupported name

theorem WireCommand.roundtrip (command : Command wordDomain) :
    (ofCommand command).toCommand = command := by cases command <;> rfl

instance : ToJson (Command wordDomain) := ⟨fun c => toJson (WireCommand.ofCommand c)⟩
instance : FromJson (Command wordDomain) := ⟨fun j => WireCommand.toCommand <$> fromJson? j⟩

/-- A timed command, as a journal stores it. The `override` field is written only when the
input overrides the rules of order. -/
instance : ToJson (Input wordDomain) := ⟨fun input =>
  Json.mkObj ([("time", toJson input.time), ("command", toJson input.command)] ++
    if input.override then [("override", toJson true)] else [])⟩
instance : FromJson (Input wordDomain) := ⟨fun json => do
  let override ← match json.getObjVal? "override" with
    | .ok value => fromJson? value
    | .error _ => pure false
  pure ⟨← json.getObjValAs? Instant "time", ← json.getObjValAs? (Command wordDomain) "command",
    override⟩⟩

instance : ToJson (Question wordDomain) := ⟨fun q => Json.mkObj [
  ("id", toJson q.id), ("version", toJson q.version), ("maker", toJson q.maker),
  ("motion", toJson q.motion)]⟩

instance : ToJson (MinuteAction wordDomain) := ⟨fun action => match action with
  | .opened caller presiding => Json.mkObj [("kind", "opened"), ("by", toJson caller),
      ("presiding", toJson presiding)]
  | .chairTaken member => Json.mkObj [("kind", "chairTaken"), ("member", toJson member)]
  | .decided q adopted method => Json.mkObj [("kind", "decided"),
      ("question", toJson q), ("adopted", toJson adopted), ("method", toJson method)]
  | .notSeconded q => Json.mkObj [("kind", "notSeconded"), ("question", toJson q)]
  | .withdrawn q => Json.mkObj [("kind", "withdrawn"), ("question", toJson q)]
  | .ruled id issue answer => Json.mkObj [("kind", "ruled"), ("request", toJson id),
      ("issue", toJson issue), ("answer", toJson answer)]
  | .appealResolved id sustained => Json.mkObj [("kind", "appealResolved"),
      ("request", toJson id), ("sustained", toJson sustained)]
  | .suspended q disposition => Json.mkObj [("kind", "suspended"),
      ("question", toJson q), ("disposition", toJson disposition)]
  | .resumed q => Json.mkObj [("kind", "resumed"), ("question", toJson q)]
  | .expired q => Json.mkObj [("kind", "expired"), ("question", toJson q)]
  | .recessed ends => Json.mkObj [("kind", "recessed"), ("ends", toJson ends)]
  | .adjourned => Json.mkObj [("kind", "adjourned")]
  | .noted text => Json.mkObj [("kind", "noted"), ("text", toJson text)]
  | .approved meeting correction => Json.mkObj [("kind", "minutesApproved"),
      ("meeting", toJson meeting), ("correction", toJson correction)]⟩

/-- A minute entry. The `amends` field is written only for an amendment of a main motion. -/
instance : ToJson (MinuteEntry wordDomain) := ⟨fun e => Json.mkObj ([
  ("meeting", toJson e.meeting), ("session", toJson e.session), ("time", toJson e.time),
  ("revision", toJson e.revision), ("eventIndex", toJson e.eventIndex),
  ("action", toJson e.action)] ++
    match e.amends with
    | some text => [("amends", toJson (α := List String) text)]
    | none => [])⟩

namespace App

/-- Human-supplied header data, separate from procedural facts. -/
structure Metadata where
  /-- Name of the assembly. -/
  organization : String
  /-- Display title for the meeting series. -/
  title : String
  /-- Optional location; absence is not filled with invented text. -/
  location : Option String := none
  /-- Optional clerk's name. -/
  clerk : Option String := none
  deriving DecidableEq, ToJson, FromJson

/-- Everything required to initialize and reproduce a word-domain assembly. -/
structure Configuration where
  /-- Frozen parliamentary rules. -/
  rules : Rules
  /-- Fixed membership roster. -/
  members : List Member
  /-- Presiding identity. -/
  chair : MemberId
  /-- Initial session calendar. -/
  calendar : Calendar
  /-- The time at which the record begins. No input is earlier. -/
  epoch : Instant
  /-- Registered committees. -/
  committees : List Committee := []
  /-- Supplied document headers. -/
  metadata : Metadata
  deriving DecidableEq, ToJson, FromJson

/-- The names of the configured members and committees. -/
def Configuration.directory (config : Configuration) : Directory :=
  ⟨config.members, config.committees⟩

/-- Validated empty journal for the supplied configuration. -/
def Configuration.start (config : Configuration) :
    Except String (Journal wordDomain config.rules) :=
  match config.rules.notInForce.find? (!·.optional) with
  | some code => .error s!"invalid configuration: the rule '{code.name}' is always in force \
      and cannot be listed in notInForce"
  | none =>
    match initializeAssembly wordDomain config.rules config.members config.chair
        config.calendar config.epoch config.committees with
    | .error error => .error s!"invalid configuration: {error.describe}"
    | .ok initial =>
      match Journal.start config.rules initial with
      | .error error => .error s!"invalid initial state: {error.describe}"
      | .ok journal => .ok journal

instance : ToJson (Retracted wordDomain) := ⟨fun step => Json.mkObj [
  ("revision", toJson step.revision), ("input", toJson step.input), ("text", toJson step.text)]⟩
instance : FromJson (Retracted wordDomain) := ⟨fun json => do
  pure ⟨← json.getObjValAs? Nat "revision", ← json.getObjValAs? (Input wordDomain) "input",
    ← json.getObjValAs? String "text"⟩⟩

/-- The only persisted source of procedural truth; no saved state or event claims are loaded. -/
structure WireJournal where
  /-- Schema and procedure-semantics revision. -/
  version : Nat := 2
  /-- Initialization and supplied metadata. -/
  config : Configuration
  /-- Accepted commands with their times, in execution order. -/
  inputs : List (Input wordDomain)
  /-- The recorded steps that were taken back. They are kept as a note and are not replayed. -/
  retracted : List (Retracted wordDomain) := []
  deriving DecidableEq

/-- A journal as a file stores it. The `retracted` field is written only when a step was taken
back. -/
instance : ToJson WireJournal := ⟨fun wire => Json.mkObj ([("version", toJson wire.version),
  ("config", toJson wire.config), ("inputs", toJson wire.inputs)] ++
    if wire.retracted.isEmpty then [] else [("retracted", toJson wire.retracted)])⟩
instance : FromJson WireJournal := ⟨fun json => do
  let retracted ← match json.getObjVal? "retracted" with
    | .ok value => fromJson? value
    | .error _ => pure []
  pure ⟨← json.getObjValAs? Nat "version", ← json.getObjValAs? Configuration "config",
    ← json.getObjValAs? (List (Input wordDomain)) "inputs", retracted⟩⟩

/-- Decode JSON with a stable, user-visible parse error. -/
def decodeJson {α : Type} [FromJson α] (text : String) : Except String α := do
  let json ← Json.parse text
  fromJson? json

/-- Canonical deterministic JSON, with a final newline. -/
def encodeJson {α : Type} [ToJson α] (value : α) : String := (toJson value).compress ++ "\n"

/-- Reconstruct all certificates from versioned input, stopping at the first input that is
rejected. -/
def WireJournal.restore (wire : WireJournal) :
    Except String (Journal wordDomain wire.config.rules) := do
  if wire.version != 2 then throw s!"unsupported journal version {wire.version}"
  let journal ← wire.config.start
  match journal.replay wire.inputs with
  | .error (index, error) => throw s!"input {index}: {error.describe}"
  | .ok result => pure { result with retracted := wire.retracted }

/-- Capture a committed journal for persistence; proofs and computed states stay out of the wire. -/
def snapshot (config : Configuration) (journal : Journal wordDomain config.rules) : WireJournal :=
  ⟨2, config, journal.history.inputs, journal.retracted⟩

end App
end Parliament

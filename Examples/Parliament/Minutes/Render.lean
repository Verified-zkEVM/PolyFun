/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.App.Codec
public import Examples.Parliament.Minutes.Correspondence

/-! # Typed presentation and canonical draft artifacts -/

@[expose] public section

namespace Parliament.App

open Lean

/-- A presentation block retains its typed procedural payload until final rendering. -/
inductive Block where
  | action (entry : MinuteEntry wordDomain)
  | unresolved (question : Question wordDomain)

/-- Lower the action sequence, followed by a separately labeled unresolved-business section. -/
def lower {rules : Rules} (journal : Journal wordDomain rules) : List Block :=
  journal.history.entries.map .action ++ (Parliament.unresolved journal).map .unresolved

/-- Recover only recorded action fields from typed presentation blocks. -/
def blockActions (blocks : List Block) : List (MinuteEntry wordDomain) :=
  blocks.filterMap fun block => match block with
    | .action entry => some entry
    | .unresolved _ => none

theorem lower_preserves_actions {rules : Rules} (journal : Journal wordDomain rules) :
    blockActions (lower journal) = journal.history.entries := by
  simp [blockActions, lower, List.filterMap_map]

/-- Escape supplied text as literal Markdown, including control characters and HTML delimiters. -/
def escapeMarkdown (text : String) : String :=
  String.ofList (text.toList.flatMap fun char =>
    if char == '\n' then ['\\', 'n']
    else if char == '\r' then ['\\', 'r']
    else if char == '\t' then ['\\', 't']
    else if char.toNat < 32 || char.toNat == 127 then ['?']
    else if "\\`*_{}[]()<>&#!|~+-.$".contains char then ['\\', char]
    else [char])

/-- A date and a time of day as a document prints them. -/
def instantText (instant : Instant) : String := s!"{instant.date.iso} {instant.clock}"

/-- Describe a bounded edit using its word coordinates and replacement wording. `supplied`
prepares the replacement wording for the document that prints it. -/
def editText (edit : WordEdit) (supplied : String → String := id) : String :=
  s!"replace {edit.count} {if edit.count == 1 then "word" else "words"} " ++
    s!"starting at {edit.start} with " ++
    (if edit.words.isEmpty then "no words" else supplied (String.intercalate " " edit.words))

/-- Describe procedural motions without exposing wire-format constructors in a document.
`supplied` prepares the text that the assembly supplied, a wording or a name, for the document
that prints it. The terminal prints such text as it is, and the Markdown minutes escape it. -/
def motionText (names : Directory) (motion : Motion wordDomain)
    (supplied : String → String := id) : String :=
  match motion with
  | .main words => supplied (String.intercalate " " words)
  | .primary target edit => s!"Amend question {target}: {editText edit supplied}"
  | .secondary target (.wording edit) =>
    s!"Amend the replacement wording in amendment {target}: {editText edit supplied}"
  | .secondary target (.narrow offset count) =>
    s!"Narrow the deletion in amendment {target}: offset {offset}, {count} words"
  | .refer committee => s!"Refer to the {supplied (names.committeeName committee)}"
  | .postpone date => s!"Postpone to {date.iso}"
  | .previousQuestion through => s!"Close debate through question {through}"
  | .table => "Lay the pending business on the table"
  | .takeFromTable target => s!"Take question {target} from the table"
  | .recess ends => s!"Recess until {instantText ends}"
  | .adjourn => "Adjourn"
  | .withdrawal target => s!"Request permission to withdraw question {target}"
  | .appeal request => s!"Appeal ruling {request}"

/-- An amendment in words of the motion that it amends: what it strikes out, inserts or adds.
An insertion is placed by the word before it, or by the first word of the motion. `supplied`
prepares the words for the document that prints them. -/
def amendmentText (text : List String) (edit : WordEdit) (supplied : String → String := id) :
    String :=
  let quoted (words : List String) : String := s!"“{supplied (" ".intercalate words)}”"
  if 0 < edit.count then
    s!"striking out {quoted ((text.drop edit.start).take edit.count)}" ++
      if edit.words.isEmpty then "" else s!" and inserting {quoted edit.words}"
  else if edit.start == text.length then s!"adding {quoted edit.words}"
  else if edit.start == 0 then s!"inserting {quoted edit.words} before {quoted (text.take 1)}"
  else s!"inserting {quoted edit.words} after {quoted ((text.drop (edit.start - 1)).take 1)}"

/-- Exact modeled main wording, or a complete readable description of a procedural motion. The
mover is named. The seconder is not. An amendment is worded by the motion that it amends when
`amends` gives that wording. -/
def questionText (names : Directory) (question : Question wordDomain)
    (amends : Option (List String) := none) : String :=
  let described := match question.motion, amends with
    | .primary target edit, some text => s!"Amend question {target} by {amendmentText text edit}"
    | motion, _ => motionText names motion
  s!"Question {question.id}, version {question.version}, " ++
    s!"moved by {names.memberName question.maker}: " ++ described

/-- Plain-language names for the interpretation categories presented to the chair. -/
def issueText : IssueKind → String
  | .admissibility => "admissibility"
  | .germaneness => "germaneness"
  | .urgency => "urgency"
  | .sameQuestion => "same question"
  | .dilatory => "dilatory use"
  | .pointOfOrder => "point of order"

/-- Plain-language meeting phases used by the terminal. -/
def phaseText : Phase → String
  | .dormant => "not opened"
  | .business => "business"
  | .voting => "counted voting"
  | .consent => "consent opportunity"
  | .recessed => "in recess"
  | .adjourned => "adjourned"

/-- Describe why a whole question series was suspended. `supplied` prepares a name for the
document that prints it. -/
def dispositionText (names : Directory) (disposition : Disposition)
    (supplied : String → String := id) : String :=
  match disposition with
  | .tabled => "laid on the table"
  | .postponed date => s!"postponed to {date.iso}"
  | .referred committee => s!"referred to the {supplied (names.committeeName committee)}"

/-- Lower the first letter, for a description that continues a sentence. -/
def lowerFirst (text : String) : String :=
  match text.toList with
  | [] => ""
  | first :: rest => String.ofList (first.toLower :: rest)

/-- A motion as the minutes cite it: the mover, the wording or a description, and the number
of the question. The seconder is not named. Text that the assembly supplied is escaped. An
amendment is worded by the motion that it amends when `amends` gives that wording. -/
def movedText (names : Directory) (question : Question wordDomain)
    (amends : Option (List String) := none) : String :=
  let maker := escapeMarkdown (names.memberName question.maker)
  let amended := if question.version == 0 then "" else ", as amended"
  let cited := s!"(question {question.id}{amended})."
  match question.motion, amends with
  | .main words, _ =>
    s!"{maker} moved “{escapeMarkdown (String.intercalate " " words)}” {cited}"
  | .appeal request, _ => s!"{maker} appealed from ruling {request} {cited}"
  | .primary target edit, some text =>
    s!"{maker} moved to amend question {target} by " ++
      s!"{amendmentText text edit escapeMarkdown} {cited}"
  | motion, _ =>
    s!"{maker} moved to {lowerFirst (motionText names motion escapeMarkdown)} {cited}"

/-- How a decision was reached. Unanimous consent and a voice vote have no numbers. -/
def basisText : DecisionMethod → String
  | .consent => "by unanimous consent"
  | .voice => "by voice vote"
  | .counted tally => s!"by counted vote ({tally.yes} yes, {tally.no} no)"

/-- The paragraph of the minutes for one recorded action, if it has one. `time` is the time of
the action as the paragraph prints it, and `amends` the wording that its question amends. Text
that the assembly supplied is escaped, so it cannot create Markdown structure. The result of an
appeal has no paragraph of its own. The paragraph for the vote on the appeal states it. -/
def actionText (names : Directory) (time : String) (amends : Option (List String) := none) :
    MinuteAction wordDomain → Option String
  | .opened caller true =>
    some (s!"The meeting was called to order at {time}, " ++
      s!"{escapeMarkdown (names.memberName caller)} presiding.")
  | .opened caller false =>
    some (s!"The meeting was called to order at {time} by " ++
      s!"{escapeMarkdown (names.memberName caller)}, in the absence of the presiding officer.")
  | .chairTaken member =>
    some s!"At {time}, {escapeMarkdown (names.memberName member)} took the chair."
  | .decided question adopted method =>
    let result := match question.motion, adopted with
      | .appeal _, true => "The decision of the chair was sustained"
      | .appeal _, false => "The decision of the chair was reversed"
      | _, true => "The motion was adopted"
      | _, false => "The motion was lost"
    some s!"At {time}: {movedText names question amends} {result} {basisText method}."
  | .notSeconded question =>
    some (s!"At {time}: {movedText names question amends} " ++
      "The motion was not seconded and was not considered.")
  | .withdrawn question =>
    some (s!"At {time}: {movedText names question amends} " ++
      "The motion was withdrawn by permission of the assembly.")
  | .ruled id issue answer =>
    let finding := match issue, answer.allowed with
      | .pointOfOrder, true => "the point of order well taken"
      | .pointOfOrder, false => "the point of order not well taken"
      | _, true => "the motion in order"
      | _, false => "the motion out of order"
    some (s!"At {time}, the chair ruled {finding} (ruling {id}, {issueText issue}). " ++
      s!"Reason: {escapeMarkdown answer.reason}")
  | .appealResolved .. => none
  | .suspended question disposition =>
    some (s!"At {time}: {movedText names question} The question was " ++
      s!"{dispositionText names disposition escapeMarkdown}.")
  | .resumed question =>
    some s!"At {time}, the assembly took up again the question: {movedText names question}"
  | .expired question =>
    some s!"At {time}, a suspended question expired: {movedText names question}"
  | .recessed ends => some s!"At {time}, the meeting recessed until {instantText ends}."
  | .adjourned => some s!"The meeting adjourned at {time}."
  | .noted text => some s!"At {time}: {escapeMarkdown text}"
  | .approved meeting correction =>
    some (s!"At {time}, the minutes of meeting {meeting} were approved" ++
      (if correction == "" then " as read." else s!" as corrected: {escapeMarkdown correction}"))

/-- A recorded breach in two lines: where it happened with the rule and its citation, and then
what can still be done about it. -/
def flagText (flag : Flag) : String :=
  s!"revision {flag.revision}, {instantText flag.time}: {flag.rule.name}: {flag.rule.title} " ++
    s!"[RONR {flag.rule.cite}]\n  {flag.rule.standing.name}: {flag.rule.remedy}"

/-- One line for a recorded step that was taken back: the revision it had, its time and the
step in words. -/
def retractedText (step : Retracted wordDomain) : String :=
  s!"revision {step.revision}, {instantText step.input.time}: {step.text}"

/-- The audit of a journal: every breach of a rule of order that it records, and every recorded
step that was taken back. The minutes contain neither. -/
def auditText {rules : Rules} (journal : Journal wordDomain rules) : String :=
  let breaches := match journal.history.flags with
    | [] => "No recorded step breaches a rule of order."
    | flags =>
      let count := if flags.length == 1 then "1 recorded breach" else
        s!"{flags.length} recorded breaches"
      s!"{count} of the rules of order:\n" ++ "\n".intercalate (flags.map flagText)
  match journal.retracted with
  | [] => breaches
  | steps =>
    let count := if steps.length == 1 then "1 recorded step was" else
      s!"{steps.length} recorded steps were"
    s!"{breaches}\n{count} taken back:\n" ++ "\n".intercalate (steps.map retractedText)

/-- The rules of order that the assembly does not apply, as a sentence for the status notice.
The text is empty when every rule is in force. -/
def notInForceText (rules : Rules) : String :=
  match RuleCode.all.filter (!rules.applies ·) with
  | [] => ""
  | off => " Not in force: " ++ ", ".intercalate (off.map (·.name)) ++ "."

/-- The minutes of one meeting: a heading with its number and date, a paragraph for each
recorded action, and a closing line if the meeting had not adjourned. An action on a later date
than the first prints its date with its time. -/
def renderMeeting (names : Directory) (approval : Option (Instant × String) := none) :
    List (MinuteEntry wordDomain) → String
  | [] => ""
  | first :: rest =>
    let entries := first :: rest
    let time (entry : MinuteEntry wordDomain) : String :=
      if entry.time.date == first.time.date then entry.time.clock else instantText entry.time
    let status := match approval with
      | none => ""
      | some (approved, correction) =>
        "These minutes were approved" ++ (if correction == "" then "" else " as corrected") ++
          s!" on {approved.date.iso}.\n\n"
    s!"## Meeting {first.meeting}, {first.time.date.iso}\n\n" ++ status ++
      String.join (entries.filterMap fun entry =>
        (actionText names (time entry) entry.amends entry.action).map (· ++ "\n\n")) ++
      (if entries.any (·.action matches .adjourned) then ""
        else "The meeting had not adjourned when this draft was made.\n\n")

/-- The head of a draft. It gives the organization, the kind of meeting, and the status of the
draft with the revision of the journal that it comes from. The place and the clerk follow when
they are given. -/
def renderHead (metadata : Metadata) (revision : Nat)
    (status : String := "Draft minutes, not approved.") : String :=
  "# " ++ escapeMarkdown metadata.organization ++ "\n\n" ++
    escapeMarkdown metadata.title ++ "\n\n" ++
    s!"{status} Source: journal revision {revision}.\n\n" ++
    (metadata.location.map (fun value => "Location: " ++ escapeMarkdown value ++ "\n\n")).getD "" ++
    (metadata.clerk.map (fun value => "Clerk: " ++ escapeMarkdown value ++ "\n\n")).getD ""

/-- The recorded actions of a journal, one list for each meeting, in order. -/
def meetingEntries {rules : Rules} (journal : Journal wordDomain rules) :
    List (List (MinuteEntry wordDomain)) :=
  journal.history.entries.splitBy (·.meeting == ·.meeting)

/-- The approval of the minutes of a meeting, if a list of recorded actions holds one. It gives
the time of the approval and the correction, which is empty when the minutes were approved as
read. -/
def approvalOf (entries : List (MinuteEntry wordDomain)) (meeting : Nat) :
    Option (Instant × String) :=
  entries.findSome? fun entry => match entry.action with
    | .approved approved correction =>
      if approved == meeting then some (entry.time, correction) else none
    | _ => none

/-- The meetings among `numbers` whose minutes a list of recorded actions approves. -/
def approvedAmong (entries : List (MinuteEntry wordDomain)) (numbers : List Nat) : List Nat :=
  numbers.filter fun meeting => (approvalOf entries meeting).isSome

/-- The section of one meeting in the minutes, with the approval of its minutes if `recorded`,
the recorded actions of the whole journal, holds one. -/
def meetingSection (names : Directory) (recorded entries : List (MinuteEntry wordDomain)) :
    String :=
  renderMeeting names ((entries.head?.map (·.meeting)).bind (approvalOf recorded)) entries

/-- The status of the minutes for the head of the document, from the recorded actions of the
whole journal. With no approval the whole document is a draft. Otherwise the status names the
meetings whose minutes are approved and those whose minutes are not. -/
def statusText (recorded : List (MinuteEntry wordDomain)) : String :=
  let numbers := (recorded.splitBy (·.meeting == ·.meeting)).filterMap (·.head?.map (·.meeting))
  let approved := approvedAmong recorded numbers
  let list (meetings : List Nat) : String := "meeting " ++ ", ".intercalate (meetings.map toString)
  if approved.isEmpty then "Draft minutes, not approved."
  else s!"Minutes. Approved: {list approved}." ++
    (match numbers.filter (!approved.contains ·) with
     | [] => ""
     | rest => s!" Not approved: {list rest}.")

/-- The minutes of one meeting: the head of the document and that meeting. The head says
whether the minutes of that meeting are approved. The result is `none` when the journal records
no action of a meeting with that number. The business that is unresolved belongs to the whole
journal, and `renderMarkdown` prints it. -/
def renderMeetingMarkdown {rules : Rules} (metadata : Metadata)
    (journal : Journal wordDomain rules) (meeting : Nat) : Option String :=
  ((meetingEntries journal).find? fun entries =>
      entries.head?.map (·.meeting) == some meeting).map fun entries =>
    let status := match approvalOf journal.history.entries meeting with
      | some (approved, _) => s!"Minutes of meeting {meeting}, approved on {approved.date.iso}."
      | none => "Draft minutes, not approved."
    renderHead metadata journal.state.revision status ++
      meetingSection journal.state.directory journal.history.entries entries

/-- The minutes of one meeting print a head and the section of one of the meetings that the
whole document prints. -/
theorem renderMeetingMarkdown_eq_some {rules : Rules} {metadata : Metadata}
    {journal : Journal wordDomain rules} {meeting : Nat} {text : String}
    (printed : renderMeetingMarkdown metadata journal meeting = some text) :
    ∃ entries ∈ meetingEntries journal, ∃ status,
      text = renderHead metadata journal.state.revision status ++
        meetingSection journal.state.directory journal.history.entries entries := by
  unfold renderMeetingMarkdown at printed
  rcases Option.map_eq_some_iff.mp printed with ⟨entries, found, rfl⟩
  exact ⟨entries, List.mem_of_find?_eq_some found, _, rfl⟩

/-- Render a draft as minutes: the head, then each meeting in order and the business that is
unresolved. -/
def renderMarkdown {rules : Rules} (metadata : Metadata) (journal : Journal wordDomain rules) :
    String :=
  let names := journal.state.directory
  let unresolved := Parliament.unresolved journal
  renderHead metadata journal.state.revision (statusText journal.history.entries) ++
    String.join ((meetingEntries journal).map
      (meetingSection names journal.history.entries)) ++
    "## Unresolved business\n\n" ++
    (if unresolved.isEmpty then "None.\n"
      else String.join (unresolved.map fun question =>
        s!"- {movedText names question (amendedWording journal.state question)}\n"))

/-- Canonical structured minutes, including typed actions and separately unresolved wording. -/
def renderJson {rules : Rules} (metadata : Metadata) (journal : Journal wordDomain rules) :
    String :=
  encodeJson (Json.mkObj ([
    ("version", toJson (2 : Nat)), ("status", "draft-unapproved"),
    ("metadata", toJson metadata),
    ("members", toJson journal.state.members), ("committees", toJson journal.state.committees),
    ("sourceRevision", toJson journal.state.revision),
    ("currentMeeting", toJson journal.state.calendar.meeting),
    ("adjourned", toJson (journal.state.phase == .adjourned)),
    ("entries", toJson (blockActions (lower journal))),
    ("unresolved", toJson (Parliament.unresolved journal))] ++
    (match journal.state.approvedMinutes with
     | [] => []
     | approved => [("approvedMinutes", toJson approved)])))

-- The certificate uniquely fixes both fields, so constructor injectivity adds no useful rule.
set_option genInjectivity false in
/-- Both exact payloads, indexed by the certified history from which they were derived. -/
structure Artifacts {rules : Rules} (metadata : Metadata) (journal : Journal wordDomain rules) where
  /-- Human-readable draft payload. -/
  markdown : String
  /-- Structured draft payload. -/
  json : String
  /-- Both payloads are exactly the canonical renderings of the same certified journal. -/
  faithful : markdown = renderMarkdown metadata journal ∧ json = renderJson metadata journal

/-- Construct the only payloads the application may request for minutes publication. -/
def artifacts {rules : Rules} (metadata : Metadata) (journal : Journal wordDomain rules) :
    Artifacts metadata journal := ⟨_, _, rfl, rfl⟩

/-- Revalidate observed file contents against the reconstructed journal, yielding exact
equalities. -/
def verifyArtifacts {rules : Rules} (metadata : Metadata) (journal : Journal wordDomain rules)
    (markdown json : String) : Except String (Artifacts metadata journal) :=
  if h : markdown = renderMarkdown metadata journal ∧ json = renderJson metadata journal then
    .ok ⟨markdown, json, h⟩
  else .error "export does not match the canonical draft for this journal revision"

theorem artifacts_fields {rules : Rules} (metadata : Metadata) (journal : Journal wordDomain rules)
    (output : Artifacts metadata journal) :
    output.markdown = (artifacts metadata journal).markdown ∧
      output.json = (artifacts metadata journal).json := output.faithful

/-- Replaying identical source inputs gives byte-for-byte identical requested output strings. -/
theorem artifacts_reconstruction {rules : Rules} (metadata : Metadata)
    (first second : Journal wordDomain rules) (initial : first.initial = second.initial)
    (inputs : first.history.inputs = second.history.inputs) :
    renderMarkdown metadata first = renderMarkdown metadata second ∧
      renderJson metadata first = renderJson metadata second := by
  rcases first with ⟨initial₁, valid₁, state₁, history₁⟩
  rcases second with ⟨initial₂, valid₂, state₂, history₂⟩
  dsimp at initial inputs ⊢
  subst initial₂
  have states : state₁ = state₂ :=
    (replay_deterministic history₁.replays (by rw [inputs]; exact history₂.replays)).1
  subst state₂
  have entries := History.entries_determined history₁ history₂ inputs
  constructor
  · unfold renderMarkdown meetingEntries
    dsimp only
    rw [entries]
    rfl
  · simp only [renderJson, lower_preserves_actions, entries, unresolved]

end Parliament.App

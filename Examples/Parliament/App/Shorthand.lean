/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Model

/-!
# A shorthand for commands

A secretary enters one line for each thing that happens: `move ben fund the library`,
`second cleo`, `state`, `put`, `carried`. A line is a verb and its parameters. It names a
member by a word of the member's name, and it leaves out the chair, who is the actor of every
command that only the chair enters.

`verbs` is the table of the shorthand. One row gives a verb its parameters, a summary and its
reading. `read` and `help` are both computed from the table, so the help text names exactly
the verbs that are read. `write` is the inverse of `read` on the commands that the shorthand
covers.

A line is one command, except that a verb whose parameters are `several` members enters one
command for each: `here ada ben cleo`. The journal stores the commands, so a journal does not
depend on the shorthand or on the names.

## Main definitions

* `Shorthand.Verb`, `Shorthand.verbs`: the table.
* `Shorthand.read`: the commands that a line enters in a state.
* `Shorthand.write`: a line that enters a command in a state, when the shorthand has one.
  A command whose actor stands in for the chair is written with `as MEMBER`.
* `Shorthand.help`: one line of help for each verb.
-/

@[expose] public section

namespace Parliament.Shorthand

/-- The words of a line. -/
def words (line : String) : List String :=
  (line.splitOn " ").filter (· != "")

/-- The entry that a word names. A word names an entry when it is a word of the entry's name,
or else when it begins a word of the name. Case is ignored. The word must name exactly one
entry. -/
def resolve {α : Type} (what : String) (entries : List α) (name : α → String) (word : String) :
    Except String α :=
  let key := word.toLower
  let among (accepts : String → Bool) : List α :=
    entries.filter fun entry => ((name entry).toLower.splitOn " ").any accepts
  match among (· == key) with
  | [entry] => pure entry
  | _ =>
    match among (·.startsWith key) with
    | [entry] => pure entry
    | [] => throw s!"no {what} is named '{word}'"
    | several =>
      throw s!"'{word}' names more than one {what}: {", ".intercalate (several.map name)}"

/-- The member that a word names: a number, or a word of the member's name. -/
def member (directory : Directory) (word : String) : Except String MemberId :=
  match word.toNat? with
  | some number => pure ⟨number⟩
  | none => (·.id) <$> resolve "member" directory.members (·.name) word

/-- The committee that a word names: a number, or a word of the committee's name. -/
def committee (directory : Directory) (word : String) : Except String CommitteeId :=
  match word.toNat? with
  | some number => pure ⟨number⟩
  | none => (·.id) <$> resolve "committee" directory.committees (·.name) word

/-- A number, with the name of the parameter for the error. -/
def number (what word : String) : Except String Nat :=
  match word.toNat? with
  | some value => pure value
  | none => throw s!"expected {what} as a number, got '{word}'"

/-- The word that the shorthand writes for a member: the first word of the name in lower case
when it names that member, and otherwise the member's number. -/
def memberWord (directory : Directory) (id : MemberId) : String :=
  let named := directory.members.find? (·.id == id)
  let first := (named.map fun entry => (entry.name.toLower.splitOn " ").headD "").getD ""
  match member directory first with
  | .ok found => if found == id && first.toNat?.isNone then first else toString id
  | .error _ => toString id

/-- The word that the shorthand writes for a committee. -/
def committeeWord (directory : Directory) (id : CommitteeId) : String :=
  let named := directory.committees.find? (·.id == id)
  let first := (named.map fun entry => (entry.name.toLower.splitOn " ").headD "").getD ""
  match committee directory first with
  | .ok found => if found == id && first.toNat?.isNone then first else toString id
  | .error _ => toString id

/-- The words that the shorthand writes and reads for the remedies of a point of order. -/
def remedies : List (String × Remedy) :=
  [("none", .none), ("floor", .releaseFloor), ("proposal", .discardProposal),
    ("poll", .cancelPoll), ("debate", .reopenDebate)]

/-- A reading of the parameters of a verb in a state. -/
abbrev Reading := AssemblyState wordDomain → List String → Except String (Command wordDomain)

/-- One verb of the shorthand. -/
structure Verb where
  /-- The first word of the line. -/
  name : String
  /-- The parameters, as the help prints them. -/
  parameters : String := ""
  /-- What the line records. -/
  summary : String
  /-- The command that the parameters enter in a state. -/
  reading : Reading

/-- The parameters of a verb that takes one member and may be given several. A line with
several members enters one command for each, in order. -/
def several : String := "MEMBER..."

/-- Whether a line of the verb may give several members. -/
def Verb.each (verb : Verb) : Bool := verb.parameters == several

/-- A verb with no parameters, which the chair enters. -/
def byChair (make : MemberId → Command wordDomain) : Reading
  | s, [] => pure (make s.chair)
  | _, _ => throw "this line takes no parameters"

/-- A verb whose one parameter is the member who acts. -/
def byMember (make : MemberId → Command wordDomain) : Reading
  | s, [word] => make <$> member s.directory word
  | _, _ => throw "this line takes one member"

/-- A verb that makes a motion: the mover, and then the parameters of the motion. -/
def byMover (rest : AssemblyState wordDomain → List String → Except String (Motion wordDomain)) :
    Reading
  | s, word :: parameters => do
    let mover ← member s.directory word
    pure (.propose mover (← rest s parameters))
  | _, [] => throw "this line needs the member who makes the motion"

/-- The main motion that an amendment by phrase changes, with its wording: the main motion that
is pending, or the one that was made and awaits the chair's statement. -/
def amendable (s : AssemblyState wordDomain) : Except String (QuestionId × List String) :=
  let main (question : Question wordDomain) : Option (QuestionId × List String) :=
    match question.motion with
    | .main text => some (question.id, text)
    | _ => none
  match (s.pending ++ s.proposal.toList).findSome? main with
  | some found => pure found
  | none => throw "no main motion is pending"

/-- The place of a phrase in a wording: the index of its first word. The phrase must occur
exactly once, so that the amendment names one place. -/
def locate (text phrase : List String) : Except String Nat :=
  let said := " ".intercalate phrase
  let places := (List.range (text.length + 1 - phrase.length)).filter fun start =>
    (text.drop start).take phrase.length == phrase
  match phrase, places with
  | [], _ => throw "an amendment needs the words of the motion that it names"
  | _, [start] => pure start
  | _, [] => throw s!"the motion does not contain '{said}'"
  | _, _ => throw s!"'{said}' occurs more than once in the motion. Enter the amendment with \
      `amend` and the numbers of the words"

/-- A verb that amends the pending main motion at a place that its words name. `place` reads
the words after the mover against the wording of the motion. -/
def byPhrase (place : List String → List String → Except String WordEdit) : Reading :=
  byMover fun s parameters => do
    let (target, text) ← amendable s
    pure (.primary target (← place text parameters))

/-- The shorthand, one row for each verb. -/
def verbs : List Verb := [
  ⟨"here", several, "each member is present",
    fun | s, [word] => (.attendance s.chair · true) <$> member s.directory word
        | _, _ => throw "this line needs a member"⟩,
  ⟨"gone", several, "each member has left",
    fun | s, [word] => (.attendance s.chair · false) <$> member s.directory word
        | _, _ => throw "this line needs a member"⟩,
  ⟨"open", "[MEMBER]",
    "the chair, or the member in the chair's absence, calls the meeting to order",
    fun | s, [] => pure (.openMeeting s.chair)
        | s, [word] => .openMeeting <$> member s.directory word
        | _, _ => throw "this line takes at most one member"⟩,
  ⟨"next", "", "the chair passes to the next class of business", byChair .advanceBusiness⟩,
  ⟨"chair", "MEMBER", "the member takes the chair",
    fun | s, [word] => do
          let taker ← member s.directory word
          pure (.preside (if s.chairEmpty then taker else s.chair) taker)
        | _, _ => throw "this line takes one member"⟩,
  ⟨"floor", "MEMBER", "the member seeks the floor", byMember .requestFloor⟩,
  ⟨"recognize", "MEMBER", "the chair recognizes the member",
    fun | s, [word] => .recognize s.chair <$> member s.directory word
        | _, _ => throw "this line takes one member"⟩,
  ⟨"speak", "MEMBER", "the member speaks in debate", byMember .speak⟩,
  ⟨"yield", "MEMBER", "the member yields the floor", byMember .yieldFloor⟩,
  ⟨"move", "MEMBER WORDS", "a main motion with this wording",
    byMover fun | _, [] => throw "a main motion needs its wording"
                | _, text => pure (.main text)⟩,
  ⟨"amend", "MEMBER QUESTION START COUNT [WORDS]",
    "replace COUNT words of the question, from word START, by WORDS",
    byMover fun
      | _, target :: start :: count :: text => do
        pure (.primary ⟨← number "the question" target⟩
          ⟨← number "the first word" start, ← number "the count of words" count, text⟩)
      | _, _ => throw "an amendment needs a question, a first word and a count of words"⟩,
  ⟨"strike", "MEMBER PHRASE [insert WORDS]",
    "amend the main motion: strike out PHRASE, and insert WORDS in its place if they are given",
    byPhrase fun text parameters => do
      let struck := parameters.takeWhile (· != "insert")
      let inserted := (parameters.dropWhile (· != "insert")).drop 1
      if parameters.contains "insert" && inserted.isEmpty then
        throw "say which words to insert"
      pure ⟨← locate text struck, struck.length, inserted⟩⟩,
  ⟨"insert", "MEMBER WORDS after|before PHRASE",
    "amend the main motion: insert WORDS after or before PHRASE",
    byPhrase fun text parameters => do
      let side (word : String) : Bool := word == "after" || word == "before"
      let inserted := parameters.takeWhile (!side ·)
      if inserted.isEmpty then throw "say which words to insert"
      match parameters.dropWhile (!side ·) with
      | "after" :: anchor => pure ⟨(← locate text anchor) + anchor.length, 0, inserted⟩
      | "before" :: anchor => pure ⟨← locate text anchor, 0, inserted⟩
      | _ => throw "say where to insert: after or before words of the motion"⟩,
  ⟨"add", "MEMBER WORDS", "amend the main motion: add WORDS at its end",
    byPhrase fun
      | _, [] => throw "say which words to add"
      | text, added => pure ⟨text.length, 0, added⟩⟩,
  ⟨"refer", "MEMBER COMMITTEE", "refer the pending question to the committee",
    byMover fun | s, [word] => .refer <$> committee s.directory word
                | _, _ => throw "a referral needs one committee"⟩,
  ⟨"postpone", "MEMBER DATE", "postpone the pending question to the date",
    byMover fun
      | _, [word] =>
        match Date.ofIso? word with
        | some date => pure (.postpone date)
        | none => throw s!"expected a date as YYYY-MM-DD, got '{word}'"
      | _, _ => throw "a postponement needs one date"⟩,
  ⟨"previous", "MEMBER QUESTION", "close debate on the pending questions down to this one",
    byMover fun | _, [word] => (.previousQuestion ⟨·⟩) <$> number "the question" word
                | _, _ => throw "the previous question needs one question"⟩,
  ⟨"table", "MEMBER", "lay the pending question on the table",
    byMover fun | _, [] => pure .table
                | _, _ => throw "this motion takes no parameters"⟩,
  ⟨"take", "MEMBER QUESTION", "take the question from the table",
    byMover fun | _, [word] => (.takeFromTable ⟨·⟩) <$> number "the question" word
                | _, _ => throw "this motion needs one question"⟩,
  ⟨"recess", "MEMBER TIME", "recess until the time",
    byMover fun
      | _, [word] =>
        match Instant.ofIso? word with
        | some time => pure (.recess time)
        | none => throw s!"expected a time as YYYY-MM-DDTHH:MM, got '{word}'"
      | _, _ => throw "a recess needs the time at which it ends"⟩,
  ⟨"adjourn", "MEMBER", "adjourn the meeting",
    byMover fun | _, [] => pure .adjourn
                | _, _ => throw "this motion takes no parameters"⟩,
  ⟨"retract", "MEMBER QUESTION", "ask leave to withdraw a motion that has been stated",
    byMover fun | _, [word] => (.withdrawal ⟨·⟩) <$> number "the question" word
                | _, _ => throw "this motion needs one question"⟩,
  ⟨"appeal", "MEMBER", "appeal from the ruling that the chair has just made",
    byMover fun
      | s, [] =>
        match s.ruling with
        | some ruling => pure (.appeal ruling.request.id)
        | none => throw "the chair has made no ruling from which to appeal"
      | _, _ => throw "this motion takes no parameters"⟩,
  ⟨"second", "MEMBER", "the member seconds the motion", byMember .second⟩,
  ⟨"state", "", "the chair states the question", byChair .stateQuestion⟩,
  ⟨"unseconded", "", "the motion is not considered for lack of a second", byChair .lackSecond⟩,
  ⟨"withdraw", "MEMBER", "the mover withdraws a motion that has not been stated, or yields",
    byMember .withdraw⟩,
  ⟨"point", "MEMBER REMEDY REASON",
    "a point of order, with the remedy sought: none, floor, proposal, poll or debate",
    fun | s, word :: remedy :: reason => do
          let raiser ← member s.directory word
          match remedies.lookup remedy with
          | some sought => pure (.pointOfOrder raiser (" ".intercalate reason) sought)
          | none => throw s!"expected none, floor, proposal, poll or debate, got '{remedy}'"
        | _, _ => throw "a point of order needs a member and a remedy"⟩,
  ⟨"rule", "yes|no REASON", "the chair rules on the open request",
    fun | s, answer :: reason => do
          let some request := s.judgment | throw "no request awaits a ruling"
          let allowed ← match answer with
            | "yes" => pure true
            | "no" => pure false
            | _ => throw s!"expected yes or no, got '{answer}'"
          pure (.answerJudgment s.chair request.id request.revision
            ⟨allowed, " ".intercalate reason⟩)
        | _, [] => throw "a ruling needs yes or no"⟩,
  ⟨"proceed", "", "the time for an appeal from the ruling has passed",
    byChair .continueAfterRuling⟩,
  ⟨"put", "", "the chair puts the question to a vote", byChair .openVote⟩,
  ⟨"yes", several, "each member votes in the affirmative", byMember (.vote · .yes)⟩,
  ⟨"no", several, "each member votes in the negative", byMember (.vote · .no)⟩,
  ⟨"abstain", several, "each member abstains", byMember (.vote · .abstain)⟩,
  ⟨"result", "", "the chair announces the result of the recorded votes", byChair .announce⟩,
  ⟨"carried", "", "the chair declares that the affirmative has it", byChair (.declare · true)⟩,
  ⟨"lost", "", "the chair declares that the negative has it", byChair (.declare · false)⟩,
  ⟨"count", "YES NO", "the chair announces a counted vote",
    fun | s, [yes, no] => do
          pure (.count s.chair ⟨← number "the affirmative" yes, ← number "the negative" no⟩)
        | _, _ => throw "a count needs the affirmative and the negative"⟩,
  ⟨"consent", "", "the chair asks for unanimous consent", byChair .seekConsent⟩,
  ⟨"object", "MEMBER", "the member objects to unanimous consent", byMember .object⟩,
  ⟨"agreed", "", "no member objected, and the question is adopted", byChair .closeConsent⟩,
  ⟨"report", "COMMITTEE QUESTION", "the committee reports the question back",
    fun | s, [word, question] => do
          pure (.report s.chair (← committee s.directory word)
            ⟨← number "the question" question⟩)
        | _, _ => throw "a report needs a committee and a question"⟩,
  ⟨"resume", "QUESTION", "the chair takes up a postponed question that is due",
    fun | s, [word] => (.resumeDue s.chair ⟨·⟩) <$> number "the question" word
        | _, _ => throw "this line takes one question"⟩,
  ⟨"reconvene", "", "the chair calls the meeting back to order after a recess",
    byChair .resumeRecess⟩,
  ⟨"adjourned", "", "the chair declares the meeting adjourned, with no business pending",
    byChair .declareAdjourned⟩,
  ⟨"convene", "[DATE]",
    "after adjournment, the next regular meeting convenes, and DATE is the regular meeting \
      after it. With no date, an adjourned meeting of the same session convenes",
    fun | s, [] => pure (.nextMeeting s.chair
            { s.calendar with meeting := s.calendar.meeting + 1 } false)
        | s, [word] =>
          match Date.ofIso? word with
          | some date => pure (.nextMeeting s.chair
              { s.calendar with
                meeting := s.calendar.meeting + 1, session := s.calendar.session + 1,
                nextRegular := date } true)
          | none => throw s!"expected a date as YYYY-MM-DD, got '{word}'"
        | _, _ => throw "this line takes at most one date"⟩,
  ⟨"approve", "MEETING [WORDS]",
    "the chair declares the minutes of an earlier meeting approved, as read or with the \
      correction that WORDS gives",
    fun | _, [] => throw "this line takes the number of a meeting"
        | s, word :: correction =>
          (.approveMinutes s.chair · (" ".intercalate correction)) <$>
            number "the meeting" word⟩,
  ⟨"note", "WORDS", "a note for the minutes, such as the fact that a report was given",
    fun | _, [] => throw "a note needs its text"
        | _, text => pure (.note (" ".intercalate text))⟩]

/-- The verb with this name. -/
def verb? (name : String) : Option Verb := verbs.find? (·.name == name)

/-- The commands that a line enters in a state, in order. A line may begin with `as MEMBER`.
That member then acts wherever the rest of the line would name the chair. -/
def read (s : AssemblyState wordDomain) (line : String) :
    Except String (List (Command wordDomain)) :=
  match words line with
  | [] => throw "an empty line enters nothing"
  | "as" :: word :: rest => do
    let stand ← member s.directory word
    entered { s with chair := stand } rest
  | rest => entered s rest
where
  /-- The commands that a verb and its parameters enter. -/
  entered (s : AssemblyState wordDomain) :
      List String → Except String (List (Command wordDomain))
    | [] => throw "a line needs a verb"
    | name :: parameters =>
      match verb? name with
      | some verb =>
        let commands := if verb.each && parameters.length > 1 then
            parameters.mapM fun word => verb.reading s [word]
          else List.singleton <$> verb.reading s parameters
        commands.mapError fun error =>
          s!"{error}. Usage: {" ".intercalate ([verb.name, verb.parameters].filter (· != ""))}"
      | none => throw s!"'{name}' is not a verb of the shorthand; enter help to list them"

/-- One line of help for each verb, in the order of the table, and one for `as`. -/
def help : String :=
  "\n".intercalate ((verbs.map fun verb =>
    s!"  {" ".intercalate ([verb.name, verb.parameters].filter (· != ""))}: {verb.summary}") ++
    ["  as MEMBER LINE: the member acts where the line would name the chair"])

/-- Free text that the shorthand writes and reads back: words with one space between them. -/
def spaced (text : String) : Bool := " ".intercalate (words text) == text

/-- An amendment as a line that names its place by words of the motion: `strike`, `insert` or
`add`. An insertion is placed after the words before it, or before the words after it, with as
few words as name one place. There is such a line when it reads back as the same amendment. -/
def phrased (s : AssemblyState wordDomain) (actor : MemberId) (target : QuestionId)
    (edit : WordEdit) : Option String := do
  let (id, text) ← (amendable s).toOption
  guard (id == target)
  let mover := memberWord s.directory actor
  let inserted := " ".intercalate edit.words
  let phrase (start count : Nat) : String := " ".intercalate ((text.drop start).take count)
  let candidates : List String :=
    if 0 < edit.count then
      [s!"strike {mover} {phrase edit.start edit.count}" ++
        if edit.words.isEmpty then "" else s!" insert {inserted}"]
    else if edit.start == text.length then [s!"add {mover} {inserted}"]
    else
      ((List.range edit.start).map fun less =>
        s!"insert {mover} {inserted} after {phrase (edit.start - less - 1) (less + 1)}") ++
      ((List.range (text.length - edit.start)).map fun more =>
        s!"insert {mover} {inserted} before {phrase edit.start (more + 1)}")
  candidates.find? fun candidate =>
    match read s candidate with
    | .ok [command] => command == .propose actor (.primary target edit)
    | _ => false

/-- A line with no `as` that enters the command in this state, when there is one. The chair is
the actor of each line that names no actor. -/
def line (s : AssemblyState wordDomain) : Command wordDomain → Option String
  | .attendance actor attending present =>
    if actor == s.chair then
      some s!"{if present then "here" else "gone"} {memberWord s.directory attending}"
    else none
  | .openMeeting actor =>
    some (if actor == s.chair then "open" else s!"open {memberWord s.directory actor}")
  | .advanceBusiness actor => chair actor "next"
  | .preside actor taker =>
    if actor == (if s.chairEmpty then taker else s.chair) then
      some s!"chair {memberWord s.directory taker}"
    else none
  | .requestFloor actor => some s!"floor {memberWord s.directory actor}"
  | .recognize actor recognized =>
    chair actor s!"recognize {memberWord s.directory recognized}"
  | .speak actor => some s!"speak {memberWord s.directory actor}"
  | .yieldFloor actor => some s!"yield {memberWord s.directory actor}"
  | .propose actor proposed =>
    let mover := memberWord s.directory actor
    match proposed with
    | .main text =>
      if !text.isEmpty && text.all (fun word => words word == [word]) then
        some s!"move {mover} {" ".intercalate text}"
      else none
    | .primary target edit =>
      if edit.words.all (fun word => words word == [word]) then
        let numbered := " ".intercalate
          (["amend", mover, toString target, toString edit.start, toString edit.count] ++
            edit.words)
        some ((phrased s actor target edit).getD numbered)
      else none
    | .secondary .. => none
    | .refer referred => some s!"refer {mover} {committeeWord s.directory referred}"
    | .postpone date => some s!"postpone {mover} {date.iso}"
    | .previousQuestion through => some s!"previous {mover} {through}"
    | .table => some s!"table {mover}"
    | .takeFromTable target => some s!"take {mover} {target}"
    | .recess ends => some s!"recess {mover} {ends.iso}"
    | .adjourn => some s!"adjourn {mover}"
    | .withdrawal target => some s!"retract {mover} {target}"
    | .appeal request =>
      if s.ruling.any (·.request.id == request) then some s!"appeal {mover}" else none
  | .second actor => some s!"second {memberWord s.directory actor}"
  | .stateQuestion actor => chair actor "state"
  | .lackSecond actor => chair actor "unseconded"
  | .withdraw actor => some s!"withdraw {memberWord s.directory actor}"
  | .pointOfOrder actor reason remedy =>
    match remedies.find? (·.2 == remedy) with
    | some (word, _) =>
      if spaced reason then
        some (" ".intercalate (["point", memberWord s.directory actor, word] ++ words reason))
      else none
    | none => none
  | .answerJudgment actor request revision answer =>
    if actor == s.chair && spaced answer.reason &&
        s.judgment.any (fun asked => asked.id == request && asked.revision == revision) then
      some (" ".intercalate
        (["rule", if answer.allowed then "yes" else "no"] ++ words answer.reason))
    else none
  | .continueAfterRuling actor => chair actor "proceed"
  | .openVote actor => chair actor "put"
  | .vote actor choice =>
    let word := match choice with
      | .yes => "yes"
      | .no => "no"
      | .abstain => "abstain"
    some s!"{word} {memberWord s.directory actor}"
  | .announce actor => chair actor "result"
  | .declare actor adopted => chair actor (if adopted then "carried" else "lost")
  | .count actor tally => chair actor s!"count {tally.yes} {tally.no}"
  | .seekConsent actor => chair actor "consent"
  | .object actor => some s!"object {memberWord s.directory actor}"
  | .closeConsent actor => chair actor "agreed"
  | .report actor reporting question =>
    chair actor s!"report {committeeWord s.directory reporting} {question}"
  | .resumeDue actor question => chair actor s!"resume {question}"
  | .resumeRecess actor => chair actor "reconvene"
  | .declareAdjourned actor => chair actor "adjourned"
  | .approveMinutes actor meeting correction =>
    if correction == "" then chair actor s!"approve {meeting}"
    else if spaced correction then chair actor s!"approve {meeting} {correction}" else none
  | .note text => if spaced text && text != "" then some s!"note {text}" else none
  | .nextMeeting actor calendar newSession =>
    let next := { s.calendar with meeting := s.calendar.meeting + 1 }
    if newSession then
      chair actor s!"convene {calendar.nextRegular.iso}" |>.filter fun _ =>
        calendar == { next with
          session := s.calendar.session + 1, nextRegular := calendar.nextRegular }
    else (chair actor "convene").filter fun _ => calendar == next
  | .unsupported _ => none
where
  /-- A line that the chair enters. -/
  chair (actor : MemberId) (text : String) : Option String :=
    if actor == s.chair then some text else none

/-- The member who acts in a command. -/
def actor : Command wordDomain → Option MemberId
  | .openMeeting a | .advanceBusiness a | .attendance a .. | .preside a _ | .requestFloor a |
    .recognize a _ | .speak a | .yieldFloor a | .propose a _ | .second a | .stateQuestion a |
    .lackSecond a | .withdraw a | .pointOfOrder a .. | .answerJudgment a .. |
    .continueAfterRuling a | .openVote a | .vote a _ | .announce a | .declare a _ | .count a _ |
    .seekConsent a | .object a | .closeConsent a | .report a .. | .resumeDue a _ |
    .resumeRecess a | .declareAdjourned a | .nextMeeting a .. | .approveMinutes a .. => some a
  | .note _ | .unsupported _ => none

/-- A line that enters the command in this state, when the shorthand has one. A command whose
actor stands in for the chair is written with `as`. -/
def write (s : AssemblyState wordDomain) (command : Command wordDomain) : Option String :=
  match line s command with
  | some text => some text
  | none => do
    let stand ← actor command
    let text ← line { s with chair := stand } command
    pure s!"as {memberWord s.directory stand} {text}"

end Parliament.Shorthand

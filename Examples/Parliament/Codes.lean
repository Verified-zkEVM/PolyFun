/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

/-!
# Rule codes, impossibilities and rejections

A command can fail for two different reasons, and this module names both.

A `RuleCode` is a rule of order from *Robert's Rules of Order Newly Revised* (12th ed.), cited as
RONR. A meeting can breach such a rule and go on: a motion is sometimes stated without a second,
and the act still took place. Each code has a stable name, a one-line statement and a citation.

An `Impossible` reason says that the command describes no act in the current state, for example
an amendment to a question that is not pending. Nothing can be recorded for such a command.

A `Rejection` is either of the two.

## Main definitions

* `Parliament.Cite`: a section and a paragraph range of RONR.
* `Parliament.RuleCode`: the rules of order that the modeled procedures check.
* `Parliament.Impossible`: the reasons a command describes no act.
* `Parliament.Rejection`: a breached rule or an impossibility, with `Rejection.describe`.
-/

@[expose] public section

namespace Parliament

/-- A place in RONR (12th ed.): a section and a range of its paragraphs. -/
structure Cite where
  /-- The section number. -/
  sec : Nat
  /-- The first paragraph cited. -/
  first : Nat
  /-- The last paragraph cited. -/
  last : Nat := first
  deriving DecidableEq, Repr

instance : ToString Cite where
  toString cite :=
    if cite.first == cite.last then s!"{cite.sec}:{cite.first}"
    else s!"{cite.sec}:{cite.first}-{cite.last}"

/-- A rule of order that a meeting can observe or breach. A rule program checks one with
`RuleProgram.rule`, and the reading of the program decides what a breach does. -/
inductive RuleCode where
  | presidingOfficer | chairSuccession | chairDebated | memberPresent | quorum
  | floorRequired | floorOccupied | chairImpartial | secondRequired | orderOfBusiness
  | precedence | undebatable | debateClosed | speechLimit | rightToDebate | chairVote
  | voterEligible | postponeLimit | postponedNotDue | furtherBusiness
  deriving DecidableEq, Repr

namespace RuleCode

/-- Every rule code, in the order of declaration. -/
def all : List RuleCode :=
  [presidingOfficer, chairSuccession, chairDebated, memberPresent, quorum, floorRequired,
    floorOccupied, chairImpartial, secondRequired, orderOfBusiness, precedence, undebatable,
    debateClosed, speechLimit, rightToDebate, chairVote, voterEligible, postponeLimit,
    postponedNotDue, furtherBusiness]

/-- The stable name of a rule, used in configuration, messages and audits. -/
def name : RuleCode → String
  | presidingOfficer => "presiding-officer"
  | chairSuccession => "chair-succession"
  | chairDebated => "chair-debated"
  | memberPresent => "member-present"
  | quorum => "quorum"
  | floorRequired => "floor-required"
  | floorOccupied => "floor-occupied"
  | chairImpartial => "chair-impartial"
  | secondRequired => "second-required"
  | orderOfBusiness => "order-of-business"
  | precedence => "precedence"
  | undebatable => "undebatable"
  | debateClosed => "debate-closed"
  | speechLimit => "speech-limit"
  | rightToDebate => "right-to-debate"
  | chairVote => "chair-vote"
  | voterEligible => "voter-eligible"
  | postponeLimit => "postpone-limit"
  | postponedNotDue => "postponed-not-due"
  | furtherBusiness => "further-business"

/-- The rule in one line, in this model's own words. -/
def title : RuleCode → String
  | presidingOfficer => "only the presiding officer does this"
  | chairSuccession =>
    "the chair passes from its occupant, to the regular presiding officer, or by the assembly \
      when its occupant is absent"
  | chairDebated =>
    "a member who has spoken on a pending question does not take the chair until it is \
      disposed of"
  | memberPresent => "only a member recorded as present takes part"
  | quorum => "business needs a quorum"
  | floorRequired => "a member needs the floor to speak or to make a motion"
  | floorOccupied => "a member who has the floor is not interrupted"
  | chairImpartial => "the presiding officer does not debate or make motions while presiding"
  | secondRequired => "a motion needs a second before the chair states it"
  | orderOfBusiness => "business comes up in its class, and business that is due comes first"
  | precedence => "a motion must outrank the immediately pending question"
  | undebatable => "the immediately pending question is not debatable"
  | debateClosed =>
    "the previous question, once ordered, stops debate, amendment and lower-ranking motions"
  | speechLimit => "a member has a limited number of speeches on a question each day"
  | rightToDebate => "the question is not put while a member entitled to debate seeks the floor"
  | chairVote => "the presiding officer votes only when the vote changes the result"
  | voterEligible => "only voting members who are present vote"
  | postponeLimit => "a question is postponed no later than the next regular session"
  | postponedNotDue => "a postponed question is not taken up before its time"
  | furtherBusiness =>
    "the chair declares the meeting adjourned without a motion only when no business is \
      pending and no member seeks the floor"

/-- The paragraphs of RONR (12th ed.) on which the rule rests. `Docs/coverage.md` says where the
modeled rule differs from them. -/
def cite : RuleCode → Cite
  | presidingOfficer => ⟨47, 7, 7⟩
  | chairSuccession => ⟨47, 11, 11⟩
  | chairDebated => ⟨43, 29, 29⟩
  | memberPresent => ⟨1, 4, 4⟩
  | quorum => ⟨40, 6, 6⟩
  | floorRequired => ⟨42, 2, 2⟩
  | floorOccupied => ⟨42, 18, 18⟩
  | chairImpartial => ⟨43, 29, 29⟩
  | secondRequired => ⟨4, 9, 14⟩
  | orderOfBusiness => ⟨41, 5, 5⟩
  | precedence => ⟨5, 8, 13⟩
  | undebatable => ⟨43, 35, 40⟩
  | debateClosed => ⟨16, 2, 2⟩
  | speechLimit => ⟨43, 12, 12⟩
  | rightToDebate => ⟨4, 32, 32⟩
  | chairVote => ⟨44, 12, 12⟩
  | voterEligible => ⟨45, 56, 56⟩
  | postponeLimit => ⟨14, 6, 6⟩
  | postponedNotDue => ⟨14, 13, 13⟩
  | furtherBusiness => ⟨21, 15, 15⟩

/-- Look a rule up by its stable name. -/
def ofName? (name : String) : Option RuleCode := all.find? (·.name == name)

/-- Whether an assembly may take the rule out of force by its own rules. RONR relaxes the second,
the limit on speeches, and the chair's abstention from debate and from voting for a small board
(49:21). A record that does not track recognition also leaves out the three rules about the
floor. Every other rule is always in force. -/
def optional : RuleCode → Bool
  | secondRequired | speechLimit | chairImpartial | chairVote
  | floorRequired | floorOccupied | rightToDebate => true
  | _ => false

end RuleCode

/-- What can still be done about a recorded breach of a rule. RONR requires a point of order at
the time of the breach (23:5), and excepts breaches that continue (23:6). The classes are this
model's reading of those paragraphs. -/
inductive Standing where
  /-- The breach stopped mattering when the business went on. -/
  | cured
  /-- A point of order had to be raised at the time. -/
  | waived
  /-- The breach continues, and a point of order can still be raised. -/
  | continuing
  deriving DecidableEq, Repr

/-- The class in one word, as the audit prints it. -/
def Standing.name : Standing → String
  | .cured => "cured"
  | .waived => "waived"
  | .continuing => "continuing"

namespace RuleCode

/-- What can still be done about a recorded breach of the rule. The lack of a second stops
mattering once debate begins (4:13). Business without a quorum is void (40:6), and a vote by a
person who may not vote breaches a fundamental principle (45:56). Both continue. A breach of any
other rule had to be raised at the time. -/
def standing : RuleCode → Standing
  | secondRequired => .cured
  | quorum | voterEligible => .continuing
  | _ => .waived

/-- The standing of a breach of the rule in one line, with the paragraphs of RONR that it rests
on. -/
def remedy : RuleCode → String
  | secondRequired =>
    "the lack of a second stops mattering once debate begins or a vote is taken [RONR 4:13]"
  | quorum =>
    "the action is void unless the assembly ratifies it, and a point of order can still be \
      raised on clear proof that no quorum was present [RONR 40:6, 40:12]"
  | voterEligible =>
    "only members who are present vote, as a fundamental principle, so a point of order can \
      still be raised [RONR 45:56, 23:6]"
  | _ => "unless a point of order was raised at the time [RONR 23:5]"

end RuleCode

/-- A reason a command describes no act in the current state. A rule program stops at one, and
no reading can pass it: the program has no continuation there. -/
inductive Impossible where
  | unsupported | invalidConfiguration | invalidState | wrongPhase | noQuestion | wrongTarget
  | noFloor | noFloorRequest | alreadySeconded | invalidAmendment | judgmentRequired
  | staleJudgment | notAppealable | tooLate | duplicate | consentObjected | invalidDate
  | invalidTime | expired | notDue | unknownCommittee | unknownMember | businessPending
  | noBusiness | votesRecorded | invalidTally | emptyNote | noSuchMinutes | minutesApproved
  deriving DecidableEq, Repr

/-- The reason in one line. -/
def Impossible.describe : Impossible → String
  | unsupported => "this procedure is outside the modeled subset"
  | invalidConfiguration => "the assembly configuration is invalid"
  | invalidState => "the meeting state would be inconsistent"
  | wrongPhase => "the meeting is not in the phase this needs"
  | noQuestion => "no question is waiting for this"
  | wrongTarget => "the question, ruling or business named does not match"
  | noFloor => "no member has the floor"
  | noFloorRequest => "the member has not sought the floor"
  | alreadySeconded => "the motion has its second, or the mover offered it"
  | invalidAmendment => "the amendment does not apply to the text"
  | judgmentRequired => "a question of order awaits the chair's ruling"
  | staleJudgment => "the ruling does not answer the outstanding request"
  | notAppealable => "no appeal lies from this ruling now"
  | tooLate => "the time to appeal the ruling is still open or has passed"
  | duplicate => "this is already recorded"
  | consentObjected => "a member objected to unanimous consent"
  | invalidDate => "the date or time is not valid here"
  | invalidTime => "the time of the input is not valid, or is earlier than the last recorded time"
  | expired => "the question has passed out of the assembly's control"
  | notDue => "the set time has not arrived"
  | unknownCommittee => "no such committee is configured"
  | unknownMember => "no such member is on the roster"
  | businessPending => "other business is in the way"
  | noBusiness => "no such business is waiting"
  | votesRecorded => "the votes of members are recorded, so the result is announced from them"
  | invalidTally => "the count has more votes than there are voting members present"
  | emptyNote => "a note needs its text"
  | noSuchMinutes => "only the minutes of an earlier meeting are approved"
  | minutesApproved => "the minutes of that meeting are already approved"

/-- Why a strict reading of a rule program stops. -/
inductive Rejection where
  /-- A rule of order forbids the act. -/
  | breach (rule : RuleCode)
  /-- The command describes no act in the current state. -/
  | impossible (reason : Impossible)
  deriving DecidableEq, Repr

/-- The rejection as one line for a person, with the rule's name and citation. -/
def Rejection.describe : Rejection → String
  | breach rule => s!"out of order: {rule.title} [{rule.name}, RONR {rule.cite}]"
  | impossible reason => s!"not possible: {reason.describe}"

end Parliament

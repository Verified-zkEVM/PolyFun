/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Procedure.Actions

/-! # Attendance, time, reports, postponed business, and meeting continuity -/

@[expose] public section

namespace Parliament
namespace Procedure

open RuleProgram

variable {D : MotionDomain}

/-- Open a configured meeting, retaining any unfinished pending series. The occupant of the
chair calls the meeting to order. In the occupant's absence a member who is present does so. -/
def openMeeting (s : AssemblyState D) (actor : MemberId) : RuleProgram (Result D) := do
  rule .presidingOfficer (s.presides actor || s.chairEmpty && s.isPresent actor)
  ensure (s.phase == .dormant) .wrongPhase
  pure ({ s with
    phase := .business,
    businessClass := if s.pending.isEmpty then .reports else .unfinished },
    [.opened s.calendar.meeting s.calendar.session])

/-- Move through the modeled business classes without skipping pending or due questions. -/
def advanceBusiness (s : AssemblyState D) (actor : MemberId) : RuleProgram (Result D) := do
  chair s actor
  business s
  settled s
  ensure (s.pending.isEmpty && s.proposal.isNone && s.floor.isNone) .businessPending
  let next ← match s.businessClass with
    | .reports => pure BusinessClass.unfinished
    | .unfinished => do
      rule .orderOfBusiness (!hasDueBusiness s)
      pure BusinessClass.newBusiness
    | .newBusiness => .reject .wrongPhase
  pure ({ s with businessClass := next }, [.businessAdvanced next])

/-- Update presence and release floor or queue entries for a departing member. The occupant of
the chair records attendance. In the occupant's absence any member on the roster does so. -/
def attendance (s : AssemblyState D) (actor memberId : MemberId) (present : Bool) :
    RuleProgram (Result D) := do
  rule .presidingOfficer (s.presides actor || s.chairEmpty && s.isMember actor)
  ensure (s.isMember memberId) .unknownMember
  let remaining := s.present.filter (· != memberId)
  let next := if present then memberId :: remaining else remaining
  pure ({ s with
    present := next,
    floor := s.floor.filter (fun f => present || f.member != memberId),
    requests := s.requests.filter (fun m => present || m != memberId) },
    [.attendance memberId present])

/-- Receive a committee's referred series for resumed consideration. -/
def report (rules : Rules) (s : AssemblyState D) (actor : MemberId)
    (committee : CommitteeId) (target : QuestionId) : RuleProgram (Result D) := do
  chair s actor
  business s
  settled s
  quorum rules s
  ensure (s.pending.isEmpty && s.proposal.isNone && s.floor.isNone) .businessPending
  let b ← need (s.suspended.find? (fun b => b.id == target)) .noBusiness
  ensure (b.disposition == .referred committee) .wrongTarget
  pure (restoreBundle s b, [.resumed target])

/-- Restore postponed business whose specified date has arrived. -/
def resumeDue (rules : Rules) (s : AssemblyState D) (actor : MemberId)
    (target : QuestionId) : RuleProgram (Result D) := do
  chair s actor
  business s
  settled s
  quorum rules s
  ensure (s.pending.isEmpty && s.proposal.isNone && s.floor.isNone) .businessPending
  let b ← need (s.suspended.find? (fun b => b.id == target)) .noBusiness
  match b.disposition with
  | .postponed dueDate =>
    rule .postponedNotDue (dueDate.ordinal ≤ s.now.date.ordinal)
    ensure (b.expiresAfterSession.all (fun n => s.calendar.session ≤ n)) .expired
    pure (restoreBundle s b, [.resumed target])
  | _ => .reject .wrongTarget

/-- Resume business once the recess deadline has arrived. -/
def resumeRecess (s : AssemblyState D) (actor : MemberId) : RuleProgram (Result D) := do
  chair s actor
  ensure (s.phase == .recessed) .wrongPhase
  ensure (s.recessUntil.all (fun ends => decide (ends ≤ s.now))) .notDue
  pure ({ s with phase := .business, recessUntil := none }, [])

/-- The chair declares the meeting adjourned without a motion. This is in order when no
question is pending, no motion awaits its statement, no question of order is open, and no member
holds or seeks the floor. It needs no quorum, so a meeting can always be closed. A declaration
that is recorded while business is pending leaves that business as an adopted motion to adjourn
leaves it. -/
def declareAdjourned (s : AssemblyState D) (actor : MemberId) : RuleProgram (Result D) := do
  chair s actor
  business s
  rule .furtherBusiness (s.pending.isEmpty && s.proposal.isNone && s.judgment.isNone &&
    s.ruling.isNone && s.floor.isNone && s.requests.isEmpty)
  pure ({ s with
    phase := .adjourned, adjournedOn := some s.now.date, floor := none, requests := [] },
    [.adjourned s.calendar.meeting])

/-- Carry unfinished pending business separately from tabled and postponed bundles. The
quarterly interval runs from the date of adjournment to the date of the new session. -/
def carryPending (s : AssemblyState D) (newSession : Bool) : List (Question D) :=
  if !newSession then s.pending
  else if s.calendar.termsContinue &&
      s.adjournedOn.any (fun date => date.withinQuarter s.now.date) then
    s.pending.filterMap fun q =>
      match q.motion with
      | .previousQuestion _ => none
      | .postpone dueDate =>
        if dueDate.ordinal ≤ s.now.date.ordinal then none else some { q with closed := false }
      | _ => some { q with closed := false }
  else []

/-- A member takes the chair. The occupant hands the chair over, or the regular presiding
officer resumes it, or the assembly fills it while its occupant is absent. A member who holds the
floor or seeks it gives that up on taking the chair. -/
def preside (s : AssemblyState D) (actor memberId : MemberId) : RuleProgram (Result D) := do
  member s actor
  ensure (s.phase == .dormant || s.phase == .business || s.phase == .recessed) .wrongPhase
  rule .memberPresent (s.isPresent memberId)
  ensure (memberId != s.chair) .duplicate
  rule .chairSuccession (s.presides actor || s.chairEmpty ||
    actor == s.officer && memberId == s.officer)
  rule .chairDebated (!spokeOnPending s memberId)
  pure ({ s with
    chair := memberId,
    floor := s.floor.filter (fun f => f.member != memberId),
    requests := s.requests.filter (· != memberId),
    review := s.review.map fun r =>
      { r with floor := r.floor.filter (fun f => f.member != memberId) } },
    [.chairTaken memberId])

/-- Advance from adjournment, carrying or expiring business under session rules. The clock
gives the date of the new meeting, and the chair returns to the regular presiding officer. Any
member on the roster records that the assembly convenes. -/
def nextMeeting (s : AssemblyState D) (actor : MemberId) (calendar : Calendar)
    (newSession : Bool) : RuleProgram (Result D) := do
  ensure (s.isMember actor) .unknownMember
  ensure (s.phase == .adjourned) .wrongPhase
  ensure (decide calendar.Valid && s.now.date.ordinal ≤ calendar.nextRegular.ordinal) .invalidDate
  ensure (calendar.meeting == s.calendar.meeting + 1 &&
    calendar.session == s.calendar.session + if newSession then 1 else 0) .invalidDate
  if newSession then
    ensure (s.now.date == s.calendar.nextRegular) .invalidDate
  let live := s.suspended.filter fun b =>
    b.expiresAfterSession.all (fun n => calendar.session ≤ n) &&
      (match b.disposition with
       | .referred _ => true
       | _ => !newSession ||
           (s.calendar.termsContinue && b.date.withinQuarter s.now.date))
  let expired := s.suspended.filter (fun b => !live.any (fun x => x.id == b.id))
  pure ({ s with
    calendar, chair := s.officer, phase := .dormant, present := [], floor := none, requests := [],
    pending := carryPending s newSession, suspended := live, proposal := none,
    judgment := none, ruling := none, review := none, heldProposal := none, poll := none,
    recessUntil := none, adjournedOn := none, consentObjector := none },
    expired.map (fun b => .expired b.id))

/-- Enter a note for the minutes. A note belongs to a meeting, so it is entered after the call
to order and before adjournment. It needs some text. The note changes nothing in the meeting. -/
def note (s : AssemblyState D) (text : String) : RuleProgram (Result D) := do
  ensure (s.phase != .dormant && s.phase != .adjourned) .wrongPhase
  ensure (text.trimAscii.toString != "") .emptyNote
  pure (s, [.noted text])

/-- Declare the minutes of an earlier meeting approved, as read or with a correction
(RONR 41:9–12). The chair declares it with a quorum present and no question pending. The
minutes of a meeting are approved once. A later change to them is a motion to amend something
previously adopted (48:15), which this model does not have. -/
def approveMinutes (rules : Rules) (s : AssemblyState D) (actor : MemberId) (meeting : Nat)
    (correction : String) : RuleProgram (Result D) := do
  chair s actor
  business s
  settled s
  ensure (meeting < s.calendar.meeting) .noSuchMinutes
  ensure (!s.approvedMinutes.contains meeting) .minutesApproved
  quorum rules s
  rule .orderOfBusiness (s.pending.isEmpty && s.proposal.isNone)
  pure ({ s with approvedMinutes := s.approvedMinutes ++ [meeting] },
    [.minutesApproved meeting correction])

/-- The rule program of each command, read in a state whose clock is already advanced. -/
def dispatch (rules : Rules) (s : AssemblyState D) : Command D → RuleProgram (Result D)
  | .openMeeting a => openMeeting s a
  | .advanceBusiness a => advanceBusiness s a
  | .attendance a m p => attendance s a m p
  | .preside a m => preside s a m
  | .requestFloor a => requestFloor s a
  | .recognize a m => recognize s a m
  | .speak a => speak rules s a
  | .yieldFloor a => yieldFloor s a
  | .propose a m => propose rules s a m
  | .second a => second s a
  | .stateQuestion a => stateQuestion rules s a
  | .lackSecond a => lackSecond s a
  | .withdraw a => withdraw rules s a
  | .pointOfOrder a reason remedy => pointOfOrder s a reason remedy
  | .answerJudgment a request revision answer => answerJudgment s a request revision answer
  | .declare a adopted => declare rules s a adopted
  | .count a tally => count rules s a tally
  | .continueAfterRuling a => continueAfterRuling s a
  | .openVote a => openVote rules s a
  | .vote a v => vote s a v
  | .announce a => announce rules s a
  | .seekConsent a => seekConsent rules s a
  | .object a => object s a
  | .closeConsent a => closeConsent rules s a
  | .report a c q => report rules s a c q
  | .resumeDue a q => resumeDue rules s a q
  | .resumeRecess a => resumeRecess s a
  | .declareAdjourned a => declareAdjourned s a
  | .nextMeeting a calendar newSession => nextMeeting s a calendar newSession
  | .note text => note s text
  | .approveMinutes a meeting correction => approveMinutes rules s a meeting correction
  | .unsupported _ => .reject .unsupported

/-- The rule program of an input. Its time is valid and no earlier than the last recorded time.
The clock is advanced to it, and then the command is read. -/
def premises (rules : Rules) (s : AssemblyState D) (input : Input D) : RuleProgram (Result D) := do
  ensure (decide input.time.Valid && decide (s.now ≤ input.time)) .invalidTime
  dispatch rules (advance rules s input.time) input.command

/-- The rule program of an input for this assembly: its premises, with each rule of order that
the assembly does not apply checked as a rule that holds. -/
def procedure (rules : Rules) (s : AssemblyState D) (input : Input D) : RuleProgram (Result D) :=
  (premises rules s input).restrict rules.applies

/-- An assembly that lists no rule reads the premises themselves. -/
theorem procedure_of_notInForce_eq_nil {rules : Rules} (none : rules.notInForce = [])
    (s : AssemblyState D) (input : Input D) : procedure rules s input = premises rules s input := by
  have every : rules.applies = fun _ => true :=
    funext (Rules.applies_of_notInForce_eq_nil none)
  rw [procedure, every, RuleProgram.restrict_true]

end Procedure
end Parliament

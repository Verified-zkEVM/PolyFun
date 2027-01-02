/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament
meta import Examples.Parliament

/-! # Executable, replay-checked meeting scenarios -/

open Parliament

@[expose] public section

namespace ParliamentTest

def rules : Rules := { quorum := 4 }
def today : Date := ⟨2026, 1, 15⟩
def epoch : Instant := ⟨today, 0⟩
def calendar : Calendar := { nextRegular := ⟨2026, 2, 15⟩ }
def roster : List Member := [⟨0, "Ada Lindqvist", true, true⟩, ⟨1, "Ben Okoro", true, true⟩,
  ⟨2, "Cleo Marsh", true, true⟩, ⟨3, "Dev Anand", true, true⟩, ⟨4, "Eli Novak", true, true⟩]
def committees : List Committee := [⟨7, "Finance Committee"⟩]

def initial : AssemblyState wordDomain :=
  { members := roster, officer := 0, calendar, now := epoch, committees }

structure Run where
  /-- The rules of the assembly. -/
  rules : Rules := rules
  state : AssemblyState wordDomain := initial
  /-- The clock, which gives each input its time. -/
  now : Instant := epoch
  inputs : List (Input wordDomain) := []
  events : List Event := []
  /-- The rules of order that the accepted inputs breach, in order. -/
  flags : List RuleCode := []

abbrev Scenario := StateT Run (Except String)

def send (command : Command wordDomain) (override : Bool := false) : Scenario Unit := do
  let run ← get
  let input : Input wordDomain := ⟨run.now, command, override⟩
  match step run.rules run.state input with
  | .error error => throw s!"input {run.inputs.length}: {repr error}"
  | .ok (state, events) =>
    set { run with
      state, inputs := run.inputs ++ [input], events := run.events ++ events,
      flags := run.flags ++ flags run.rules run.state input }

/-- Choose the rules of the assembly. A scenario does so before its first input. -/
def under (rules : Rules) : Scenario Unit :=
  modify fun run => { run with rules }

/-- Set the clock. Later inputs take this time. -/
def clock (date : Date) (second : Nat := 0) : Scenario Unit :=
  modify fun run => { run with now := ⟨date, second⟩ }

def check (condition : Bool) (message : String) : Scenario Unit :=
  if condition then pure () else throw message

def rejected (command : Command wordDomain) (expected : Rejection) : Scenario Unit := do
  let run ← get
  match step run.rules run.state { time := run.now, command } with
  | .ok _ => throw s!"expected rejection {repr expected}"
  | .error error => check (error == expected) s!"expected {repr expected}, got {repr error}"

/-- Record a command that is out of order, and check the rules that the step flags. -/
def irregular (command : Command wordDomain) (expected : List RuleCode) : Scenario Unit := do
  let run ← get
  let found := flags run.rules run.state ⟨run.now, command, true⟩
  check (found == expected) s!"expected the flags {repr expected}, got {repr found}"
  send command true

/-- A command that cannot be recorded, with or without an override. -/
def impossible (command : Command wordDomain) (expected : Impossible) : Scenario Unit := do
  let run ← get
  for override in [false, true] do
    match step run.rules run.state ⟨run.now, command, override⟩ with
    | .ok _ => throw s!"expected {repr expected}"
    | .error error =>
      check (error == .impossible expected) s!"expected {repr expected}, got {repr error}"

def start : Scenario Unit := do
  for member in [0, 1, 2, 3, 4] do send (.attendance 0 member true)
  send (.openMeeting 0)
  send (.advanceBusiness 0)
  send (.advanceBusiness 0)

/-- The member in the chair. -/
def presiding : Scenario MemberId := do pure (← get).state.chair

def floorFor (member : MemberId) : Scenario Unit := do
  send (.requestFloor member)
  send (.recognize (← presiding) member)

def ruleOn (allowed : Bool) : Scenario Unit := do
  let s := (← get).state
  let some request := s.judgment | throw "no judgment request"
  send (.answerJudgment s.chair request.id request.revision ⟨allowed, "scripted ruling"⟩)

def move (motion : Motion wordDomain) (actor : MemberId := 1)
    (seconder : MemberId := if actor == 2 then 3 else 2) : Scenario QuestionId := do
  floorFor actor
  send (.propose actor motion)
  let some q := (← get).state.proposal | throw "no proposal"
  send (.second seconder)
  send (.stateQuestion (← presiding))
  pure q.id

def mainMotion : Scenario QuestionId := move (.main ["fund", "the", "library"])

def adopt : Scenario Unit := do
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.vote 3 .no)
  send (.announce 0)

def consent : Scenario Unit := do
  send (.seekConsent 0)
  send (.closeConsent 0)

def basic : Scenario Unit := do
  start
  let id ← mainMotion
  floorFor 1
  send (.speak 1)
  rejected (.speak 1) (.impossible .duplicate)
  send (.yieldFloor 1)
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 1 .no)
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.vote 3 .abstain)
  send (.announce 0)
  check ((← get).state.pending.isEmpty) "main motion remained pending"
  check ((← get).events.contains (.decided id true ⟨2, 0⟩)) "wrong tally"

def amendment : Scenario Unit := do
  start
  let main ← mainMotion
  let primary ← move (.primary main ⟨2, 1, ["museum"]⟩)
  let secondary ← move (.secondary primary (.wording ⟨0, 1, ["school"]⟩))
  floorFor 1
  rejected (.propose 1 (.secondary secondary (.wording ⟨0, 1, ["park"]⟩)))
    (.impossible .invalidAmendment)
  send (.yieldFloor 1)
  adopt
  adopt
  let some q := (← get).state.activeQuestion | throw "missing main motion"
  check (q.motion == .main ["fund", "the", "school"]) "amendment application was wrong"
  adopt

/-- By stating the question the chair admits the motion. The open request is closed, and the
record has no ruling. -/
def impliedAdmission : Scenario Unit := do
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  check (← get).state.judgment.isSome "the chair was not asked about the motion"
  send (.second 2)
  send (.stateQuestion 0)
  check (← get).state.judgment.isNone "the request outlived the statement of the question"
  check (!(← get).events.any (· matches .ruled ..)) "a statement was recorded as a ruling"
  adopt

/-- The chair may still rule that a motion is in order. The question is stated once the time
for an appeal has passed. -/
def explicitRuling : Scenario Unit := do
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  send (.second 2)
  ruleOn true
  rejected (.stateQuestion 0) (.impossible .tooLate)
  send (.continueAfterRuling 0)
  send (.stateQuestion 0)
  check ((← get).events.any (· matches .ruled _ ⟨true, _⟩)) "the ruling was not recorded"
  adopt

def missingSecond : Scenario Unit := do
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  rejected (.stateQuestion 0) (.breach .secondRequired)
  rejected (.second 1) (.impossible .alreadySeconded)
  send (.lackSecond 0)
  check ((← get).state.proposal.isNone) "unseconded proposal remained"

def debateClosure : Scenario Unit := do
  start
  let main ← mainMotion
  floorFor 1
  rejected (.openVote 0) (.breach .floorOccupied)
  send (.yieldFloor 1)
  send (.requestFloor 2)
  rejected (.openVote 0) (.breach .rightToDebate)
  send (.recognize 0 2)
  send (.propose 2 (.previousQuestion main))
  send (.second 3)
  send (.stateQuestion 0)
  adopt
  let some q := (← get).state.activeQuestion | throw "missing main"
  check q.closed "Previous Question did not close debate"
  floorFor 1
  rejected (.speak 1) (.breach .debateClosed)
  rejected (.propose 1 (.refer 7)) (.breach .debateClosed)
  rejected (.propose 1 (.postpone ⟨2026, 2, 1⟩)) (.breach .debateClosed)
  send (.yieldFloor 1)
  adopt

def consentObjection : Scenario Unit := do
  start
  let _ ← mainMotion
  send (.seekConsent 0)
  send (.object 3)
  rejected (.closeConsent 0) (.impossible .wrongPhase)
  check ((← get).state.phase == .business) "objection did not resume ordinary procedure"
  adopt

def appeal : Scenario Unit := do
  start
  let main ← mainMotion
  floorFor 1
  send (.propose 1 (.primary main ⟨2, 1, ["museum"]⟩))
  send (.second 2)
  ruleOn false
  let some r := (← get).state.ruling | throw "missing ruling"
  send (.propose 3 (.appeal r.request.id))
  send (.second 4)
  send (.stateQuestion 0)
  send (.openVote 0)
  send (.vote 1 .no)
  send (.vote 2 .no)
  send (.vote 3 .yes)
  send (.announce 0)
  check (← get).state.proposal.isSome "appeal lost original proposal"
  send (.stateQuestion 0)
  adopt
  adopt
  rejected (.propose 3 (.appeal r.request.id)) (.impossible .tooLate)

def appealTie : Scenario Unit := do
  start
  let main ← mainMotion
  floorFor 1
  send (.propose 1 (.primary main ⟨2, 1, ["museum"]⟩))
  ruleOn false
  let some r := (← get).state.ruling | throw "missing ruling"
  send (.propose 3 (.appeal r.request.id))
  send (.second 4)
  send (.stateQuestion 0)
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .no)
  send (.announce 0)
  check ((← get).state.proposal.isNone) "tie did not sustain rejection"

def interruption : Scenario Unit := do
  start
  let _ ← mainMotion
  floorFor 1
  send (.speak 1)
  send (.pointOfOrder 3 "speaker's relevance" .releaseFloor)
  check ((← get).state.floor.isNone) "interruption did not suspend floor"
  ruleOn false
  send (.continueAfterRuling 0)
  check ((← get).state.floor.any (fun f => f.member == 1 && f.speaking))
    "floor was not restored"
  send (.yieldFloor 1)
  adopt

def staleJudgment : Scenario Unit := do
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  let some request := (← get).state.judgment | throw "missing request"
  rejected (.answerJudgment 0 request.id (request.revision + 1) ⟨true, "stale"⟩)
    (.impossible .staleJudgment)
  send (.withdraw 1)
  rejected (.answerJudgment 0 request.id request.revision ⟨true, "stale"⟩)
    (.impossible .staleJudgment)

def quorumLoss : Scenario Unit := do
  start
  let _ ← mainMotion
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)
  rejected (.openVote 0) (.breach .quorum)
  let _ ← move (.recess ⟨today, 100⟩) 1
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.announce 0)
  check ((← get).state.phase == .recessed) "no-quorum recess failed"
  rejected (.resumeRecess 0) (.impossible .notDue)
  clock today 100
  send (.resumeRecess 0)
  send (.attendance 0 3 true)
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.announce 0)

def tableRestore : Scenario Unit := do
  start
  let main ← mainMotion
  let primary ← move (.primary main ⟨2, 1, ["museum"]⟩)
  let _ ← move .table
  adopt
  check ((← get).state.pending.isEmpty) "table did not suspend"
  let _ ← move (.takeFromTable main)
  adopt
  check ((← get).state.activeQuestion.any (fun q => q.id == primary))
    "table lost attached amendment"
  adopt
  adopt

def committeeReport : Scenario Unit := do
  start
  let main ← mainMotion
  let primary ← move (.primary main ⟨2, 1, ["museum"]⟩)
  let _ ← move (.refer 7)
  adopt
  rejected (.report 0 8 main) (.impossible .wrongTarget)
  send (.report 0 7 main)
  check ((← get).state.activeQuestion.any (fun q => q.id == primary))
    "committee report lost pending amendment"
  adopt
  adopt

def postponement : Scenario Unit := do
  start
  let main ← mainMotion
  let _ ← move (.postpone ⟨2026, 1, 16⟩)
  adopt
  rejected (.resumeDue 0 main) (.breach .postponedNotDue)
  clock ⟨2026, 1, 16⟩
  send (.resumeDue 0 main)
  adopt

def withdrawal : Scenario Unit := do
  start
  let main ← mainMotion
  send (.withdraw 1)
  send (.stateQuestion 0)
  consent
  check ((← get).state.pending.isEmpty) "withdrawal failed"
  check ((← get).events.contains (.withdrawn main)) "missing withdrawal event"

def chairVote : Scenario Unit := do
  start
  let _ ← mainMotion
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .no)
  send (.vote 0 .yes)
  send (.announce 0)
  let _ ← mainMotion
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.vote 0 .yes)
  rejected (.announce 0) (.breach .chairVote)
  send (.vote 0 .abstain)
  send (.announce 0)

def sessionExpiration : Scenario Unit := do
  start
  let main ← mainMotion
  let _ ← move .table
  adopt
  let _ ← move .adjourn
  adopt
  clock ⟨2026, 2, 15⟩
  send (.nextMeeting 0 { nextRegular := ⟨2026, 3, 15⟩, meeting := 1, session := 1 } true)
  start
  check ((← get).state.suspended.any (fun b => b.id == main)) "premature expiration"
  let _ ← move .adjourn
  adopt
  clock ⟨2026, 3, 15⟩
  send (.nextMeeting 0 { nextRegular := ⟨2026, 4, 15⟩, meeting := 2, session := 2 } true)
  check ((← get).state.suspended.isEmpty) "expired tabled item survived"
  check ((← get).events.contains (.expired main)) "missing expiry event"

def runScenario (name : String) (scenario : Scenario Unit) : IO Unit := do
  match scenario.run {} with
  | .error error => throw (IO.userError s!"{name}: {error}")
  | .ok (_, run) =>
    match replay run.rules initial run.inputs with
    | .error error => throw (IO.userError s!"{name}: replay rejected at {error.index}")
    | .ok (state, events) =>
      unless state == run.state && events == run.events do
        throw (IO.userError s!"{name}: replay diverged")
      unless decide state.WellFormed do throw (IO.userError s!"{name}: invalid final state")
      IO.println s!"{name}: {run.inputs.length} accepted inputs; replay agrees"

/-- info: basic: 24 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "basic" basic
/-- info: amendment: 41 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "amendment" amendment
/-- info: missing second: 12 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "missing second" missingSecond
/-- info: implied admission: 18 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "implied admission" impliedAdmission
/-- info: explicit ruling: 20 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "explicit ruling" explicitRuling
/-- info: debate closure: 34 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "debate closure" debateClosure
/-- info: consent objection: 20 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "consent objection" consentObjection
/-- info: appeal: 37 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "appeal" appeal
/-- info: appeal tie: 24 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "appeal tie" appealTie
/-- info: interruption: 25 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "interruption" interruption
/-- info: stale judgment: 12 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "stale judgment" staleJudgment
/-- info: quorum loss: 29 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "quorum loss" quorumLoss
/-- info: table and restore: 48 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "table and restore" tableRestore
/-- info: committee report: 39 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "committee report" committeeReport
/-- info: postponement: 29 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "postponement" postponement
/-- info: withdrawal: 17 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "withdrawal" withdrawal
/-- info: chair vote: 29 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "chair vote" chairVote
/-- info: session expiration: 53 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "session expiration" sessionExpiration

end ParliamentTest

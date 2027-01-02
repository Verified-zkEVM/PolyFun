/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Scenarios

/-! # Boundary scenarios and actual PolyFun interpreters -/

open Parliament ParliamentTest

@[expose] public section

namespace ParliamentTest.Edges

def emptyPoll : Scenario Unit := do
  start
  let id ← mainMotion
  send (.openVote 0)
  send (.announce 0)
  check ((← get).events.contains (.decided id false ⟨0, 0⟩)) "empty poll adopted a motion"

/-- The state as an input at the present clock time finds it. -/
def seen : Scenario (AssemblyState wordDomain) := do
  let run ← get
  pure (Procedure.advance rules run.state run.now)

def speechClock : Scenario Unit := do
  start
  let _ ← mainMotion
  floorFor 1
  send (.speak 1)
  clock today 599
  check ((← seen).floor.isSome) "speech ended early"
  send (.pointOfOrder 2 "interrupt the speaker" .none)
  clock today 799
  ruleOn false
  send (.continueAfterRuling 0)
  check ((← get).state.floor.isSome) "interruption charged speaker time"
  clock today 800
  check ((← seen).floor.isNone) "speech exceeded ten minutes"
  rejected (.yieldFloor 1) (.breach .floorRequired)
  floorFor 1
  send (.speak 1)
  send (.yieldFloor 1)
  floorFor 1
  rejected (.speak 1) (.breach .speechLimit)
  send (.yieldFloor 1)
  clock ⟨2026, 1, 16⟩
  floorFor 1
  send (.speak 1)
  send (.yieldFloor 1)
  adopt
  clock today 0
  rejected (.advanceBusiness 0) (.impossible .invalidTime)
  clock ⟨2026, 1, 16⟩ 86400
  rejected (.advanceBusiness 0) (.impossible .invalidTime)

def quorumAtDecision : Scenario Unit := do
  start
  let _ ← mainMotion
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)
  rejected (.announce 0) (.breach .quorum)
  send (.attendance 0 3 true)
  send (.announce 0)
  let _ ← mainMotion
  send (.seekConsent 0)
  send (.attendance 0 3 false)
  rejected (.closeConsent 0) (.breach .quorum)
  send (.attendance 0 3 true)
  send (.closeConsent 0)

def scopedClosure : Scenario Unit := do
  start
  let main ← mainMotion
  let amendment ← move (.primary main ⟨2, 1, ["museum"]⟩)
  let _ ← move (.previousQuestion amendment)
  adopt
  check ((← get).state.pending.all (fun q => q.id != main || !q.closed))
    "scoped closure reached the main motion"
  adopt
  floorFor 1
  send (.speak 1)
  send (.yieldFloor 1)
  adopt

def failedClosure : Scenario Unit := do
  start
  let main ← mainMotion
  let pq ← move (.previousQuestion main)
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .no)
  send (.announce 0)
  check ((← get).events.contains (.decided pq false ⟨1, 1⟩)) "tie closed debate"
  check ((← get).state.activeQuestion.any (fun q => !q.closed)) "failed closure persisted"
  adopt

def appealContinuation : Scenario Unit := do
  start
  let main ← mainMotion
  floorFor 1
  send (.propose 1 (.primary main ⟨2, 1, ["museum"]⟩))
  ruleOn false
  let some r := (← get).state.ruling | throw "missing ruling"
  send (.propose 3 (.appeal r.request.id))
  send (.second 4)
  send (.stateQuestion 0)
  let some appeal := (← get).state.activeQuestion | throw "missing appeal"
  floorFor 1
  rejected (.propose 1 (.refer 7)) (.impossible .unsupported)
  rejected (.propose 1 .adjourn) (.impossible .unsupported)
  send (.propose 1 (.previousQuestion appeal.id))
  send (.lackSecond 0)
  check ((← get).state.ruling.isSome) "unseconded subsidiary erased appeal context"
  floorFor 1
  send (.propose 1 (.previousQuestion appeal.id))
  send (.withdraw 1)
  check ((← get).state.ruling.isSome) "withdrawal erased appeal context"
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .no)
  send (.announce 0)
  adopt

def unfinishedBusiness : Scenario Unit := do
  start
  let main ← mainMotion
  let amendment ← move (.primary main ⟨2, 1, ["museum"]⟩)
  let _ ← move .adjourn
  adopt
  clock ⟨2026, 2, 15⟩
  send (.nextMeeting 0 { nextRegular := ⟨2026, 3, 15⟩, meeting := 1, session := 1 } true)
  for member in [0, 1, 2, 3, 4] do send (.attendance 0 member true)
  send (.openMeeting 0)
  check ((← get).state.businessClass == .unfinished) "lost unfinished order"
  check ((← get).state.activeQuestion.any (fun q => q.id == amendment)) "lost amendment"
  rejected (.advanceBusiness 0) (.impossible .businessPending)
  adopt
  adopt
  send (.advanceBusiness 0)

def duePrecedence : Scenario Unit := do
  start
  let main ← mainMotion
  let _ ← move (.postpone ⟨2026, 1, 16⟩)
  adopt
  clock ⟨2026, 1, 16⟩
  floorFor 1
  rejected (.propose 1 (.main ["another", "motion"])) (.breach .orderOfBusiness)
  send (.yieldFloor 1)
  send (.resumeDue 0 main)
  adopt

def recessAcrossMidnight : Scenario Unit := do
  start
  let _ ← move (.recess ⟨today, 100⟩)
  adopt
  rejected (.resumeRecess 0) (.impossible .notDue)
  clock ⟨2026, 1, 16⟩
  send (.resumeRecess 0)

/-- The chair declares the meeting adjourned without a motion. The declaration waits until no
business is pending and no member seeks the floor. It needs no quorum, and the assembly then
convenes its next meeting. -/
def chairAdjourns : Scenario Unit := do
  start
  rejected (.declareAdjourned 1) (.breach .presidingOfficer)
  let _ ← mainMotion
  rejected (.declareAdjourned 0) (.breach .furtherBusiness)
  adopt
  send (.requestFloor 2)
  rejected (.declareAdjourned 0) (.breach .furtherBusiness)
  send (.recognize 0 2)
  rejected (.declareAdjourned 0) (.breach .furtherBusiness)
  send (.yieldFloor 2)
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)
  check (!(← get).state.hasQuorum rules) "the assembly kept its quorum"
  send (.declareAdjourned 0)
  check ((← get).state.phase == .adjourned) "the meeting was not adjourned"
  check ((← get).events.contains (.adjourned 0)) "missing adjournment event"
  impossible (.declareAdjourned 0) .wrongPhase
  clock ⟨2026, 2, 15⟩
  send (.nextMeeting 0 { nextRegular := ⟨2026, 3, 15⟩, meeting := 1, session := 1 } true)
  check ((← get).state.phase == .dormant) "the next meeting did not convene"

/-- The secretary enters notes for the minutes. A note belongs to a meeting that has been
called to order and has not adjourned, and it changes nothing in the meeting. -/
def notes : Scenario Unit := do
  impossible (.note "Guests were present.") .wrongPhase
  start
  let before := (← get).state
  send (.note "The treasurer reported a balance of $1,204.17.")
  let after := (← get).state
  check ({ after with revision := before.revision } == before) "a note changed the meeting"
  impossible (.note "") .emptyNote
  impossible (.note "   ") .emptyNote
  let _ ← mainMotion
  send (.openVote 0)
  send (.note "A guest spoke on the library.")
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.announce 0)
  send (.declareAdjourned 0)
  impossible (.note "Refreshments followed.") .wrongPhase
  check ((← get).events.contains (.noted "A guest spoke on the library.")) "missing note"

/-- The chair declares the minutes of an earlier meeting approved. The minutes of a meeting are
approved once, at a later meeting, with a quorum and with no question pending. -/
def approval : Scenario Unit := do
  start
  impossible (.approveMinutes 0 0 "") .noSuchMinutes
  send (.declareAdjourned 0)
  clock ⟨2026, 2, 15⟩
  send (.nextMeeting 0 { nextRegular := ⟨2026, 3, 15⟩, meeting := 1, session := 1 } true)
  for member in [0, 1, 2, 3] do send (.attendance 0 member true)
  send (.openMeeting 0)
  rejected (.approveMinutes 1 0 "") (.breach .presidingOfficer)
  impossible (.approveMinutes 0 1 "") .noSuchMinutes
  send (.attendance 0 3 false)
  rejected (.approveMinutes 0 0 "") (.breach .quorum)
  send (.attendance 0 3 true)
  send (.advanceBusiness 0)
  send (.advanceBusiness 0)
  let _ ← mainMotion
  rejected (.approveMinutes 0 0 "") (.breach .orderOfBusiness)
  irregular (.approveMinutes 0 0 "the vote was 3 to 1") [.orderOfBusiness]
  impossible (.approveMinutes 0 0 "") .minutesApproved
  check ((← get).state.approvedMinutes == [0]) "the approval was not kept"
  check ((← get).events.contains (.minutesApproved 0 "the vote was 3 to 1")) "missing approval"

/-- Take a counted vote in which the member in the chair does not vote. -/
def decide (yes no : List MemberId) : Scenario Unit := do
  send (.openVote (← presiding))
  for member in yes do send (.vote member .yes)
  for member in no do send (.vote member .no)
  send (.announce (← presiding))

/-- The regular presiding officer is absent. A member calls the meeting to order, the assembly
puts a member in the chair, and the officer resumes the chair on arriving. -/
def chairProTem : Scenario Unit := do
  rejected (.attendance 9 1 true) (.breach .presidingOfficer)
  for member in [1, 2, 3, 4] do send (.attendance 1 member true)
  rejected (.openMeeting 0) (.breach .presidingOfficer)
  send (.openMeeting 1)
  rejected (.advanceBusiness 1) (.breach .presidingOfficer)
  rejected (.advanceBusiness 0) (.breach .presidingOfficer)
  rejected (.preside 0 2) (.breach .memberPresent)
  rejected (.preside 1 0) (.breach .memberPresent)
  send (.preside 1 2)
  check ((← get).state.chair == 2) "the assembly did not fill the chair"
  rejected (.attendance 1 0 true) (.breach .presidingOfficer)
  rejected (.preside 1 3) (.breach .chairSuccession)
  send (.advanceBusiness 2)
  send (.advanceBusiness 2)
  rejected (.propose 2 (.main ["fund", "the", "library"])) (.breach .chairImpartial)
  let id ← move (.main ["fund", "the", "library"]) 1 3
  decide [1, 3] [4]
  check ((← get).events.contains (.decided id true ⟨2, 1⟩)) "wrong tally under the chair pro tem"
  send (.attendance 2 0 true)
  rejected (.preside 0 1) (.breach .chairSuccession)
  send (.preside 0 0)
  check ((← get).state.chair == 0) "the officer did not resume the chair"
  rejected (.advanceBusiness 2) (.breach .presidingOfficer)
  send (.preside 0 3)
  let _ ← move .adjourn 1 2
  decide [1, 2] [4]
  rejected (.preside 3 0) (.impossible .wrongPhase)
  rejected (.nextMeeting 9 { nextRegular := ⟨2026, 2, 15⟩, meeting := 1 } false)
    (.impossible .unknownMember)
  send (.nextMeeting 4 { nextRegular := ⟨2026, 2, 15⟩, meeting := 1 } false)
  check ((← get).state.chair == 0) "the chair did not return to the regular officer"
  check ((← get).events.filter (fun event => event matches .chairTaken _) ==
    [.chairTaken 2, .chairTaken 0, .chairTaken 3]) "wrong record of the chair"

/-- The presiding officer leaves the chair to debate, and does not resume it until the main
question is disposed of. -/
def relinquishChair : Scenario Unit := do
  start
  let main ← mainMotion
  let _ ← move (.primary main ⟨2, 1, ["museum"]⟩)
  rejected (.preside 1 1) (.breach .chairSuccession)
  rejected (.preside 0 0) (.impossible .duplicate)
  send (.requestFloor 4)
  send (.preside 0 4)
  check (!(← get).state.requests.contains 4) "the member in the chair still seeks the floor"
  rejected (.recognize 0 1) (.breach .presidingOfficer)
  floorFor 0
  send (.speak 0)
  send (.yieldFloor 0)
  rejected (.preside 0 0) (.breach .chairDebated)
  rejected (.preside 4 0) (.breach .chairDebated)
  floorFor 4
  rejected (.speak 4) (.breach .chairImpartial)
  send (.yieldFloor 4)
  send (.openVote 4)
  rejected (.preside 4 3) (.impossible .wrongPhase)
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.announce 4)
  -- The amendment is disposed of. The officer spoke while the main question was pending.
  rejected (.preside 0 0) (.breach .chairDebated)
  decide [1, 2] [3]
  check ((← get).state.pending.isEmpty) "the main question remained pending"
  send (.preside 0 0)
  check ((← get).state.chair == 0) "the officer did not resume the chair"

def rejectedPrefix : IO Unit := do
  let commands : List (Command wordDomain) :=
    [.attendance 0 0 true, .openMeeting 0, .unsupported "reconsider", .attendance 0 2 true]
  let inputs := commands.map fun command => ({ time := epoch, command } : Input wordDomain)
  match replay rules initial inputs with
  | .ok _ => throw (IO.userError "unsupported command accepted")
  | .error error =>
    unless error.index == 2 && error.error == .impossible .unsupported &&
        error.acceptedPrefix == inputs.take 2 && error.state.present == [0] do
      throw (IO.userError "replay failed to retain the correct accepted prefix")
    match replay rules initial error.acceptedPrefix with
    | .ok (state, events) =>
      unless state == error.state && events == error.events do
        throw (IO.userError "rejected suffix altered the accepted prefix")
    | .error _ => throw (IO.userError "accepted prefix was not replayable")
  IO.println "rejectedPrefix: ok"

def configuration : IO Unit := do
  match initializeAssembly wordDomain rules roster 0 calendar epoch committees with
  | .ok state => unless state == initial do throw (IO.userError "wrong initial state")
  | .error _ => throw (IO.userError "valid configuration rejected")
  for invalid in [initializeAssembly wordDomain { rules with quorum := 0 } roster 0 calendar epoch,
      initializeAssembly wordDomain rules (roster ++ roster) 0 calendar epoch,
      initializeAssembly wordDomain rules roster 0 calendar ⟨⟨2026, 2, 30⟩, 0⟩,
      initializeAssembly wordDomain rules roster 0 calendar ⟨today, 86400⟩,
      initializeAssembly wordDomain rules roster 0
        { calendar with nextRegular := ⟨2026, 13, 1⟩ } epoch,
      initializeAssembly wordDomain rules roster 0 calendar epoch
        [⟨7, "Finance Committee"⟩, ⟨7, "Audit Committee"⟩]] do
    match invalid with
    | .error .invalidConfiguration => pure ()
    | _ => throw (IO.userError "invalid configuration accepted")
  IO.println "configuration: ok"

-- This interpreter consumes raw commands through PolyFun's actual IFreeM monadic fold.
def scriptedInput (s : AssemblyState wordDomain) :
    StateT (List (Input wordDomain)) (Except String) (EnabledInput rules s) := do
  let inputs ← get
  let input :: rest := inputs | throw "script exhausted"
  set rest
  match checkInput rules s input with
  | .error error => throw s!"script rejected: {repr error}"
  | .ok input => pure input

def polyfunReplay : IO Unit := do
  let .ok (_, run) := amendment.run {} | throw (IO.userError "setup failed")
  let script := boundedScript rules run.inputs.length initial
  match (script.interpret scriptedInput).run run.inputs with
  | .error error => throw (IO.userError error)
  | .ok (result, remaining) =>
    unless result.1 == run.state && remaining.isEmpty do
      throw (IO.userError "PolyFun script diverged from replay")
  IO.println "polyfunReplay: ok"

def openHandler : IO Unit := do
  let setup : Scenario Unit := do
    start
    floorFor 1
    send (.propose 1 (.main ["plant", "trees"]))
  let .ok (_, run) := setup.run {} | throw (IO.userError "setup failed")
  let allowed := answerInput rules run.state run.now
    (m := Id) ⟨fun _ => pure ⟨⟨true, "human accepts"⟩⟩⟩
  let denied := answerInput rules run.state run.now
    (m := Id) ⟨fun _ => pure ⟨⟨false, "human rejects"⟩⟩⟩
  match allowed, denied with
  | .ok yes, .ok no =>
    unless yes.next.ruling.any (fun r => r.answer.allowed) &&
        no.next.ruling.any (fun r => !r.answer.allowed) do
      throw (IO.userError "handler responses were not recorded independently")
  | _, _ => throw (IO.userError "valid external reply rejected")
  IO.println "openHandler: ok"

/-- info: chair pro tem: 32 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "chair pro tem" chairProTem
/-- info: relinquished chair: 37 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "relinquished chair" relinquishChair
/-- info: empty poll: 15 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "empty poll" emptyPoll
/-- info: speech clock and interruption: 35 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "speech clock and interruption" speechClock
/-- info: quorum at decision: 28 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "quorum at decision" quorumAtDecision
/-- info: scoped closure: 42 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "scoped closure" scopedClosure
/-- info: failed closure: 27 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "failed closure" failedClosure
/-- info: appeal continuation: 37 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "appeal continuation" appealContinuation
/-- info: unfinished business: 46 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "unfinished business" unfinishedBusiness
/-- info: due business precedence: 32 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "due business precedence" duePrecedence
/-- info: recess across midnight: 19 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "recess across midnight" recessAcrossMidnight
/-- info: chair adjourns: 25 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "chair adjourns" chairAdjourns
/-- info: notes: 20 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "notes" notes
/-- info: approval: 25 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "approval" approval
/-- info: polyfunReplay: ok -/
#guard_msgs in
#eval polyfunReplay
/-- info: openHandler: ok -/
#guard_msgs in
#eval openHandler
/-- info: rejectedPrefix: ok -/
#guard_msgs in
#eval rejectedPrefix
/-- info: configuration: ok -/
#guard_msgs in
#eval configuration

end ParliamentTest.Edges

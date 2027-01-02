/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Scenarios

/-! # Steps recorded out of order -/

open Parliament ParliamentTest

@[expose] public section

namespace ParliamentTest.Irregular

/-- The chair states a motion that has no second, and the assembly adopts it. -/
def withoutSecond : Scenario Unit := do
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  rejected (.stateQuestion 0) (.breach .secondRequired)
  irregular (.stateQuestion 0) [.secondRequired]
  -- An override changes nothing for a step that is in order.
  irregular (.openVote 0) []
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  send (.announce 0)
  check ((← get).state.pending.isEmpty) "the motion remained pending"
  check ((← get).flags == [.secondRequired]) "wrong flags"

/-- The assembly loses its quorum and adopts a motion all the same. -/
def withoutQuorum : Scenario Unit := do
  start
  let id ← mainMotion
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)
  rejected (.openVote 0) (.breach .quorum)
  irregular (.openVote 0) [.quorum]
  send (.vote 1 .yes)
  send (.vote 2 .yes)
  rejected (.announce 0) (.breach .quorum)
  irregular (.announce 0) [.quorum]
  check ((← get).events.contains (.decided id true ⟨2, 0⟩)) "the decision was not recorded"
  check ((← get).flags == [.quorum, .quorum]) "wrong flags"

/-- The chair makes a motion without leaving the chair, and a member who has left votes. -/
def chairAndVoter : Scenario Unit := do
  start
  rejected (.propose 0 (.main ["fund", "the", "library"])) (.breach .chairImpartial)
  irregular (.propose 0 (.main ["fund", "the", "library"])) [.chairImpartial, .floorRequired]
  send (.second 1)
  send (.stateQuestion 0)
  send (.attendance 0 4 false)
  send (.openVote 0)
  send (.vote 1 .yes)
  send (.vote 2 .no)
  rejected (.vote 4 .yes) (.breach .voterEligible)
  irregular (.vote 4 .yes) [.voterEligible]
  send (.announce 0)
  check ((← get).events.any (· matches .decided _ true ⟨2, 1⟩)) "the vote was not counted"
  check ((← get).flags == [.chairImpartial, .floorRequired, .voterEligible]) "wrong flags"

/-- The chair declares the meeting adjourned while a question is pending. The record keeps the
breach, and the question is still pending when the adjourned meeting convenes. -/
def adjournedOverBusiness : Scenario Unit := do
  start
  let id ← mainMotion
  rejected (.declareAdjourned 0) (.breach .furtherBusiness)
  irregular (.declareAdjourned 0) [.furtherBusiness]
  check ((← get).state.phase == .adjourned) "the meeting was not adjourned"
  clock ⟨2026, 1, 16⟩
  send (.nextMeeting 0 { nextRegular := ⟨2026, 2, 15⟩, meeting := 1, session := 0 } false)
  check ((← get).state.pending.any (·.id == id)) "the pending question was lost"
  check ((← get).flags == [.furtherBusiness]) "wrong flags"

/-- No override records an act that the model cannot describe. -/
def limits : Scenario Unit := do
  start
  impossible (.unsupported "reconsider") .unsupported
  impossible (.second 1) .noQuestion
  impossible (.attendance 0 9 true) .unknownMember
  -- A member who is not present cannot be given a place in the queue for the floor.
  send (.attendance 0 4 false)
  rejected (.requestFloor 4) (.breach .memberPresent)
  let run ← get
  match step rules run.state ⟨run.now, .requestFloor 4, true⟩ with
  | .error (.impossible .invalidState) => pure ()
  | _ => throw "an absent member was queued for the floor"
  -- No override moves the clock backwards.
  clock today 100
  send (.attendance 0 4 true)
  clock today 50
  impossible (.attendance 0 4 false) .invalidTime
  check ((← get).flags.isEmpty) "a rejected input left a flag"

/-- info: without second: 16 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "without second" withoutSecond
/-- info: without quorum: 19 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "without quorum" withoutQuorum
/-- info: chair and voter: 17 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "chair and voter" chairAndVoter
/-- info: adjourned over business: 15 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "adjourned over business" adjournedOverBusiness
/-- info: limits: 10 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "limits" limits

end ParliamentTest.Irregular

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Scenarios

/-! # Votes that are announced without a record of each member's vote -/

open Parliament ParliamentTest

@[expose] public section

namespace ParliamentTest.Voting

/-- A voice vote: the chair declares the result, and no count is recorded. -/
def voiceVote : Scenario Unit := do
  start
  let id ← mainMotion
  rejected (.declare 0 true) (.impossible .wrongPhase)
  send (.openVote 0)
  rejected (.declare 1 true) (.breach .presidingOfficer)
  send (.declare 0 true)
  check ((← get).events.contains (.declared id true none)) "the declaration was not recorded"
  check ((← get).state.pending.isEmpty && (← get).state.phase == .business)
    "the declared vote did not dispose of the motion"

/-- A counted vote is announced by the number on each side, and the count decides it. -/
def countedVote : Scenario Unit := do
  start
  let id ← mainMotion
  send (.openVote 0)
  -- Five voting members are present, so six votes cannot have been counted.
  impossible (.count 0 ⟨4, 2⟩) .invalidTally
  send (.count 0 ⟨2, 3⟩)
  check ((← get).events.contains (.declared id false (some ⟨2, 3⟩)))
    "the count did not defeat the motion"
  check (← get).state.pending.isEmpty "the defeated motion remained pending"

/-- A count is held to the vote that the motion requires. Three votes to two do not order the
previous question, and four to one do. -/
def twoThirdsCount : Scenario Unit := do
  start
  let main ← mainMotion
  let first ← move (.previousQuestion main)
  send (.openVote 0)
  send (.count 0 ⟨3, 2⟩)
  check ((← get).events.contains (.declared first false (some ⟨3, 2⟩)))
    "a majority ordered the previous question"
  let again ← move (.previousQuestion main)
  send (.openVote 0)
  send (.count 0 ⟨4, 1⟩)
  check ((← get).events.contains (.declared again true (some ⟨4, 1⟩)))
    "two thirds did not order the previous question"
  send (.openVote 0)
  send (.declare 0 true)

/-- Recorded votes and an announced result are not mixed, and a result that is declared without
a quorum is recorded only with an override. -/
def announcedLimits : Scenario Unit := do
  start
  let _ ← mainMotion
  send (.openVote 0)
  send (.vote 1 .yes)
  impossible (.declare 0 true) .votesRecorded
  impossible (.count 0 ⟨3, 1⟩) .votesRecorded
  send (.vote 2 .yes)
  send (.announce 0)
  let _ ← move (.main ["pave", "the", "road"])
  send (.openVote 0)
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)
  rejected (.declare 0 true) (.breach .quorum)
  -- Three voting members remain, so a count of four is still impossible.
  impossible (.count 0 ⟨3, 1⟩) .invalidTally
  irregular (.declare 0 true) [.quorum]

/-- info: voice vote: 15 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "voice vote" voiceVote
/-- info: counted vote: 15 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "counted vote" countedVote
/-- info: two-thirds count: 29 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "two-thirds count" twoThirdsCount
/-- info: announced limits: 26 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "announced limits" announcedLimits

end ParliamentTest.Voting

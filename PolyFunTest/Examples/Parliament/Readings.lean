/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Scenarios

/-! # Strict, lenient and propositional readings of one rule program -/

open Parliament ParliamentTest

@[expose] public section

namespace ParliamentTest.Readings

/-- A proposal that has no second, in a meeting that has since lost its quorum. -/
def unsecondedWithoutQuorum : Scenario Unit := do
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)

/-- Enforce the quorum, record a missing second, and leave the other rules enforced. -/
def flagSeconds : Policy
  | .secondRequired => .flag
  | _ => .enforce

/-- A small board's choice: motions need no second. -/
def smallBoard : Rules := { rules with notInForce := [.secondRequired] }

def expect (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"readings: {name}")

def readings : IO Unit := do
  let .ok (_, run) := unsecondedWithoutQuorum.run {} | throw (IO.userError "setup failed")
  let s := run.state
  let state : Input wordDomain := { time := run.now, command := .stateQuestion 0 }
  let program := Procedure.procedure rules s state
  -- The strict reading stops at the first breach. `breaches` lists both.
  expect "strict" (match step rules s state with
    | .error rejection => rejection == .breach .secondRequired
    | .ok _ => false)
  expect "breaches" (breaches rules s state == [.secondRequired, .quorum])
  -- With nothing enforced the question is stated, and both breaches are on the record.
  expect "audit" (match program.read Policy.audit with
    | (.ok (next, _), flags) =>
      next.pending.length == 1 && flags == [.secondRequired, .quorum]
    | _ => false)
  -- A breach recorded before the reading is rejected stays on the record.
  expect "flag then enforce" (match program.read flagSeconds with
    | (.error rejection, flags) => rejection == .breach .quorum && flags == [.secondRequired]
    | _ => false)
  -- A rule that is not in force leaves no record, and the strict reading passes it.
  let relaxed := Procedure.procedure smallBoard s state
  expect "not in force" (match relaxed.read Policy.audit with
    | (.ok _, flags) => flags == [.quorum]
    | _ => false)
  expect "restricted" (relaxed.evaluate matches .error (.breach .quorum))
  -- A rule that is not optional applies whatever the assembly lists.
  let lawless : Rules := { rules with notInForce := RuleCode.all }
  expect "always in force" (RuleCode.all.filter (!lawless.applies ·) ==
    [.floorRequired, .floorOccupied, .chairImpartial, .secondRequired, .speechLimit,
      .rightToDebate, .chairVote])
  expect "names" (RuleCode.all.all fun code => RuleCode.ofName? code.name == some code)
  -- No policy passes an impossibility. Member 3 has left, and the chair has not yet dealt with
  -- the motion that is waiting.
  let again : Input wordDomain :=
    { time := run.now, command := .propose 3 (.main ["pave", "the", "road"]) }
  expect "impossible" (match (Procedure.procedure rules s again).read Policy.audit with
    | (.error rejection, flags) =>
      rejection == .impossible .judgmentRequired && flags == [.memberPresent]
    | _ => false)
  -- A rejection names its rule and cites it.
  expect "describe" ((Rejection.breach .secondRequired).describe ==
    "out of order: a motion needs a second before the chair states it \
      [second-required, RONR 4:9-14]")
  IO.println "readings: ok"

/-- Times print and parse in one fixed form. -/
def times : IO Unit := do
  let evening : Instant := ⟨⟨2026, 1, 5⟩, 68700⟩
  expect "iso" (evening.iso == "2026-01-05T19:05:00")
  expect "clock" (evening.clock == "19:05")
  expect "clock seconds" ({ evening with second := 68709 }.clock == "19:05:09")
  expect "minutes" (Instant.ofIso? "2026-01-05T19:05" == some evening)
  expect "seconds" (Instant.ofIso? "2026-01-05T19:05:09" == some ⟨⟨2026, 1, 5⟩, 68709⟩)
  let last : Instant := ⟨⟨2026, 12, 31⟩, 86399⟩
  expect "round trip" (Instant.ofIso? last.iso == some last)
  expect "hour" (Instant.ofIso? "2026-01-05T24:00").isNone
  expect "minute" (Instant.ofIso? "2026-01-05T19:60").isNone
  expect "separator" (Instant.ofIso? "2026-01-05 19:05").isNone
  expect "date" (Date.ofIso? "2026-02-15" == some ⟨2026, 2, 15⟩)
  expect "date form" (Date.ofIso? "15/02/2026").isNone
  IO.println "times: ok"

/-- info: readings: ok -/
#guard_msgs in
#eval readings

/-- info: times: ok -/
#guard_msgs in
#eval times

/-- The reading as a proposition needs no handler. A second that is in order comes from a member
who is present and is not the chair, and it leaves the proposal seconded by that member. -/
example (s : AssemblyState wordDomain) (actor : MemberId)
    (result : Procedure.Result wordDomain) (h : (Procedure.second s actor).Derives result) :
    s.isPresent actor = true ∧ actor ≠ s.chair ∧
      ∃ q, s.proposal = some q ∧ result.1.proposal = some { q with seconder := some actor } := by
  obtain ⟨present, -, notChair, q, proposal, -, -, rfl⟩ :
      s.isPresent actor = true ∧ s.phase = .business ∧ actor ≠ s.chair ∧
        ∃ q, s.proposal = some q ∧ actor ≠ q.maker ∧ q.seconder = none ∧
          ({ s with proposal := some { q with seconder := some actor } },
            [Event.seconded q.id actor]) = result := by
    simpa [Procedure.second, Procedure.member, Procedure.business] using h
  exact ⟨present, notChair, q, proposal, rfl⟩

end ParliamentTest.Readings

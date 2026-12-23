/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Examples.Parliament.Scenarios
meta import PolyFunTest.Examples.Parliament.Scenarios

/-! # Assemblies that do not apply every rule of order -/

open Parliament ParliamentTest

@[expose] public section

namespace ParliamentTest.Relaxed

/-- The rules of a small board: no seconds, no limit on speeches, and a chair who moves, debates
and votes. Its record does not track recognition. -/
def boardRules : Rules :=
  { rules with notInForce := [.secondRequired, .speechLimit, .chairImpartial, .chairVote,
      .floorRequired, .floorOccupied, .rightToDebate] }

/-- Check that an assembly that applies every rule rejects the command for this breach. -/
def strictly (command : Command wordDomain) (expected : RuleCode) : Scenario Unit := do
  let run ← get
  match step rules run.state { time := run.now, command } with
  | .error (.breach code) =>
    check (code == expected) s!"expected {repr expected}, got {repr code}"
  | _ => throw s!"expected an assembly that applies every rule to find {repr expected}"

/-- The chair moves a motion, states it without a second, and votes on it. -/
def smallBoard : Scenario Unit := do
  under boardRules
  start
  strictly (.propose 0 (.main ["buy", "a", "projector"])) .chairImpartial
  send (.propose 0 (.main ["buy", "a", "projector"]))
  approve
  strictly (.stateQuestion 0) .secondRequired
  send (.stateQuestion 0)
  send (.openVote 0)
  for member in [0, 1, 2] do send (.vote member .yes)
  send (.vote 3 .no)
  strictly (.announce 0) .chairVote
  send (.announce 0)
  check ((← get).events.any (· matches .decided _ true ⟨3, 1⟩)) "the motion was not adopted"
  check ((← get).flags.isEmpty) "a rule that is not in force was flagged"

/-- An override flags only the rules that the assembly applies. -/
def relaxedOverride : Scenario Unit := do
  under { rules with notInForce := [.secondRequired] }
  start
  floorFor 1
  send (.propose 1 (.main ["plant", "trees"]))
  approve
  send (.attendance 0 3 false)
  send (.attendance 0 4 false)
  rejected (.stateQuestion 0) (.breach .quorum)
  irregular (.stateQuestion 0) [.quorum]

/-- Taking the limit on speeches out of force gives a member who has spoken twice the right to
debate again. The question is then not put while that member seeks the floor. An assembly that
applies the limit puts it. -/
def unlimitedDebate : Scenario Unit := do
  under { rules with notInForce := [.speechLimit] }
  start
  let _ ← mainMotion
  for _ in [0, 1] do
    floorFor 1
    send (.speak 1)
    send (.yieldFloor 1)
  send (.requestFloor 1)
  let run ← get
  check (step rules run.state { time := run.now, command := .openVote 0 } matches .ok _)
    "an assembly that applies the limit did not put the question"
  rejected (.openVote 0) (.breach .rightToDebate)
  send (.recognize 0 1)
  strictly (.speak 1) .speechLimit
  send (.speak 1)
  send (.yieldFloor 1)
  adopt

/-- Only an optional rule can be taken out of force. -/
def configuration : IO Unit := do
  let assemble (rules : Rules) :=
    initializeAssembly wordDomain rules roster 0 calendar epoch committees
  unless assemble boardRules matches .ok _ do
    throw (IO.userError "the rules of a small board were refused")
  unless assemble { rules with notInForce := [.secondRequired, .quorum] } matches
      .error .invalidConfiguration do
    throw (IO.userError "the quorum was taken out of force")
  IO.println "configuration: ok"

/-- info: small board: 18 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "small board" smallBoard
/-- info: relaxed override: 16 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "relaxed override" relaxedOverride
/-- info: unlimited debate: 32 accepted inputs; replay agrees -/
#guard_msgs in
#eval runScenario "unlimited debate" unlimitedDebate
/-- info: configuration: ok -/
#guard_msgs in
#eval configuration

end ParliamentTest.Relaxed

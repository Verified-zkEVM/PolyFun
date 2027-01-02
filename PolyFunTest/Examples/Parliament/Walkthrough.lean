/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament
meta import Examples.Parliament

/-! # Nonempty paths and handler instrumentation of the actual meeting application -/

public section

namespace ParliamentTest.Walkthrough

open Parliament Parliament.App Parliament.Walkthrough

/-- Exercise the bridges on an accepted command and a real application effect sequence. -/
def checkBridges : IO Unit := do
  let config := exampleConfiguration
  let .ok journal := config.start | throw (IO.userError "invalid initial configuration")
  let command := Command.attendance 0 1 true
  let .ok input := checkInput config.rules journal.state { time := config.epoch, command }
    | throw (IO.userError "attendance should be accepted")
  let path := MeetingPath.cons input (MeetingPath.nil input.next)
  let orbit := toPrefix path
  unless orbit.last == input.next &&
      orbit.events inputLabel == [{ time := config.epoch, command }] &&
      (orbit.events receiptLabel).flatten == input.events do
    throw (IO.userError "generic prefix lost a domain observation")
  let backend : Memory := { actions := [.enter [command], .quit] }
  let ((result, log), final) :=
    (((application config).runChunk (loggedHandler config) 100 (.ready journal)).run).run backend
  let .done exit := result | throw (IO.userError "instrumented application did not finish")
  unless exit.code == 0 && final.persistCount == 1 && final.publishCount == 1 &&
      log == [.read, .clock, .persist, .tell, .read, .publish, .tell] do
    throw (IO.userError "instrumentation changed or lost an application interaction")
  let ((failure, failedLog), failed) :=
    (((application config).runChunk (loggedHandler config) 100 (.ready journal)).run).run
      { backend with failPersistAt := some 1 }
  let .done exit := failure | throw (IO.userError "failed instrumented application did not stop")
  unless exit.code == 1 && exit.journal.state.revision == 0 && failed.persistCount == 1 &&
      failedLog == [.read, .clock, .persist, .tell] do
    throw (IO.userError "instrumentation changed failure behavior")
  -- The same machine and the same scripted console, with the handler of the clock replaced.
  let later : Instant := { config.epoch with second := config.epoch.second + 600 }
  let scripted : Memory := { backend with times := [config.epoch] }
  let stamped (handler : PFunctor.Handler (StateM Memory) (Effects config)) :
      IO (List Instant × Memory) := do
    let (result, final) := ((application config).runChunk handler 100 (.ready journal)).run scripted
    let .done exit := result | throw (IO.userError "application did not finish")
    pure (exit.journal.history.inputs.map (·.time), final)
  let (own, ownMemory) ← stamped (memoryHandler config)
  let (replaced, replacedMemory) ← stamped (memoryHandlerAt config later)
  unless own == [config.epoch] && replaced == [later] &&
      ownMemory.times == [] && replacedMemory.times == [config.epoch] &&
      ownMemory.messages.length == replacedMemory.messages.length &&
      ownMemory.exports.length == 1 && replacedMemory.exports.length == 1 do
    throw (IO.userError "replacing the clock changed more than the time of an input")
  IO.println "checkBridges: ok"

/-- info: checkBridges: ok -/
#guard_msgs in
#eval checkBridges

end ParliamentTest.Walkthrough

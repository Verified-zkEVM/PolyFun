/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.IO.AppendLog
public import Examples.IO.Clock
meta import Examples.IO.AppendLog
meta import Examples.IO.Clock

/-!
# An append-only log and a clock held in memory

The log handler in `StateM` records appends in order, and a refusing log answers with an error
and keeps its entries. The deterministic clock advances by one second at each reading. The file
handler rejects entries that cannot round-trip through JSON and files with a partial last line.
After a failed append, it accepts more entries only if it can confirm the earlier contents.
-/

public section

namespace PolyFunTest.IO

open Examples.IO

/-- Record two entries, then read the log. -/
def recordTwo : PFunctor.FreeM (AppendLog Nat) (List Nat) := do
  let _ ← AppendLog.append 1
  let _ ← AppendLog.append 2
  AppendLog.read

example : (recordTwo.liftM logMemoryHandler).run {} = (([1, 2], ⟨[1, 2], false⟩) : Id _) := rfl

example : (recordTwo.liftM logMemoryHandler).run ⟨[0], true⟩ =
    (([0], ⟨[0], true⟩) : Id _) := rfl

/-- Read the clock twice. -/
def readTwice : PFunctor.FreeM Clock (Std.Time.Timestamp × Std.Time.Timestamp) := do
  return (← Clock.now, ← Clock.now)

example (time : Std.Time.Timestamp) :
    (readTwice.liftM clockMemoryHandler).run time =
      (((time, time + (1 : Std.Time.Second.Offset)),
        time + (1 : Std.Time.Second.Offset) + (1 : Std.Time.Second.Offset)) : Id _) := rfl

/-- An entry type with two fields, to exercise the line format. -/
structure Visit where
  /-- Who visited. -/
  who : String
  /-- How many times. -/
  count : Nat
  deriving DecidableEq, Lean.ToJson, Lean.FromJson

/-- Check the line format of the file handler. -/
def lineChecks : IO Unit := do
  let visit : Visit := ⟨"Ada \"the first\"\nLovelace", 3⟩
  unless (AppendLog.decodeLine (AppendLog.encodeLine visit)).toOption == some visit do
    throw (IO.userError "an entry did not decode from its own line")
  unless !(AppendLog.encodeLine visit).contains '\n' do
    throw (IO.userError "an entry was encoded on more than one line")
  unless (AppendLog.decodeLine (ε := Visit) "{\"who\":").toOption.isNone do
    throw (IO.userError "a damaged line was decoded")
  IO.println "append log lines: ok"

/-- info: append log lines: ok -/
#guard_msgs in
#eval lineChecks

/-- Check the file handler on a file in a temporary directory. -/
def fileChecks : IO Unit := IO.FS.withTempDir fun dir ↦ do
  let path := dir / "visits.jsonl"
  let visits : List Visit := [⟨"Ada", 1⟩, ⟨"Grace\nHopper", 2⟩]
  let log ← AppendLog.openFile (ε := Visit) path
  for visit in visits do
    let answer : Except String Unit ← log (.append visit)
    unless answer.isOk do throw (IO.userError "an append failed")
  unless (← AppendLog.load (ε := Visit) path) == visits do
    throw (IO.userError "the entries did not read back in order")
  let size := (← path.metadata).byteSize.toNat
  IO.FS.withFile path .append fun handle ↦ handle.putStr "{\"who\":\"Al"
  if (← (AppendLog.load (ε := Visit) path).toBaseIO).isOk then
    throw (IO.userError "a partial line was loaded")
  AppendLog.cutBack path size
  let reopened ← AppendLog.openFile (ε := Visit) path
  let answer : List Visit ← reopened .read
  unless answer == visits do
    throw (IO.userError "the file was not cut back to its whole lines")
  -- A bare number parses as JSON even when a partial write lost its final newline.
  let counts := dir / "counts.jsonl"
  IO.FS.writeFile counts "1"
  if (← (AppendLog.openFile (ε := Nat) counts).toBaseIO).isOk then
    throw (IO.userError "opening an unterminated record would join it to the next append")
  IO.FS.writeFile counts "1\r\n"
  let counter ← AppendLog.openFile (ε := Nat) counts
  let status : Except String Unit ← counter (.append 2)
  unless status.isOk && (← AppendLog.load (ε := Nat) counts) == [1, 2] do
    throw (IO.userError "the two numbers did not remain separate")
  -- Both `some none` and `none` encode as JSON null, which decodes to `none`.
  let options := dir / "options.jsonl"
  let recorder ← AppendLog.openFile (ε := Option (Option Nat)) options
  let rejected : Except String Unit ← recorder (.append (some none))
  let entries : List (Option (Option Nat)) ← recorder .read
  unless !rejected.isOk && entries.isEmpty && !(← options.pathExists) do
    throw (IO.userError "a lossy encoding changed the log")
  let accepted : Except String Unit ← recorder (.append none)
  unless accepted.isOk && (← AppendLog.load (ε := Option (Option Nat)) options) == [none] do
    throw (IO.userError "a rejected entry prevented a later valid append")
  -- Make both writing and checking the file fail. Restoring the path alone cannot
  -- tell the handler what happened to the failed write.
  let blocked := dir / "blocked"
  let unavailable ← AppendLog.openFile (ε := Nat) blocked
  IO.FS.createDir blocked
  let first : Except String Unit ← unavailable (.append 1)
  IO.FS.removeDir blocked
  let second : Except String Unit ← unavailable (.append 2)
  let kept : List Nat ← unavailable .read
  unless !first.isOk && !second.isOk && kept.isEmpty && !(← blocked.pathExists) do
    throw (IO.userError "the handler continued after an unverified write")
  IO.println "append log file: ok"

/-- info: append log file: ok -/
#guard_msgs in
#eval fileChecks

end PolyFunTest.IO

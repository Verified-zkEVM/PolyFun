/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.IO.Storage
public import PolyFun.PFunctor.Free.Basic
public import PolyFun.PFunctor.Handler
public import Lean.Data.Json
public import Std.Sync.Mutex

/-!
# An append-only log as a polynomial interface

An application that keeps its state as a list of recorded entries talks to that list through the
interface `Examples.IO.AppendLog`. A program can append one entry or read every entry in the
order of recording. An append answers with an explicit failure, so a program acknowledges an
entry only after the log accepted it.

The same program runs against a list held in `StateM` and against a file. Each JSON record
ends in a newline. The file handler checks, before it writes a line, that the line decodes
to an entry with the same encoding. It flushes each line, which does not prove durability
after a loss of power. If a write fails, the handler tries to cut the file back to its
earlier length.

## Main definitions

* `Examples.IO.AppendLog`: the interface, with requests `AppendLogOp.append` and
  `AppendLogOp.read`.
* `Examples.IO.AppendLog.append`, `Examples.IO.AppendLog.read`: the one-request programs.
* `Examples.IO.LogMemory`, `Examples.IO.logMemoryHandler`: the log held in memory in `StateM`,
  with a flag that makes it refuse appends.
* `Examples.IO.AppendLog.encodeLine`, `Examples.IO.AppendLog.decodeLine`: the line format.
* `Examples.IO.AppendLog.openFile`: the log as a file, guarded by a mutex.

## Main statements

* `Examples.IO.logMemoryHandler_read_run`: a read answers with the recorded entries and keeps
  the state.
* `Examples.IO.logMemoryHandler_append_run`,
  `Examples.IO.logMemoryHandler_append_run_refusing`: an append adds the entry at the end, and a
  refusing log answers with an error and keeps the state.
-/

@[expose] public section

namespace Examples.IO

open System

/-- The requests of an append-only log with entries in `ε`. -/
inductive AppendLogOp (ε : Type) where
  /-- Record one entry after every entry already recorded. -/
  | append (entry : ε)
  /-- Ask for every recorded entry, oldest first. -/
  | read

/-- The append-only log interface. An append answers `Except.ok ()` when the log recorded the
entry and `Except.error` with a reason when it did not. A read answers with the recorded
entries, oldest first. -/
def AppendLog (ε : Type) : PFunctor where
  A := AppendLogOp ε
  B
    | .append _ => Except String Unit
    | .read => List ε

namespace AppendLog

variable {ε : Type}

/-- Ask the log to record `entry`. -/
def append (entry : ε) : PFunctor.FreeM (AppendLog ε) (Except String Unit) :=
  PFunctor.FreeM.lift (P := AppendLog ε) (.append entry)

/-- Ask the log for every recorded entry, oldest first. -/
def read : PFunctor.FreeM (AppendLog ε) (List ε) :=
  PFunctor.FreeM.lift (P := AppendLog ε) .read

end AppendLog

/-- The state of a log held in memory. -/
structure LogMemory (ε : Type) where
  /-- The recorded entries, oldest first. -/
  entries : List ε := []
  /-- Whether the log refuses every append, as a full disk does. -/
  refusing : Bool := false

/-- The log held in memory, in `StateM`. A read answers with the recorded entries. An append
adds the entry at the end and answers `Except.ok ()`, unless the state is refusing: then the
append answers with an error and keeps the state. A test sets `LogMemory.refusing` to check
what a program does when the log fails. -/
@[simps -isSimp]
def logMemoryHandler {ε : Type} : PFunctor.Handler (StateM (LogMemory ε)) (AppendLog ε) where
  toFun
    | .read => return (← get).entries
    | .append entry => do
      if (← get).refusing then
        return .error "the log refused the entry"
      else
        modify fun state ↦ { state with entries := state.entries ++ [entry] }
        return .ok ()

/-- A read answers with the recorded entries and keeps the state. -/
@[simp]
theorem logMemoryHandler_read_run {ε : Type} (state : LogMemory ε) :
    (logMemoryHandler .read).run state = pure (state.entries, state) := rfl

/-- An append to a log that is not refusing answers `Except.ok ()` and adds the entry at the
end. -/
@[simp]
theorem logMemoryHandler_append_run {ε : Type} (entries : List ε) (entry : ε) :
    (logMemoryHandler (.append entry)).run ⟨entries, false⟩ =
      pure (.ok (), ⟨entries ++ [entry], false⟩) := rfl

/-- An append to a refusing log answers with an error and keeps the state. -/
@[simp]
theorem logMemoryHandler_append_run_refusing {ε : Type} (entries : List ε) (entry : ε) :
    (logMemoryHandler (.append entry)).run ⟨entries, true⟩ =
      pure (.error "the log refused the entry", ⟨entries, true⟩) := rfl

namespace AppendLog

variable {ε : Type}

/-- The line that records `entry` in a file: its JSON value on one line. -/
def encodeLine [Lean.ToJson ε] (entry : ε) : String :=
  (Lean.toJson entry).compress

/-- Read one line of a log file as an entry. -/
def decodeLine [Lean.FromJson ε] (line : String) : Except String ε :=
  Lean.Json.parse line >>= Lean.fromJson?

/-- Read the entries in order. A missing file is an empty log. Each record must end with
a newline. Even a valid JSON value can be the prefix of a longer one, and a later append
would join the two records. -/
def load [Lean.FromJson ε] (path : FilePath) : IO (List ε) := do
  unless ← path.pathExists do return []
  let contents ← IO.FS.readFile path
  let lines := contents.lines.toList
  unless contents.isEmpty || contents.back == '\n' do
    throw (IO.userError s!"{path}:{lines.length}: missing newline at end of record")
  lines.zipIdx.mapM fun (line, index) ↦
    match decodeLine line.copy with
    | .ok entry => pure entry
    | .error error => throw (IO.userError s!"{path}:{index + 1}: {error}")

/-- Cut the file at `path` back to its first `size` bytes. -/
def cutBack (path : FilePath) (size : Nat) : IO Unit :=
  IO.FS.withFile path .readWrite fun handle ↦ do
    let _ ← handle.read size.toUSize
    handle.truncate

/-- Append one record and flush it. The caller must start with an empty file or a log that
ends in a newline. The write happens only if the record decodes to an entry with the same
encoding. A write can stop partway, for example on a full disk. The handler then cuts the file
back to its earlier length. If that also fails, `load` rejects an unterminated line. -/
def writeLine [Lean.ToJson ε] [Lean.FromJson ε] (path : FilePath) (entry : ε) : IO Unit := do
  let line := encodeLine entry
  match decodeLine (ε := ε) line with
  | .ok decoded =>
    unless encodeLine decoded == line do
      throw (IO.userError "the entry does not decode to itself")
  | .error error => throw (IO.userError s!"the entry does not decode: {error}")
  let size ← if ← path.pathExists then (·.byteSize.toNat) <$> path.metadata else pure 0
  try
    IO.FS.withFile path .append fun handle ↦ do
      handle.putStr (line ++ "\n")
      handle.flush
  catch error =>
    cutBack path size
    throw error

/-- Answer one request against the file at `path` and the entries held in `state`. The mutex
is held for the whole request, so the file and the held entries change together and concurrent
appends are recorded one after another. An append that fails to write answers with the error
and keeps the held entries. `writeLine` says what then happens to the file. -/
def fileStep [Lean.ToJson ε] [Lean.FromJson ε] (path : FilePath)
    (state : Std.Mutex (List ε)) : (request : AppendLogOp ε) → IO ((AppendLog ε).B request)
  | .read => state.atomically get
  | .append entry => Storage.attempt <| state.atomically do
    writeLine path entry
    modify (· ++ [entry])

/-- Open the log file at `path` and return a handler in `IO` for it. The entries are read once,
when the log is opened, and are then held in memory. Only one process may have a given file
open: hold `Examples.IO.Storage.withLock` on a neighbouring lock file for as long as the
handler is in use. -/
def openFile [Lean.ToJson ε] [Lean.FromJson ε] (path : FilePath) :
    IO (PFunctor.Handler IO (AppendLog ε)) := do
  let state ← Std.Mutex.new (← load path)
  return { toFun := fileStep path state }

end AppendLog

end Examples.IO

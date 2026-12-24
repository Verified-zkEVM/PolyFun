/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.App.Terminal
public import PolyFun.PFunctor.Dynamical.DynComputation.IO
public import PolyFun.PFunctor.Handler.Sum

/-! # IO interpretation, verified readback, and single-writer storage -/

@[expose] public section

namespace Parliament.App

open System

/-- Convert IO exceptions into the explicit response type of application effects. -/
def attempt {α : Type} (action : IO α) : IO (Except String α) := do
  try return .ok (← action)
  catch error => return .error error.toString

/-- Write, flush, and check the exact UTF-8 payload observed through the filesystem backend. -/
def writeChecked (path : FilePath) (payload : String) : IO Unit := do
  IO.FS.withFile path .write fun handle => do
    handle.write payload.toUTF8
    handle.flush
  let actual ← IO.FS.readBinFile path
  unless actual == payload.toUTF8 do
    throw (IO.userError s!"readback mismatch: {path}")

/-- Set aside the published drafts of revisions later than `revision`, the last revision of the
journal. Such a draft was published before its revision was taken back. It is renamed, and it is
never deleted or overwritten. A later draft at the same revision can then be published under the
name of that revision. -/
def setAsideExports (directory : FilePath) (revision : Nat) : IO Unit := do
  let exports := directory / "exports"
  unless ← exports.pathExists do return
  for entry in ← exports.readDir do
    let name := entry.fileName
    if name.startsWith "rev-" then
      if let some number := (name.drop 4).toString.toNat? then
        if revision < number then
          let mut target := exports / s!"taken-back-{name}"
          let mut copy := 1
          while ← target.pathExists do
            copy := copy + 1
            target := exports / s!"taken-back-{name}-{copy}"
          IO.FS.rename entry.path target

/-- Persist a complete journal by replacing its name only after staging and readback succeed.
Drafts of revisions later than its last are then set aside. -/
def persistJournal (directory : FilePath) (wire : WireJournal) : IO Unit := do
  let staging := directory / "journal.json.pending"
  writeChecked staging (encodeJson wire)
  IO.FS.rename staging (directory / "journal.json")
  setAsideExports directory wire.inputs.length

/-- Read both immutable export files and compare their exact bytes with the certified payload. -/
def checkExport {rules : Rules} {metadata : Metadata} {journal : Journal wordDomain rules}
    (directory : FilePath) (payload : Artifacts metadata journal) : IO Unit := do
  let markdown ← IO.FS.readBinFile (directory / "minutes.md")
  let json ← IO.FS.readBinFile (directory / "minutes.json")
  unless markdown == payload.markdown.toUTF8 && json == payload.json.toUTF8 do
    throw (IO.userError "export payload mismatch")

/-- Publish matching JSON and Markdown together under an immutable revision directory. -/
def publishArtifacts {rules : Rules} {metadata : Metadata} (directory : FilePath)
    (journal : Journal wordDomain rules) (payload : Artifacts metadata journal) : IO Unit := do
  let exports := directory / "exports"
  IO.FS.createDirAll exports
  let destination := exports / s!"rev-{journal.state.revision}"
  if ← destination.pathExists then
    checkExport destination payload
    return
  let staging := exports / s!".pending-{journal.state.revision}"
  IO.FS.createDirAll staging
  writeChecked (staging / "minutes.md") payload.markdown
  writeChecked (staging / "minutes.json") payload.json
  checkExport staging payload
  IO.FS.rename staging destination
  checkExport destination payload

/-- Answer the console at the terminal. -/
@[simps -isSimp]
def consoleIO (names : Directory) (session : Terminal.Session) :
    PFunctor.Handler IO ConsoleSig where
  toFun ask := match ask with
    | .read state => attempt (Terminal.readAction session state)
    | .judge request => attempt (Terminal.judgment names request)
    | .tell text => attempt (Terminal.print (text ++ "\n"))

/-- Read the time that the operator set, or else the clock of this machine. -/
@[simps -isSimp]
def clockIO (clock : Terminal.Clock) : PFunctor.Handler IO ClockSig where
  toFun _ := attempt (Terminal.now clock)

/-- Write the journal and publish the minutes in a directory. -/
@[simps -isSimp]
def storeIO (config : Configuration) (directory : FilePath) :
    PFunctor.Handler IO (StoreSig config) where
  toFun write := match write with
    | .persist journal => attempt (persistJournal directory (snapshot config journal))
    | .publish journal payload => attempt (publishArtifacts directory journal payload)

/-- Execute the polynomial operations through real Lean IO: the sum of the terminal, the clock
and the directory. -/
def ioHandler (config : Configuration) (directory : FilePath) (session : Terminal.Session) :
    PFunctor.Handler IO (Effects config) :=
  consoleIO config.directory session + clockIO session.clock + storeIO config directory

/-- Hold a separate lock inode while the journal name is atomically replaced. -/
def withWriter {α : Type} (directory : FilePath) (action : IO α) : IO α :=
  IO.FS.withFile (directory / "meeting.lock") .append fun handle => do
    unless ← handle.tryLock do throw (IO.userError "another writer holds this meeting directory")
    try action finally handle.unlock

/-- Load and parse the versioned journal; its restore operation subsequently checks every
command. -/
def readJournal (path : FilePath) : IO WireJournal := do
  match decodeJson (← IO.FS.readFile path) with
  | .ok wire => return wire
  | .error error => throw (IO.userError ("journal parse failed: " ++ error))

/-- Reconstruct a typed journal or report where an input is rejected. -/
def restoreJournal (wire : WireJournal) : IO (Journal wordDomain wire.config.rules) := do
  match wire.restore with
  | .ok journal => return journal
  | .error error => throw (IO.userError error)

/-- Run the real application through the reusable resumable IO driver. -/
def runTerminal (config : Configuration) (directory : FilePath)
    (journal : Journal wordDomain config.rules) : IO UInt32 := do
  let session : Terminal.Session := ⟨← IO.mkRef none, ← IO.mkRef none, ← IO.mkRef []⟩
  let result ← (application config).runIO (ioHandler config directory session) (.ready journal)
  return result.code

end Parliament.App

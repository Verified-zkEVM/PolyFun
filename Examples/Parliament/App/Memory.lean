/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.App.Machine
public import PolyFun.PFunctor.Handler.Sum

/-! # In-memory effect backend with explicit failure injection

`Memory` is the state of the backend. Each of the three interfaces of `Effects` has a handler
of its own over it, and `memoryHandler` is their sum. -/

@[expose] public section

namespace Parliament.App

/-- Stored output at one immutable source revision. -/
structure MemoryExport where
  /-- Source revision used as the publication identity. -/
  revision : Nat
  /-- Human-readable payload. -/
  markdown : String
  /-- Structured payload. -/
  json : String
  deriving DecidableEq

/-- Deterministic backend state, with faults corresponding to observable IO failure boundaries. -/
structure Memory where
  /-- Operator actions remaining; exhaustion behaves as terminal EOF. -/
  actions : List Action := []
  /-- External ruling replies; exhaustion cancels the judgment prompt. -/
  rulings : List Ruling := []
  /-- Clock readings remaining. When none remain the clock reads the configured start time. -/
  times : List Instant := []
  /-- Make every clock reading fail. -/
  failClock : Bool := false
  /-- Last stored journal bytes represented as a UTF-8 string. -/
  journal : Option String := none
  /-- Immutable published payloads. -/
  exports : List MemoryExport := []
  /-- Published payloads of revisions that were taken back afterwards. -/
  setAside : List MemoryExport := []
  /-- Diagnostics issued by the state machine. -/
  messages : List String := []
  /-- Persistence attempts, including failed attempts. -/
  persistCount : Nat := 0
  /-- Publication attempts, including failed attempts. -/
  publishCount : Nat := 0
  /-- Fail this one-based persistence attempt. -/
  failPersistAt : Option Nat := none
  /-- Model a persistence failure after the backend may already have replaced the file. -/
  failAfterWrite : Bool := false
  /-- Reject publications before storing their payloads. -/
  failPublish : Bool := false
  /-- Simulate a readback mismatch; no successful publication is reported. -/
  mismatchReadback : Bool := false

/-- Answer the console from the scripted actions and rulings, and keep each message. -/
@[simps -isSimp]
def consoleMemory : PFunctor.Handler (StateM Memory) ConsoleSig where
  toFun ask := match ask with
    | .read _ => do
        let memory ← get
        match memory.actions with
        | [] => pure (Except.ok .quit)
        | action :: rest => set { memory with actions := rest }; pure (Except.ok action)
    | .judge _ => do
        let memory ← get
        match memory.rulings with
        | [] => pure (Except.ok none)
        | answer :: rest =>
          set { memory with rulings := rest }
          pure (Except.ok (some ⟨answer⟩))
    | .tell message => do
        let memory ← get
        set { memory with messages := memory.messages ++ [message] }
        pure (Except.ok ())

/-- Answer the clock from the scripted readings. When none remain, the clock reads the
configured start time. -/
@[simps -isSimp]
def clockMemory (config : Configuration) : PFunctor.Handler (StateM Memory) ClockSig where
  toFun _ := do
    let memory ← get
    if memory.failClock then return Except.error "injected clock failure"
    match memory.times with
    | [] => pure (Except.ok config.epoch)
    | time :: rest => set { memory with times := rest }; pure (Except.ok time)

/-- Keep the journal and the published minutes in memory, with the injected failures. -/
@[simps -isSimp]
def storeMemory (config : Configuration) :
    PFunctor.Handler (StateM Memory) (StoreSig config) where
  toFun write := match write with
    | .persist journal => do
        let memory ← get
        let count := memory.persistCount + 1
        let fail := memory.failPersistAt == some count
        let written := !fail || memory.failAfterWrite
        let stale (output : MemoryExport) : Bool :=
          written && journal.state.revision < output.revision
        set { memory with
          persistCount := count,
          journal := if written then some (encodeJson (snapshot config journal))
            else memory.journal,
          exports := memory.exports.filter (!stale ·),
          setAside := memory.setAside ++ memory.exports.filter stale }
        if fail then pure (Except.error "injected journal failure") else pure (Except.ok ())
    | .publish journal payload => do
        let memory ← get
        let output : MemoryExport := ⟨journal.state.revision, payload.markdown, payload.json⟩
        set { memory with publishCount := memory.publishCount + 1 }
        if memory.failPublish then return Except.error "injected publication failure"
        if memory.mismatchReadback then return Except.error "injected readback mismatch"
        match memory.exports.find? (fun e => e.revision == output.revision) with
        | some previous =>
          if previous == output then pure (Except.ok ())
          else pure (Except.error "immutable export conflict")
        | none =>
          modify fun m => { m with exports := m.exports ++ [output] }
          pure (Except.ok ())

/-- Interpret the same polynomial effects that the IO application uses: the sum of the three
backends in memory. -/
def memoryHandler (config : Configuration) : PFunctor.Handler (StateM Memory) (Effects config) :=
  consoleMemory + clockMemory config + storeMemory config

end Parliament.App

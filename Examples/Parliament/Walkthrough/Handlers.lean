/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.App.Memory
public import PolyFun.Control.Monad.Hom.Writer
public import PolyFun.PFunctor.Handler.Instrumentation

/-! # Changing the handler of the same application

The effects of the application are a sum of three interfaces, and a backend is a sum of three
handlers. This module changes the backend in two ways and leaves the machine as it is.

* `loggedHandler` records each requested effect in a `WriterT` log. The log is an observation of
  requested effects, not evidence that an external filesystem carried them out. Erasing it is a
  monad homomorphism, so the core driver transports the per-effect agreement to every finite
  application execution (`forget_logged_run`).
* `memoryHandlerAt` replaces the handler of the clock and keeps the other two. Its restrictions
  to the console and to the storage are those of `memoryHandler`
  (`memoryHandlerAt_console`, `memoryHandlerAt_store`).
-/

public section

namespace Parliament.Walkthrough

open PFunctor PFunctor.DynSystem Parliament.App

/-- Stable labels for the six kinds of application interaction. -/
inductive EffectTag where
  | read | clock | judge | tell | persist | publish
  deriving DecidableEq, Repr

/-- Discard effect payloads while retaining their observable kind. -/
def effectTag {config : Configuration} : (Effects config).A → EffectTag
  | .inl (.inl (.read _)) => .read
  | .inl (.inl (.judge _)) => .judge
  | .inl (.inl (.tell _)) => .tell
  | .inl (.inr _) => .clock
  | .inr (.persist _) => .persist
  | .inr (.publish ..) => .publish

/-- A backend log layered over the original deterministic handler state. -/
abbrev LoggedMemory := WriterT (List EffectTag) (StateM Memory)

/-- Erase only instrumentation; retain the original handler's value and state changes. -/
def forgetLog : LoggedMemory →ᵐ StateM Memory := WriterT.eraseHom [] List.append

/-- Record each requested effect while answering it with the existing memory backend. -/
def loggedHandler (config : Configuration) : Handler LoggedMemory (Effects config) :=
  (memoryHandler config).withTraceAppend (fun effect _ => [effectTag effect])

/-- Per-query erasure preserves the response and all underlying backend state. -/
theorem forget_loggedHandler (config : Configuration) :
    Handler.mapTarget (fun value => forgetLog value) (loggedHandler config) =
      memoryHandler config := by
  ext effect : 1
  simp only [Handler.mapTarget, loggedHandler, Handler.withTraceAppend_apply,
    forgetLog, WriterT.eraseHom_apply]
  rfl

/-- The core transport theorem lifts per-query erasure to an entire application chunk. -/
theorem forget_logged_run (config : Configuration) (fuel : Nat) (state : State config) :
    forgetLog ((application config).runChunk (loggedHandler config) fuel state) =
      (application config).runChunk (memoryHandler config) fuel state := by
  have transported := (application config).runChunk_natural
    (loggedHandler config) forgetLog fuel state
  simpa only [forget_loggedHandler] using transported

/-! ## Replacing the handler of one interface -/

/-- A clock that always reads `time`. It ignores the scripted readings of the memory backend. -/
@[expose, simps -isSimp]
def fixedClock (time : Instant) : Handler (StateM Memory) ClockSig where
  toFun _ := pure (.ok time)

/-- The memory backend with its clock replaced by one that always reads `time`. -/
def memoryHandlerAt (config : Configuration) (time : Instant) :
    Handler (StateM Memory) (Effects config) :=
  consoleMemory + fixedClock time + storeMemory config

/-- The backend with a replaced clock answers the storage as the storage's own handler does. -/
theorem memoryHandlerAt_store (config : Configuration) (time : Instant) :
    (memoryHandlerAt config time).comapLens Lens.inr = storeMemory config :=
  Handler.sum_comapLens_inr _ _

/-- The backend with a replaced clock answers the console as the console's own handler does. -/
theorem memoryHandlerAt_console (config : Configuration) (time : Instant) :
    ((memoryHandlerAt config time).comapLens Lens.inl).comapLens Lens.inl = consoleMemory := by
  simp only [memoryHandlerAt, Handler.add_def, Handler.sum_comapLens_inl]

/-- Replacing the clock changes neither the console nor the storage: the two backends have the
same restriction to each. -/
theorem memoryHandlerAt_agrees (config : Configuration) (time : Instant) :
    (memoryHandlerAt config time).comapLens Lens.inr =
        (memoryHandler config).comapLens Lens.inr ∧
      ((memoryHandlerAt config time).comapLens Lens.inl).comapLens Lens.inl =
        ((memoryHandler config).comapLens Lens.inl).comapLens Lens.inl := by
  refine ⟨?_, ?_⟩
  · rw [memoryHandlerAt_store]
    exact (Handler.sum_comapLens_inr _ _).symm
  · simp only [memoryHandlerAt_console, memoryHandler, Handler.add_def,
      Handler.sum_comapLens_inl]

end Parliament.Walkthrough

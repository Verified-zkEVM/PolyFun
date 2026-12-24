/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Basic
public import PolyFun.PFunctor.Handler
public import Std.Time.DateTime.Timestamp

/-!
# A clock as a polynomial interface

A program that needs the time asks for it through the interface `Examples.IO.Clock`. The
program therefore does not depend on the system clock: the executable answers with the system
time, and a test answers with a deterministic clock held in `StateM`.

## Main definitions

* `Examples.IO.Clock`: the interface with one request, the current time.
* `Examples.IO.Clock.now`: the program that asks for the current time.
* `Examples.IO.clockIOHandler`: answers with the system time.
* `Examples.IO.clockMemoryHandler`: answers with the time in its state, then advances that time
  by one second.
-/

@[expose] public section

namespace Examples.IO

open Std.Time

/-- The interface with one request, whose answer is the current time. -/
def Clock : PFunctor where
  A := Unit
  B _ := Timestamp

/-- Ask for the current time. -/
def Clock.now : PFunctor.FreeM Clock Timestamp :=
  PFunctor.FreeM.lift (P := Clock) ()

/-- Answer each request with the system time. -/
@[simps -isSimp]
def clockIOHandler : PFunctor.Handler IO Clock where
  toFun _ := Timestamp.now

/-- Answer each request with the time held in the state, then advance that time by one second.
Successive readings therefore increase, and a run from a given time is deterministic. -/
@[simps -isSimp]
def clockMemoryHandler : PFunctor.Handler (StateM Timestamp) Clock where
  toFun _ := modifyGet fun (time : Timestamp) ↦ (time, time + (1 : Second.Offset))

/-- The deterministic clock answers with its state and advances it by one second. -/
@[simp]
theorem clockMemoryHandler_run (time : Timestamp) :
    (clockMemoryHandler ()).run time = pure (time, time + (1 : Second.Offset)) := rfl

end Examples.IO

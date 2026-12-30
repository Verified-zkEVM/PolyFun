/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Supply.Replay

/-!
# Replaying a repeated call

A different request intervenes between two calls at the selected position.
The supply contains only the answers that should be requested live.
-/

public section

namespace PFunctor.SupplyReplayTest

abbrev P : PFunctor := ⟨Bool, fun _ => Bool⟩

private noncomputable def program : FreeM P (Bool × Bool × Bool) :=
  .liftBind false fun x => .liftBind true fun y => .liftBind false fun z => .pure (x, y, z)

private noncomputable def run (select : Bool × Bool × Bool → Option ℕ) (xs ys : List Bool) :=
  (Supply.run (FreeM.forkByTrace program select false id)
    (fun a => if a then ys else xs)).map Prod.fst

-- The second occurrence reuses both earlier replies.
example : run (fun _ => some 1) [true, false, true] [false] =
    some (some ((true, false, false), (true, false, true))) := by decide

-- The first occurrence reissues the intervening request.
example : run (fun _ => some 0) [true, false, false, true] [false, true] =
    some (some ((true, false, false), (false, true, true))) := by decide

-- Equal replies still require the entire suffix, even when the pair will be rejected.
example : run (fun _ => some 0) [true, false, true] [false] = none := by decide
example : run (fun _ => some 0) [true, false, true, true] [false, true] =
    some none := by decide

-- A different second selection rejects the pair.
example : run (fun z => if z.2.2 then some 0 else some 1) [true, false, true] [false] =
    some none := by decide

-- Neither an absent occurrence nor an absent selection makes another call.
example : run (fun _ => some 2) [true, false] [false] = some none := by decide
example : run (fun _ => none) [true, false] [false] = some none := by decide

end PFunctor.SupplyReplayTest

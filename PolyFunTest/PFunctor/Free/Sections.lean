/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Observation

/-!
# A section observed at one repeated request
-/

@[expose] public section
open PFunctor FreeM Path

namespace PolyFunTest.Sections

abbrev bits : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

def repeatRead : FreeM bits Bool := FreeM.lift false >>= fun _ => FreeM.lift false

example (f g : Bool → Bool) :
    ofHandler g repeatRead = ofHandler f repeatRead ↔ g false = f false := by
  rw [ofHandler_eq_iff_agree_positions]
  change (∀ a ∈ [false, false], g a = f a) ↔ _
  simp

end PolyFunTest.Sections

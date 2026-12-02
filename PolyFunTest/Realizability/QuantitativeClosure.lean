/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Quantitative.Closure

/-!
# Quantitative-realizability closure checks

Concrete reductions of `PFunctor.Lens.pullHeadIdx`, the flattened answer pullback of a lens,
along a lens that relabels positions.
-/

public section

namespace PFunctor.QuantitativeClosureTest

/-! The lens regression uses a genuinely nonidentity position map. The two reductions below pin
the security-relevant tag check in `pullHeadIdx`: a matching answer is pulled back and a
mismatched exposed position is rejected. -/

/-- Two-position source interface for the lens canary. -/
abbrev sourceInterface : PFunctor := PFunctor.mk Bool fun _ ↦ Bool

/-- Natural-number-position target interface for the lens canary. -/
abbrev targetInterface : PFunctor := PFunctor.mk Nat fun _ ↦ Bool

/-- Relabel the two source positions as `0` and `1`. -/
def relabelLens : Lens sourceInterface targetInterface where
  toFunA value := if value then 1 else 0
  toFunB _ direction := direction

example : relabelLens.pullHeadIdx PUnit
    (Sum.inr true, ⟨1, true⟩) = some ⟨true, true⟩ := by
  rfl

example : relabelLens.pullHeadIdx PUnit
    (Sum.inr true, ⟨0, true⟩) = none := by
  rfl

end PFunctor.QuantitativeClosureTest

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Demonic
public import PolyFun.PFunctor.Free.Cost.Value

/-!
# Budgets read demonically and costs along lenses

A program flips a coin and flips again on `true`. Its answers are restricted to `true`, at one
unit per flip, so it needs a budget of two units and one unit does not suffice. Within two units,
the second flip after an allowed first answer is within the same budget
(`FreeM.IsChargeBoundUnder.wpFold_demonicUnder_bind`). A lens relabels the flip as a flip of one of
two coins, and the restricted cost of the relabelled flip is computed from the pulled-back charge
(`FreeM.costUnder_mapLens`).

The tests fail if the budget of a branch stops being read from the amount spent before it, or if
the cost along the lens changes.
-/

public section

namespace PolyFunTest.FreeCost

open PFunctor

/-- One position with boolean answers. -/
abbrev coinP : PFunctor.{0, 0} := ⟨PUnit, fun _ => Bool⟩

/-- One coin flip. -/
def flip : FreeM coinP Bool := FreeM.liftBind PUnit.unit FreeM.pure

/-- Flip, and flip again on `true`. -/
def flipTwice : FreeM coinP Bool :=
  FreeM.bind flip fun b => if b then flip else FreeM.pure b

/-- Only the answer `true` is allowed. -/
def onlyTrue : (a : coinP.A) → coinP.B a → Prop := fun _ b => b = true

theorem flipTwice_bound :
    FreeM.IsChargeBoundUnder flipTwice (fun _ => (1 : ℕ)) onlyTrue 2 0 := by
  refine ⟨by decide, fun b hb => ?_⟩
  cases hb
  exact ⟨by decide, fun _ _ => le_rfl⟩

/-- Along the allowed answer, the two flips exceed one unit. -/
example : ¬ FreeM.IsChargeBoundUnder flipTwice (fun _ => (1 : ℕ)) onlyTrue 1 0 := fun h =>
  absurd (h.2 true rfl).1 (by decide)

/-! ## Budgets read demonically -/

/-- After an allowed first flip, the rest of the program is within the budget. -/
example : FreeM.IsChargeBoundUnder flip (fun _ => (1 : ℕ)) onlyTrue 2 0 := by
  have h := FreeM.IsChargeBoundUnder.wpFold_demonicUnder_bind flipTwice_bound
  have hrest := h true rfl
  simpa using hrest

/-! ## Costs along a lens -/

/-- Two positions with boolean answers. -/
abbrev twoCoins : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

/-- Every flip becomes a flip of the coin `true`, with the answer unchanged. -/
def toTrueCoin : Lens coinP twoCoins := ⟨fun _ => true, fun _ b => b⟩

/-- A flip of the coin `true` costs one unit and a flip of `false` none, with every answer
allowed: along `toTrueCoin`, each flip costs one unit. -/
example : FreeM.costUnder (fun a : twoCoins.A => if a then (1 : ℕ∞) else 0) (fun _ _ => True)
    (flip.mapLens toTrueCoin) = 1 := by
  rw [FreeM.costUnder_mapLens, flip, FreeM.costUnder_liftBind]
  simp [toTrueCoin]

end PolyFunTest.FreeCost

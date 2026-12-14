/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import PolyFun.Complexity.CostGrading.Double

/-!
# Cost grading checks

Compile-time checks for the bound and the grade of a path at the unit `3` and the overhead `2`.
Further checks cover the squares at endpoints in normal form and the lax and oplax changes of
model.
-/

public section

namespace Complexity.CostGradingTest

open CategoryTheory

/-- A grading of `Type` by `ℕ` at unit `3` and overhead `2`: an arrow is costed at every grade
of at least `1`. -/
def unitThree : CostGrading Type ℕ where
  Costed _ g := 1 ≤ g
  unit := 3
  overhead := 2
  mono h hle := h.trans hle
  id_mem _ := by decide
  comp_mem _ _ := by omega

/-- The object `ℕ` as a vertex of the quiver of graded arrows. -/
abbrev pt : GQuiv Type ℕ := ⟨ℕ⟩

/-- The identity of `ℕ` annotated with the grade `1`. -/
def step : pt ⟶ pt := (𝟙 ℕ, 1)

/-- The path of one step. -/
def onePath : Quiver.Path pt pt := step.toPath

/-- The path of two steps. -/
def twoPath : Quiver.Path pt pt := onePath.cons step

example : unitThree.bound (Quiver.Path.nil : Quiver.Path pt pt) = 3 := rfl
example : unitThree.bound onePath = 1 := rfl
example : unitThree.bound twoPath = 4 := rfl
example : unitThree.bound (twoPath.comp twoPath) = 10 := rfl
example : unitThree.fold (Quiver.Path.nil : Quiver.Path pt pt) = 0 := by
  with_unfolding_all rfl
example : unitThree.fold onePath = 3 := by
  with_unfolding_all rfl
example : unitThree.fold twoPath = 6 := by
  with_unfolding_all rfl
example : unitThree.fold (twoPath.comp twoPath) = 12 := by
  with_unfolding_all rfl

example : unitThree.fold (twoPath.comp twoPath) = unitThree.fold twoPath + unitThree.fold twoPath :=
  unitThree.fold_comp twoPath twoPath

example : unitThree.Meets twoPath := by
  simp [twoPath, onePath, step, unitThree]

example : unitThree.Costed (GQuiv.eval twoPath) 4 :=
  unitThree.costed_eval twoPath ⟨⟨trivial, le_rfl⟩, le_rfl⟩

example : HSq (GradingHom.id unitThree) twoPath twoPath :=
  HSq.iff_dSq.2 (DSq.vid twoPath)

example : DSq (GradingHom.id unitThree) twoPath twoPath :=
  HSq.iff_dSq.1 (HSq.of_dSq (DSq.vid twoPath))

example : unitThree.Costed ((GradingHom.id unitThree).F.map (GQuiv.eval twoPath)) 4 :=
  (DSq.collapse (GradingHom.id unitThree) twoPath).adequacy ⟨⟨trivial, le_rfl⟩, le_rfl⟩

example : ((GradingHom.id unitThree).comp (GradingHom.id unitThree)).Lax :=
  (GradingHom.lax_id _).comp (GradingHom.lax_id _)

example : ((GradingHom.id unitThree).comp (GradingHom.id unitThree)).Oplax :=
  (GradingHom.oplax_id _).comp (GradingHom.oplax_id _)

end Complexity.CostGradingTest

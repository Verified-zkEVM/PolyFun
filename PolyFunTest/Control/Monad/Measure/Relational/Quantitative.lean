/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure.Relational.Quantitative
public import PolyFun.PFunctor.Free.Measure.Support

/-!
# The quantitative relational algebra on free programs

Regression tests for `ExpectationWP.eRelAlgebra` and the bind rule with additive error, on free
programs over a fair coin: the algebra exists for two lossless countable semantics, two flips are
equal with probability one under the diagonal coupling, and the additive bind rule carries that
bound through a deterministic continuation.
-/

public section

open MeasureTheory PFunctor ExpectationWP
open scoped ENNReal

namespace PolyFunTest.Measure.Relational.Quantitative

/-- One operation whose answer is a bit. -/
@[expose, reducible] def Coin : PFunctor.{0, 0} := ⟨Unit, fun _ ↦ Bool⟩

/-- A fair coin: uniform answers on the two-point type. -/
noncomputable instance : Coin.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty Coin

/-- One flip. -/
@[expose] def flip : FreeM Coin Bool := FreeM.lift (P := Coin) ()

/-- Free programs over a fair coin carry the quantitative relational algebra. -/
noncomputable example : MAlgRelOrdered (FreeM Coin) (FreeM Coin) ℝ≥0∞ := eRelAlgebra _ _

/-- The diagonal coupling gives two flips equal outputs with probability one. -/
theorem one_le_eRelWP_flip_flip : 1 ≤ eRelWP flip flip (relIndicator (· = ·)) := by
  obtain ⟨c, hc⟩ := relWP_refl_of_countableEvalDist flip
  refine le_trans (le_of_eq ?_) (le_eRelWP_of_isCoupling flip flip _ c)
  rw [lintegral_congr_ae (g := fun _ ↦ 1) (hc.mono fun z hz ↦ by simp [relIndicator, hz]),
    lintegral_const, one_mul, c.isCoupling.joint_apply_univ_eq_left, measure_univ]

/-- The additive bind rule: negating two equal flips keeps them equal with probability one. -/
example : 1 ≤ eRelWP (flip >>= fun a ↦ pure (!a)) (flip >>= fun b ↦ pure (!b))
    (relIndicator (· = ·)) := by
  have h := one_sub_add_le_eRelWP_bind (R := (· = ·)) (S := (· = ·)) (ε := 0)
    (ε' := 0) (f := fun a ↦ pure (!a))
    (g := fun b ↦ (pure (!b) : FreeM Coin Bool)) (by simpa using one_le_eRelWP_flip_flip)
    fun a b hab ↦ by simp [eRelWP_pure_pure, relIndicator, hab]
  simpa using h

end PolyFunTest.Measure.Relational.Quantitative

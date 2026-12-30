/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import ToCslib.MeasureTheory.Integral.Lebesgue.Pow

/-!
# The square of a lower integral

Two bounds on the square of a lower integral under one measure.

Under a measure of total mass at most one, the square of the integral is at most the integral of
the square (`MeasureTheory.sq_lintegral_le_lintegral_sq`), the case of the square of
`MeasureTheory.pow_lintegral_le_lintegral_pow`. The statement is for the lower integral and takes
no measurability hypothesis.

Over a discrete space, the square of the integral of a function with values at most one splits
into the pairs of distinct points and the diagonal, and the diagonal is at most the largest point
mass times the integral (`MeasureTheory.sq_lintegral_le_lintegral_offDiag_add`).
-/

public section

-- upstream candidate

namespace MeasureTheory

open scoped ENNReal

variable {β : Type*} [MeasurableSpace β]

/-- Under a measure of total mass at most one, the square of a lower integral is at most the
lower integral of the square. The function need not be measurable. -/
theorem sq_lintegral_le_lintegral_sq (μ : Measure β) [IsSubprobabilityMeasure μ]
    (f : β → ℝ≥0∞) : (∫⁻ b, f b ∂μ) ^ 2 ≤ ∫⁻ b, f b ^ 2 ∂μ :=
  pow_lintegral_le_lintegral_pow μ f 1

/-- Over a discrete space, the square of the integral of a function with values at most one is
at most the integral over the pairs of distinct points, plus `c` times the integral, when each
point has mass at most `c`. -/
theorem sq_lintegral_le_lintegral_offDiag_add [DiscreteMeasurableSpace β] (μ : Measure β)
    {c : ℝ≥0∞} (hc : ∀ b, μ {b} ≤ c) {g : β → ℝ≥0∞} (hg : ∀ b, g b ≤ 1) :
    (∫⁻ b, g b ∂μ) ^ 2 ≤
      (∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ ∂μ) + c * ∫⁻ b, g b ∂μ := by
  have hsplit : ∀ b₁, g b₁ * ∫⁻ b, g b ∂μ ≤ (∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ) + c * g b₁ := by
    intro b₁
    have h1 : ∫⁻ b, g b ∂μ = g b₁ * μ {b₁} + ∫⁻ b₂ in {b₁}ᶜ, g b₂ ∂μ := by
      rw [← lintegral_add_compl g (measurableSet_singleton b₁), lintegral_singleton]
    have h2 : ∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ = g b₁ * ∫⁻ b₂ in {b₁}ᶜ, g b₂ ∂μ :=
      lintegral_const_mul _ Measurable.of_discrete
    rw [h1, h2, mul_add, add_comm]
    refine add_le_add le_rfl ?_
    calc g b₁ * (g b₁ * μ {b₁}) ≤ 1 * (g b₁ * c) :=
          mul_le_mul' (hg b₁) (mul_le_mul' le_rfl (hc b₁))
      _ = c * g b₁ := by ring
  calc (∫⁻ b, g b ∂μ) ^ 2 = (∫⁻ b, g b ∂μ) * ∫⁻ b, g b ∂μ := sq _
    _ ≤ ∫⁻ b₁, g b₁ * ∫⁻ b, g b ∂μ ∂μ := lintegral_mul_const_le _ _
    _ ≤ ∫⁻ b₁, ((∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ) + c * g b₁) ∂μ := lintegral_mono hsplit
    _ = (∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ ∂μ) + ∫⁻ b₁, c * g b₁ ∂μ :=
        lintegral_add_left Measurable.of_discrete _
    _ = _ := by rw [lintegral_const_mul _ Measurable.of_discrete]

end MeasureTheory

open scoped ENNReal
open MeasureTheory

namespace ENNReal

/-- Finite Cauchy–Schwarz for nonnegative extended reals, including the empty sum. -/
theorem sq_sum_div_card_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ≥0∞) ≤ ∑ i ∈ s, f i ^ 2 := by
  let : MeasurableSpace ι := ⊤
  let μ : Measure ι := ∑ i ∈ s, Measure.dirac i
  have h := pow_le_pow_left₀ zero_le (lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two (Measurable.of_discrete (f := f)).aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))) 2
  simp only [Pi.mul_apply, mul_one, one_rpow, lintegral_one, one_div, mul_pow,
    ← rpow_two, rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)] at h
  apply ENNReal.div_le_of_le_mul'
  simpa [μ, lintegral_finsetSum_measure, lintegral_dirac, sum_apply, mul_comm] using h

/-- Solve the product bound for the original mass. Truncated subtraction also covers
the case where the mass is already at most the collision allowance. -/
theorem le_mul_add_rpow_of_mul_tsub_le {x q c p : ℝ≥0∞} (hq : q ≠ 0) (hq' : q ≠ ⊤)
    (h : x * (x / q - c) ≤ p) : x ≤ q * c + (q * p) ^ (1 / 2 : ℝ) := by
  rw [add_comm, ← tsub_le_iff_right, one_div, ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.rpow_two, sq]
  calc
    _ ≤ x * (x - q * c) := mul_le_mul_left tsub_le_self _
    _ = q * (x * (x / q - c)) := by
      rw [mul_left_comm q, ENNReal.mul_sub (fun _ _ => hq'), ENNReal.mul_div_cancel hq hq']
    _ ≤ _ := mul_le_mul_right h _

end ENNReal

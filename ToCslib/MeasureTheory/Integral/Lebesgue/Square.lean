/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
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

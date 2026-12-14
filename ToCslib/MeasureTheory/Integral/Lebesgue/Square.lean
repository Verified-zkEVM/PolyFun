/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import ToCslib.MeasureTheory.Measure.Subprobability

/-!
# The square of a lower integral

Two bounds on the square of a lower integral under one measure.

Under a measure of total mass at most one, the square of the integral is at most the integral of
the square (`MeasureTheory.sq_lintegral_le_lintegral_sq`). The statement is for the lower
integral and takes no measurability hypothesis.

Over a discrete space, the square of the integral of a function with values at most one splits
into the pairs of distinct points and the diagonal, and the diagonal is at most the largest point
mass times the integral (`MeasureTheory.sq_lintegral_le_lintegral_offDiag_add`).
-/

public section

-- upstream candidate

namespace MeasureTheory

open scoped ENNReal

variable {β : Type*} [MeasurableSpace β]

private theorem two_mul_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast two_mul_le_add_sq a b

/-- Under a measure of total mass at most one, the square of a lower integral is at most the
lower integral of the square. The function need not be measurable. -/
theorem sq_lintegral_le_lintegral_sq (μ : Measure β) [IsSubprobabilityMeasure μ]
    (f : β → ℝ≥0∞) : (∫⁻ b, f b ∂μ) ^ 2 ≤ ∫⁻ b, f b ^ 2 ∂μ := by
  have hconst : ∀ t : ℝ≥0∞, ∫⁻ _, t ∂μ ≤ t := fun t => by
    rw [lintegral_const]
    exact mul_le_of_le_one_right' (measure_univ_le μ)
  generalize hc : ∫⁻ b, f b ∂μ = c
  rcases eq_or_ne c ∞ with rfl | hfin
  · have h1 : ∀ b, f b ≤ f b ^ 2 + 1 := fun b => by
      rcases le_total (f b) 1 with h | h
      · exact h.trans le_add_self
      · calc f b = f b * 1 := (mul_one _).symm
          _ ≤ f b * f b := mul_le_mul' le_rfl h
          _ = f b ^ 2 := (sq _).symm
          _ ≤ f b ^ 2 + 1 := le_self_add
    have h2 : (∞ : ℝ≥0∞) ≤ ∫⁻ b, f b ^ 2 ∂μ + 1 :=
      calc (∞ : ℝ≥0∞) = ∫⁻ b, f b ∂μ := hc.symm
        _ ≤ ∫⁻ b, (f b ^ 2 + 1) ∂μ := lintegral_mono h1
        _ = ∫⁻ b, f b ^ 2 ∂μ + ∫⁻ _, 1 ∂μ := lintegral_add_right _ measurable_const
        _ ≤ ∫⁻ b, f b ^ 2 ∂μ + 1 := add_le_add le_rfl (hconst 1)
    have h3 : ∫⁻ b, f b ^ 2 ∂μ = ∞ := by
      by_contra h
      exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, ENNReal.one_lt_top⟩).not_ge h2
    rw [h3]
    exact le_top
  · have h1 : 2 * c * c ≤ ∫⁻ b, f b ^ 2 ∂μ + c ^ 2 :=
      calc 2 * c * c = 2 * c * ∫⁻ b, f b ∂μ := by rw [hc]
        _ = ∫⁻ b, 2 * c * f b ∂μ :=
          (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)).symm
        _ ≤ ∫⁻ b, (f b ^ 2 + c ^ 2) ∂μ := lintegral_mono fun b => by
          rw [add_comm]
          exact two_mul_mul_le_sq_add_sq c (f b)
        _ = ∫⁻ b, f b ^ 2 ∂μ + ∫⁻ _, c ^ 2 ∂μ := lintegral_add_right _ measurable_const
        _ ≤ ∫⁻ b, f b ^ 2 ∂μ + c ^ 2 := add_le_add le_rfl (hconst _)
    have h2 : c ^ 2 + c ^ 2 ≤ ∫⁻ b, f b ^ 2 ∂μ + c ^ 2 := by
      calc c ^ 2 + c ^ 2 = 2 * c * c := by ring
        _ ≤ _ := h1
    exact (ENNReal.add_le_add_iff_right (ENNReal.pow_ne_top hfin)).mp h2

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

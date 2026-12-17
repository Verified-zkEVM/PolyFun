/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import ToCslib.MeasureTheory.Measure.Subprobability
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Powers of a lower integral

Under a measure of total mass at most one, a power of a lower integral is at most the lower
integral of the power (`MeasureTheory.pow_lintegral_le_lintegral_pow`). The statement is for the
lower integral and takes no measurability hypothesis. The proof integrates the tangent line of
`x ↦ x ^ (n + 1)` at the value of the integral.
-/

public section

-- upstream candidate

namespace MeasureTheory

open scoped ENNReal

variable {β : Type*} [MeasurableSpace β]

private theorem succ_mul_mul_pow_le_real {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    (n : ℕ) → ((n : ℝ) + 1) * x * c ^ n ≤ x ^ (n + 1) + n * c ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := mul_le_mul_of_nonneg_right (succ_mul_mul_pow_le_real hx hc n) hc
    have h : 0 ≤ (x ^ (n + 1) - c ^ (n + 1)) * (x - c) := by
      rcases le_total x c with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by linarith [pow_le_pow_left₀ hx h (n + 1)]) (by linarith)
      · exact mul_nonneg (by linarith [pow_le_pow_left₀ hc h (n + 1)]) (by linarith)
    push_cast
    linear_combination ih + h

/-- The tangent line of `x ↦ x ^ (n + 1)` at `c` lies below it. -/
private theorem succ_mul_mul_pow_le (x c : ℝ≥0∞) (n : ℕ) :
    (n + 1) * x * c ^ n ≤ x ^ (n + 1) + n * c ^ (n + 1) := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rcases eq_or_ne c ∞ with rfl | hc
  · rcases n with _ | n
    · simp
    · have : (((n + 1 : ℕ) : ℝ≥0∞)) * ∞ ^ (n + 1 + 1) = ∞ := by simp
      rw [this]
      exact le_top.trans le_add_self
  lift x to NNReal using hx
  lift c to NNReal using hc
  have h : ((n : NNReal) + 1) * x * c ^ n ≤ x ^ (n + 1) + n * c ^ (n + 1) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact succ_mul_mul_pow_le_real x.coe_nonneg c.coe_nonneg n
  exact_mod_cast h

/-- Under a measure of total mass at most one, a power of a lower integral is at most the lower
integral of the power. The function need not be measurable. -/
theorem pow_lintegral_le_lintegral_pow (μ : Measure β) [IsSubprobabilityMeasure μ]
    (f : β → ℝ≥0∞) (n : ℕ) :
    (∫⁻ b, f b ∂μ) ^ (n + 1) ≤ ∫⁻ b, f b ^ (n + 1) ∂μ := by
  have hconst : ∀ t : ℝ≥0∞, ∫⁻ _, t ∂μ ≤ t := fun t => by
    rw [lintegral_const]
    exact mul_le_of_le_one_right' (measure_univ_le μ)
  generalize hc : ∫⁻ b, f b ∂μ = c
  rcases eq_or_ne c ∞ with rfl | hfin
  · have h1 : ∀ b, f b ≤ f b ^ (n + 1) + 1 := fun b => by
      rcases le_total (f b) 1 with h | h
      · exact h.trans le_add_self
      · exact (le_self_pow₀ h n.succ_ne_zero).trans le_self_add
    have h2 : (∞ : ℝ≥0∞) ≤ ∫⁻ b, f b ^ (n + 1) ∂μ + 1 :=
      calc (∞ : ℝ≥0∞) = ∫⁻ b, f b ∂μ := hc.symm
        _ ≤ ∫⁻ b, (f b ^ (n + 1) + 1) ∂μ := lintegral_mono h1
        _ = ∫⁻ b, f b ^ (n + 1) ∂μ + ∫⁻ _, 1 ∂μ := lintegral_add_right _ measurable_const
        _ ≤ ∫⁻ b, f b ^ (n + 1) ∂μ + 1 := add_le_add le_rfl (hconst 1)
    have h3 : ∫⁻ b, f b ^ (n + 1) ∂μ = ∞ := by
      by_contra h
      exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, ENNReal.one_lt_top⟩).not_ge h2
    rw [h3]
    exact le_top
  · have hk : (n + 1 : ℝ≥0∞) * c ^ n ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hfin)
    have h1 : (n + 1) * c ^ n * c ≤ ∫⁻ b, f b ^ (n + 1) ∂μ + n * c ^ (n + 1) :=
      calc (n + 1) * c ^ n * c = (n + 1) * c ^ n * ∫⁻ b, f b ∂μ := by rw [hc]
        _ = ∫⁻ b, (n + 1) * c ^ n * f b ∂μ := (lintegral_const_mul' _ _ hk).symm
        _ ≤ ∫⁻ b, (f b ^ (n + 1) + n * c ^ (n + 1)) ∂μ := lintegral_mono fun b => by
          rw [mul_assoc, mul_comm (c ^ n), ← mul_assoc]
          exact succ_mul_mul_pow_le (f b) c n
        _ = ∫⁻ b, f b ^ (n + 1) ∂μ + ∫⁻ _, n * c ^ (n + 1) ∂μ :=
          lintegral_add_right _ measurable_const
        _ ≤ ∫⁻ b, f b ^ (n + 1) ∂μ + n * c ^ (n + 1) := add_le_add le_rfl (hconst _)
    have h2 : n * c ^ (n + 1) + c ^ (n + 1) ≤ n * c ^ (n + 1) + ∫⁻ b, f b ^ (n + 1) ∂μ := by
      calc n * c ^ (n + 1) + c ^ (n + 1) = (n + 1) * c ^ n * c := by ring
        _ ≤ _ := h1.trans_eq (add_comm _ _)
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hfin))).1 h2

end MeasureTheory

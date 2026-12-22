/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The lower integral of a function with a value at one point

A function that takes the value `x` at the point `c`, and is given on the other points, has a
lower integral that is affine in `x`. The slope is the mass of `{c}`, and the constant is the
integral with `0` at `c`.

## Main statements

* `MeasureTheory.lintegral_dite_eq_singleton`: the lower integral of
  `fun b => if h : b = c then x else k ⟨b, h⟩` is `μ {c} * x` plus its value at `x = 0`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]

/-- The lower integral of a function with the value `x` at the point `c` is affine in `x`. Its
slope is the mass of `{c}`, and its constant is the integral with `0` at `c`. The function on
the other points is arbitrary. -/
theorem lintegral_dite_eq_singleton (μ : Measure β) (c : β) (x : ℝ≥0∞)
    (k : {b : β // b ≠ c} → ℝ≥0∞) :
    ∫⁻ b, (if h : b = c then x else k ⟨b, h⟩) ∂μ =
      μ {c} * x + ∫⁻ b, (if h : b = c then 0 else k ⟨b, h⟩) ∂μ := by
  have h (b : β) : (if h : b = c then x else k ⟨b, h⟩) =
      ({c} : Set β).indicator (fun _ => x) b + (if h : b = c then 0 else k ⟨b, h⟩) := by
    by_cases hb : b = c
    · simp [hb]
    · simp [hb]
  rw [lintegral_congr h,
    lintegral_add_left (measurable_const.indicator (measurableSet_singleton c)),
    lintegral_indicator_const (measurableSet_singleton c), mul_comm]

end MeasureTheory

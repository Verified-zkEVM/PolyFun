/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lower integrals against measures concentrated on a countable set

## Main results

* `MeasureTheory.lintegral_eq_tsum_of_ae_mem_countable`: the integral is the sum over the set of
  the integrand weighted by the singleton masses.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- A lower integral against a measure concentrated on a countable set is the sum over that
set of the integrand weighted by the singleton masses. -/
theorem lintegral_eq_tsum_of_ae_mem_countable {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} {s : Set X} (hs : s.Countable)
    (h : ∀ᵐ x ∂μ, x ∈ s) (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑' x : s, f x * μ {(x : X)} := by
  rw [← lintegral_countable f hs, Measure.restrict_eq_self_of_ae_mem h]

end MeasureTheory

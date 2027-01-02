/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Complements of sums in `ℝ≥0∞`

Truncated subtraction from one turns an error bound into a success bound. The complement of a
sum of two errors is at most the product of their complements, for all values: once the sum
reaches one, the left side is zero.

## Main results

* `ENNReal.one_sub_add_le_one_sub_mul_one_sub`: `1 - (x + y) ≤ (1 - x) * (1 - y)`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- The complement of a sum of two numbers is at most the product of their complements. Neither
side needs `x, y ≤ 1`: once `x + y ≥ 1` the left side is zero. -/
theorem one_sub_add_le_one_sub_mul_one_sub (x y : ℝ≥0∞) :
    1 - (x + y) ≤ (1 - x) * (1 - y) := by
  by_cases hx : x ≤ 1
  · by_cases hy : y ≤ 1
    · rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = (1 - x) * ((1 - y) + y) + x := by
            rw [tsub_add_cancel_of_le hy, mul_one, tsub_add_cancel_of_le hx]
        _ = (1 - x) * (1 - y) + (1 - x) * y + x := by rw [mul_add]
        _ ≤ (1 - x) * (1 - y) + 1 * y + x := by gcongr; exact tsub_le_self
        _ = (1 - x) * (1 - y) + (x + y) := by rw [one_mul, add_assoc, add_comm y]
    · simp [tsub_eq_zero_of_le ((le_of_not_ge hy).trans le_add_self)]
  · simp [tsub_eq_zero_of_le ((le_of_not_ge hx).trans le_self_add)]

end ENNReal

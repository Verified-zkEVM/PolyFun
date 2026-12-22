/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The sum of the first natural numbers as a binomial coefficient

`Finset.sum_range_id` states that the sum of the natural numbers below `n` is
`n * (n - 1) / 2`. Cast to a semiring, the same sum is `n.choose 2`, the number of pairs among
`n` elements (`Finset.sum_range_natCast_eq_choose_two`). This is the form a union bound takes
when the `i`-th step is charged once for each earlier step.
-/

public section

-- upstream candidate

namespace Finset

/-- The sum of the natural numbers below `n`, cast to a semiring, is `n.choose 2`. -/
theorem sum_range_natCast_eq_choose_two {R : Type*} [NonAssocSemiring R] (n : ℕ) :
    ∑ i ∈ range n, (i : R) = (n.choose 2 : R) := by
  rw [← Nat.cast_sum, sum_range_id, Nat.choose_two_right]

end Finset

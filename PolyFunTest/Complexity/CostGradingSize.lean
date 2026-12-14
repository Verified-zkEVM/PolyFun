/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import PolyFun.Complexity.CostGrading.SizeGrade

/-!
# Size-relative grade checks

Checks of the unfolding lemmas of size-relative grades, and the boundary cases of evaluation at a
bound on the sizes: `evalAt B` is not oplax for any `B` and not lax for any `B + 1`.
-/

public section

namespace Complexity.CostGradingSize

open Complexity

/-! The unfolding lemmas of `SizeGrade` are simp lemmas; the check fails when one stops firing. -/

example {ω : Type} [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    (a b : SizeGrade ω) (n : ℕ) : (a + 0 + b).time n = a.time n + b.time (a.size n) := by
  simp

example {ω : Type} [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    (a b : SizeGrade ω) (n : ℕ) : (0 + a + b).size n = b.size (a.size n) := by
  simp

/-- The grade with constant output size `m` and no time. -/
def constSize (m : ℕ) : SizeGrade ℕ := ⟨fun _ => 0, fun _ => m, monotone_const, monotone_const⟩

/-- The grade with linear time and the output size equal to the input size. -/
def linTime : SizeGrade ℕ := ⟨_root_.id, _root_.id, monotone_id, monotone_id⟩

/-! Evaluation at a bound on the sizes reads the second time bound at `B`, while the composite
reads it at the output size of the first grade. These checks fail when `evalAt` reads a time
bound at another size. -/

/-- Evaluation at `B` is not oplax: an output size `B + 1` exceeds the bound. -/
theorem evalAt_not_oplax (B : ℕ) : ¬ (evalAt B).Oplax := by
  rintro ⟨-, h⟩
  have := h (constSize (B + 1)) linTime
  change 0 + (B + 1) + 0 ≤ 0 + B + 0 at this
  omega

/-- Evaluation at `B + 1` is not lax: an output size `0` makes the second step free. -/
theorem evalAt_succ_not_lax (B : ℕ) : ¬ (evalAt (B + 1)).Lax := by
  rintro ⟨-, h⟩
  have := h (constSize 0) linTime
  change 0 + (B + 1) + 0 ≤ 0 + 0 + 0 at this
  omega

/-- Evaluation at `0` is lax: the second time bound at an output size is at least its value
at `0`. -/
theorem evalAt_zero_lax : (evalAt 0).Lax := by
  refine ⟨le_rfl, fun g g' => ?_⟩
  change g.time 0 + g'.time 0 + 0 ≤ g.time 0 + g'.time (g.size 0) + 0
  gcongr
  exact g'.time_mono (Nat.zero_le _)

end Complexity.CostGradingSize

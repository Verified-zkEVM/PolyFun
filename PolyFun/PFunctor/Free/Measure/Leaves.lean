/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Measure.Positions

/-!
# Values as sums over leaves, and a comparison of leaf weights

Over countable answers, the value of a program under answer measures `ν` is the sum over its
terminal cursors of the reach of the cursor times the value at its leaf. The reach of a terminal
cursor is the probability of the whole run that ends there.

Comparing two families of answer measures leaf by leaf gives the coefficient-H bound of Patarin
[Pat08] (see `REFERENCES.md`). If every leaf outside a bad set has reach under the second family
at least `1 - ε` times its reach under the first, the value under the first family exceeds the
value under the second by at most `ε` times the first value plus the probability, under the first
family, that the run ends at a bad leaf. The answer measures of each family do not depend on the
history of the run.

## Main statements

* `PFunctor.FreeM.wpFold_lintegral_eq_tsum_reach`: the value is the sum over cursors of reach
  times the value at the leaf.
* `PFunctor.FreeM.wpFold_lintegral_le_add_of_reach_le`: the comparison of leaf weights.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} [∀ a, MeasurableSpace (P.B a)] [∀ a, Countable (P.B a)]
  [∀ a, MeasurableSingletonClass (P.B a)] {α : Type v}

/-- Over countable answers, the value of a program is the sum over its cursors of the reach of
the cursor times the value at its leaf, which is zero at a request. -/
theorem wpFold_lintegral_eq_tsum_reach (ν : (a : P.A) → Measure (P.B a)) (x : FreeM P α)
    (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x post =
      ∑' cursor : Cursor x,
        Context.reach ν cursor.spine.toContext * leafCharge post cursor.residual := by
  rw [← cursorSum_leafCharge, cursorSum_lintegral_eq_tsum]

/-- **Comparison of leaf weights.** If at every terminal cursor outside `bad` the reach under `ν₁`
is at least `1 - ε` times the reach under `ν₀`, then for a postcondition at most one the value
under `ν₀` is at most the value under `ν₁`, plus `ε` times the value under `ν₀`, plus the
probability under `ν₀` that the run ends at a cursor in `bad`. -/
theorem wpFold_lintegral_le_add_of_reach_le (ν₀ ν₁ : (a : P.A) → Measure (P.B a))
    (x : FreeM P α) (bad : Cursor x → Prop) [DecidablePred bad] (ε : ℝ≥0∞)
    (hgood : ∀ cursor : Cursor x, cursor.IsTerminal → ¬bad cursor →
      Context.reach ν₀ cursor.spine.toContext ≤
        Context.reach ν₁ cursor.spine.toContext + ε * Context.reach ν₀ cursor.spine.toContext)
    (post : α → ℝ≥0∞) (hpost : ∀ y, post y ≤ 1) :
    wpFold (OpSpec.lintegral ν₀) x post ≤
      wpFold (OpSpec.lintegral ν₁) x post + ε * wpFold (OpSpec.lintegral ν₀) x post +
        cursorSum (OpSpec.lintegral ν₀) x
          (fun cursor => if bad cursor then leafCharge (fun _ => 1) cursor.residual else 0) := by
  rw [wpFold_lintegral_eq_tsum_reach ν₀, wpFold_lintegral_eq_tsum_reach ν₁,
    cursorSum_lintegral_eq_tsum, ← ENNReal.tsum_mul_left, ← tsum_add,
    ← tsum_add]
  refine tsum_le_tsum fun cursor => ?_
  have hg := hgood cursor
  generalize Context.reach ν₀ cursor.spine.toContext = r₀ at hg ⊢
  generalize Context.reach ν₁ cursor.spine.toContext = r₁ at hg ⊢
  rcases h : cursor.residual with out | ⟨a, next⟩
  · by_cases hb : bad cursor
    · simp only [hb, ↓reduceIte, leafCharge]
      exact le_add_left ((mul_le_of_le_one_right' (hpost out)).trans_eq (mul_one r₀).symm)
    · simp only [hb, ↓reduceIte, leafCharge, mul_zero, add_zero]
      calc r₀ * post out ≤ (r₁ + ε * r₀) * post out :=
            mul_le_mul_left (hg ⟨out, h⟩ hb) _
        _ = r₁ * post out + ε * (r₀ * post out) := by ring
  · simp [leafCharge]

end PFunctor.FreeM

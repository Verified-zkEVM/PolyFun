/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Measure.Fork
public import PolyFun.PFunctor.Free.WP.Stopping
public import PolyFun.PFunctor.Resumption.Measure.Retry

/-!
# Rewinding until a second success

An extractor runs a program once. If the run reaches a cut and then succeeds, the extractor
reruns the residual at the cut, with fresh answers, until it succeeds again. The reruns form the
unbounded retry resumption `PFunctor.Resumption.Retry.tree`, with one Boolean trial per rerun.

If the success probability from the cut is `ε`, the first run succeeds from the cut with
probability `ε`, and the reruns then take at most `1 / ε` trials in expectation. The product is
at most one at every cut, so the expected number of reruns is at most the probability of reaching
a cut, and the expected number of runs is at most two.

## Main statements

* `PFunctor.FreeM.wpFold_takeUntil_mul_retry_le`: the expected number of reruns is at most one.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uA uB v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} [∀ a, MeasurableSpace (P.B a)] {α : Type v}

/-- Expected-time rewinding. Cut a program where `stop` holds. If the trial kernel `K cursor` at
each cut succeeds with at least the probability that the residual there accepts, then the
expected number of reruns, the probability of acceptance after the cut times the expected
number of trials until a success, is at most one. -/
theorem wpFold_takeUntil_mul_retry_le (ν : (a : P.A) → Measure (P.B a))
    [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α) (stop : Cursor x → Bool)
    (accept : α → ℝ≥0∞) (K : Cursor x → Kernel Unit (Bool × Unit))
    [∀ cursor, IsSubprobabilityKernel (K cursor)]
    (hK : ∀ cursor, wpFold (OpSpec.lintegral ν) cursor.residual accept ≤
      K cursor () {z | z.1 = true}) :
    wpFold (OpSpec.lintegral ν) (takeUntil x stop) (fun cursor =>
      wpFold (OpSpec.lintegral ν) cursor.residual accept *
        Resumption.expectedCharge (fun _ => K cursor) (fun _ _ => 1) Resumption.Retry.tree
          (fun _ _ => 0) ()) ≤ 1 := by
  refine wpFold_lintegral_le_one ν _ fun cursor => ?_
  calc _ ≤ wpFold (OpSpec.lintegral ν) cursor.residual accept *
          (1 / wpFold (OpSpec.lintegral ν) cursor.residual accept) :=
        mul_le_mul_right (Resumption.Retry.expectedCharge_tree_le_div (I := fun _ => True)
          (fun _ _ => Filter.Eventually.of_forall fun _ _ => trivial)
          (fun _ _ => hK cursor) (fun _ _ => le_rfl) () trivial) _
    _ ≤ 1 := ENNReal.mul_div_le

end PFunctor.FreeM

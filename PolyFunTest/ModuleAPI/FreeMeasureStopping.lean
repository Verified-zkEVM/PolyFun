/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Cursor.Calls
import PolyFun.PFunctor.Free.Measure.Stopping

/-!
# Where a run stops, through ordinary imports

The uses of a consumer whose programs live in `Type`: the probability that call `n` of a set of
operations is made at a given cursor, and the value of a program with countable answers as a sum
over the places where a run can stop.
-/

namespace PolyFunTest.ModuleAPI.FreeMeasureStopping

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{0, 0}} [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))
  {α : Type} (x : FreeM P α)

example [∀ a, MeasurableSingletonClass (P.B a)] (charged : P.A → Prop) [DecidablePred charged]
    (n : ℕ) (c : Cursor x) (hc : Cursor.atCallOf charged n c = true) :
    wpFold (OpSpec.lintegral ν) (takeUntil x (Cursor.atCallOf charged n))
        (({c} : Set (Cursor x)).indicator 1) =
      Context.reach ν c.spine.toContext :=
  wpFold_lintegral_takeUntil_indicator ν (Cursor.mem_support_takeUntil_atCallOf charged hc)

section Countable

variable [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
  (stop : Cursor x → Bool)

example (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x post =
      ∑' c : MonadAttach.support (takeUntil x stop),
        Context.reach ν c.val.spine.toContext * wpFold (OpSpec.lintegral ν) c.val.residual post :=
  wpFold_lintegral_eq_tsum_support_takeUntil ν x stop post

example [∀ a, IsProbabilityMeasure (ν a)] :
    ∑' c : MonadAttach.support (takeUntil x stop), Context.reach ν c.val.spine.toContext = 1 :=
  tsum_reach_support_takeUntil ν x stop

end Countable

end PolyFunTest.ModuleAPI.FreeMeasureStopping

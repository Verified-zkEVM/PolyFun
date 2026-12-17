/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Context
public import PolyFun.PFunctor.Free.Measure.Support
public import PolyFun.PFunctor.Free.WP.Stopping

/-!
# Where a run stops

`PFunctor.FreeM.takeUntil x stop` runs a program to the first cursor at which a rule holds, or to
its end, and returns that cursor. Under answer measures `ν` the cursor is random. This file gives
its distribution. The probability of a cursor is its reach, the product of the masses of the
answers taken on the way to it. The cursor must be one at which the run can end
(`PFunctor.FreeM.mem_support_takeUntil_iff`, in `PolyFun/PFunctor/Free/WP/Stopping.lean`). At any
other cursor the probability is zero (`PFunctor.FreeM.wpFold_lintegral_indicator_of_notMem_support`,
in `PolyFun/PFunctor/Free/Measure/Support.lean`), even if the rule holds there and the reach is
positive.

A cursor is a one-hole context together with the program at the hole
(`PFunctor.FreeM.Cursor.Spine.equivContext`). So a run to a rule cuts the program at random into a
context and the program that is left. The average value of what is left is the value of the
program.

## Main statements

* `PFunctor.FreeM.wpFold_lintegral_takeUntil_indicator`,
  `PFunctor.FreeM.measureFold_takeUntil_singleton`: the probability that a run stops at a given
  cursor is its reach.
* `PFunctor.FreeM.wpFold_lintegral_takeUntil_eq_tsum`: over countable answers, an expectation over
  the stopping point is a sum over the possible stopping points, weighted by their reach.
* `PFunctor.FreeM.tsum_reach_support_takeUntil`: under probability measures the reaches of the
  possible stopping points sum to one.
* `PFunctor.FreeM.wpFold_lintegral_eq_tsum_support_takeUntil`: the value of a program is the sum,
  over the possible stopping points, of the reach times the value of what is left.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} [∀ a, MeasurableSpace (P.B a)]
  (ν : (a : P.A) → Measure (P.B a)) {α : Type v}

/-! ## The probability of a stopping point -/

/-- The probability that a run stops at a given cursor is the reach of the cursor. The cursor is
any possible result of the run to the rule `stop`, so it may also be the end of a run on which the
rule never holds. -/
theorem wpFold_lintegral_takeUntil_indicator [∀ a, MeasurableSingletonClass (P.B a)] :
    {x : FreeM P α} → {stop : Cursor x → Bool} → {c : Cursor x} →
    c ∈ MonadAttach.support (takeUntil x stop) →
    wpFold (OpSpec.lintegral ν) (takeUntil x stop) (({c} : Set (Cursor x)).indicator 1) =
      Context.reach ν c.spine.toContext
  | .pure r, stop, c, hc => by
    obtain rfl := canReturn_pure_iff.1 hc
    exact (Set.indicator_of_mem (Set.mem_singleton _) _).trans (Context.reach_nil ν).symm
  | .liftBind a next, stop, c, hc => by
    cases hs : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop hs] at hc ⊢
      obtain ⟨b, hb⟩ := mem_support_liftBind.1 hc
      obtain ⟨d, hd, rfl⟩ := (MonadAttach.canReturn_map_iff (m := FreeM P)
        (g := Cursor.down (next := next) b)).1 hb
      have key (b' : P.B a) : wpFold (OpSpec.lintegral ν) (FreeM.map (Cursor.down b')
            (takeUntil (next b') fun c => stop (Cursor.down b' c)))
            (({Cursor.down b d} : Set (Cursor (FreeM.liftBind a next))).indicator 1) =
          ({b} : Set (P.B a)).indicator (fun _ => Context.reach ν d.spine.toContext) b' := by
        rw [wpFold_map']
        by_cases h : b' = b
        · subst h
          rw [Set.indicator_of_mem (Set.mem_singleton _),
            ← wpFold_lintegral_takeUntil_indicator hd]
          refine congrArg _ (funext fun e => ?_)
          by_cases he : e = d
          · rw [he, Set.indicator_of_mem (Set.mem_singleton _),
              Set.indicator_of_mem (Set.mem_singleton _)]
            rfl
          · rw [Set.indicator_of_notMem fun h => he (Cursor.down_injective b' h),
              Set.indicator_of_notMem he]
        · rw [Set.indicator_of_notMem h]
          exact (congrArg _ (funext fun e =>
            Set.indicator_of_notMem (Cursor.down_ne_down h e d) _)).trans
            (wpFold_lintegral_zero ν _)
      change ∫⁻ b', _ ∂ν a = Context.reach ν (Cursor.Spine.down b d.spine).toContext
      simp only [key]
      rw [lintegral_indicator_const (measurableSet_singleton b), mul_comm,
        Cursor.Spine.toContext_down, Context.reach_cons]
      rfl
    · rw [takeUntil_liftBind_of_stop hs] at hc ⊢
      obtain rfl := canReturn_pure_iff.1 hc
      exact (Set.indicator_of_mem (Set.mem_singleton _) _).trans (Context.reach_nil ν).symm

/-- Over discrete answers, the mass that the run to a rule gives to a possible stopping point is
the reach of that cursor. -/
theorem measureFold_takeUntil_singleton [∀ a, DiscreteMeasurableSpace (P.B a)] {x : FreeM P α}
    {stop : Cursor x → Bool} {c : Cursor x} [MeasurableSpace (Cursor x)]
    (h : MeasurableSet ({c} : Set (Cursor x)))
    (hc : c ∈ MonadAttach.support (takeUntil x stop)) :
    measureFold ν (takeUntil x stop) {c} = Context.reach ν c.spine.toContext :=
  (measureFold_apply_eq_wpFold ν _ h).trans (wpFold_lintegral_takeUntil_indicator ν hc)

/-! ## Sums over the stopping points -/

section Countable

variable [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]

/-- Over countable answers, the expectation of a function of the stopping point is the sum over
the possible stopping points of the reach of each times the value of the function there. -/
theorem wpFold_lintegral_takeUntil_eq_tsum (x : FreeM P α) (stop : Cursor x → Bool)
    (post : Cursor x → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (takeUntil x stop) post =
      ∑' c : MonadAttach.support (takeUntil x stop),
        Context.reach ν c.1.spine.toContext * post c.1 := by
  let _ : MeasurableSpace (Cursor x) := ⊤
  have hs := support_countable (takeUntil x stop)
  rw [← lintegral_measureFold_eq_wpFold ν _ Measurable.of_discrete,
    ← Measure.restrict_eq_self_of_ae_mem (ae_mem_support_measureFold ν (takeUntil x stop)),
    lintegral_countable _ hs]
  refine tsum_congr fun c => ?_
  rw [measureFold_takeUntil_singleton ν (measurableSet_singleton _) c.2, mul_comm]

/-- Under probability measures on countable answers, the reaches of the possible stopping points
of a run sum to one. -/
theorem tsum_reach_support_takeUntil [∀ a, IsProbabilityMeasure (ν a)] (x : FreeM P α)
    (stop : Cursor x → Bool) :
    ∑' c : MonadAttach.support (takeUntil x stop), Context.reach ν c.1.spine.toContext = 1 := by
  simpa only [wpFold_lintegral_const, mul_one] using
    (wpFold_lintegral_takeUntil_eq_tsum ν x stop fun _ => 1).symm

/-- The value of a program, split at a stopping rule. It is the sum over the possible stopping
points of the reach of each times the value of the program that is left there. -/
theorem wpFold_lintegral_eq_tsum_support_takeUntil (x : FreeM P α) (stop : Cursor x → Bool)
    (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x post =
      ∑' c : MonadAttach.support (takeUntil x stop),
        Context.reach ν c.1.spine.toContext * wpFold (OpSpec.lintegral ν) c.1.residual post := by
  rw [← wpFold_takeUntil_residual _ x stop, wpFold_lintegral_takeUntil_eq_tsum]

end Countable

end PFunctor.FreeM

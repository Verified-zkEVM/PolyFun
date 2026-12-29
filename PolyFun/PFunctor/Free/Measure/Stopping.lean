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
in `PolyFun/PFunctor/Free/Measure/Lintegral.lean`), even if the rule holds there and the reach is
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

/-! ## Changing one stopping payoff -/

/-- If two payoffs agree away from a supported cursor, the slope at that cursor is its
reach. Cross addition also covers infinite payoffs. -/
theorem wpFold_lintegral_takeUntil_change [∀ a, DiscreteMeasurableSpace (P.B a)]
    {x : FreeM P α} {stop : Cursor x → Bool} {c : Cursor x}
    (hc : c ∈ MonadAttach.support (takeUntil x stop)) (f g : Cursor x → ℝ≥0∞)
    (h : ∀ d, d ≠ c → f d = g d) :
    wpFold (OpSpec.lintegral ν) (takeUntil x stop) f + g c * Context.reach ν c.spine.toContext =
      wpFold (OpSpec.lintegral ν) (takeUntil x stop) g +
        f c * Context.reach ν c.spine.toContext := by
  rw [← wpFold_lintegral_takeUntil_indicator ν hc, ← wpFold_lintegral_const_mul,
    ← wpFold_lintegral_const_mul, ← wpFold_lintegral_add, ← wpFold_lintegral_add]
  refine congrArg _ (funext fun d => ?_)
  by_cases hd : d = c
  · subst d
    simp [add_comm]
  · rw [h d hd, Set.indicator_of_notMem hd]
    simp

private theorem other_self {β : Type*} (x : β) (f : β → ℝ≥0∞) :
    Set.indicator {x}ᶜ f x = 0 := by
  apply Set.indicator_of_notMem
  exact fun h => h rfl

/-- The mass contributed by all the other stops is the reading of the selected
one-hole context with zero at the hole. -/
theorem wpFold_lintegral_takeUntil_other [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, DecidableEq (P.B a)] (post : α → ℝ≥0∞) :
    {x : FreeM P α} → {stop : Cursor x → Bool} → {c : Cursor x} →
    c ∈ MonadAttach.support (takeUntil x stop) →
    wpFold (OpSpec.lintegral ν) (takeUntil x stop)
        (Set.indicator {c}ᶜ fun d => wpFold (OpSpec.lintegral ν) d.residual post) =
      Context.wpFold (OpSpec.lintegral ν) c.spine.toContext post 0
  | .pure r, stop, c, hc => by
    obtain rfl := canReturn_pure_iff.1 hc
    simp [Cursor.root]
  | .liftBind a next, stop, c, hc => by
    cases hs : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop hs] at hc ⊢
      obtain ⟨b, hb⟩ := mem_support_liftBind.1 hc
      obtain ⟨d, hd, rfl⟩ := (MonadAttach.canReturn_map_iff (m := FreeM P)
        (g := Cursor.down (next := next) b)).1 hb
      rw [wpFold_liftBind]
      change _ = Context.wpFold _ (Cursor.Spine.down (next := next) b d.spine).toContext _ _
      rw [Cursor.Spine.toContext_down, Context.wpFold_cons]
      refine congrArg _ (funext fun b' => ?_)
      rw [wpFold_map']
      change _ = if _ : b' = b then Context.wpFold (OpSpec.lintegral ν) d.spine.toContext post 0
        else wpFold (OpSpec.lintegral ν) (next b') post
      by_cases h : b' = b
      · subst b'
        rw [dite_eq_left rfl, ← wpFold_lintegral_takeUntil_other post hd]
        refine congrArg _ (funext fun e => ?_)
        by_cases he : e = d
        · subst e
          rw [other_self, other_self]
        · rw [Set.indicator_of_mem (show Cursor.down (next := next) b e ∈
            ({Cursor.down b d} : Set _)ᶜ from fun h => he (Cursor.down_injective b h)),
            Set.indicator_of_mem (show e ∈ ({d} : Set _)ᶜ from he)]
          rfl
      · rw [dite_eq_right h]
        refine Eq.trans ?_ (wpFold_takeUntil_residual _ (next b')
          (fun e => stop (Cursor.down b' e)) post)
        refine congrArg _ (funext fun e => ?_)
        rw [Set.indicator_of_mem (show Cursor.down (next := next) b' e ∈
          ({Cursor.down b d} : Set _)ᶜ from Cursor.down_ne_down h e d)]
        rfl
    · rw [takeUntil_liftBind_of_stop hs] at hc ⊢
      obtain rfl := canReturn_pure_iff.1 hc
      exact other_self (Cursor.root (FreeM.liftBind a next))
        (fun d => wpFold (OpSpec.lintegral ν) d.residual post)

/-! ## Sums over the stopping points -/

section Countable

variable [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]

/-- Over countable answers, the expectation of a function of the stopping point is the sum over
the possible stopping points of the reach of each times the value of the function there. -/
theorem wpFold_lintegral_takeUntil_eq_tsum (x : FreeM P α) (stop : Cursor x → Bool)
    (post : Cursor x → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (takeUntil x stop) post =
      ∑' c : MonadAttach.support (takeUntil x stop),
        Context.reach ν c.val.spine.toContext * post c.val :=
  (wpFold_lintegral_eq_tsum_support ν _ post).trans (tsum_congr fun c =>
    congrArg (· * post c.val) (wpFold_lintegral_takeUntil_indicator ν c.property))

/-- Under probability measures on countable answers, the reaches of the possible stopping points
of a run sum to one. -/
theorem tsum_reach_support_takeUntil [∀ a, IsProbabilityMeasure (ν a)] (x : FreeM P α)
    (stop : Cursor x → Bool) :
    ∑' c : MonadAttach.support (takeUntil x stop), Context.reach ν c.val.spine.toContext = 1 := by
  simpa only [wpFold_lintegral_const, mul_one] using
    (wpFold_lintegral_takeUntil_eq_tsum ν x stop fun _ => 1).symm

/-- The value of a program, split at a stopping rule. It is the sum over the possible stopping
points of the reach of each times the value of the program that is left there. -/
theorem wpFold_lintegral_eq_tsum_support_takeUntil (x : FreeM P α) (stop : Cursor x → Bool)
    (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x post =
      ∑' c : MonadAttach.support (takeUntil x stop),
        Context.reach ν c.val.spine.toContext *
          wpFold (OpSpec.lintegral ν) c.val.residual post := by
  rw [← wpFold_takeUntil_residual _ x stop, wpFold_lintegral_takeUntil_eq_tsum]

end Countable

end PFunctor.FreeM

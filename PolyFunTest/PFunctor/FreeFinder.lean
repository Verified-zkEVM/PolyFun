/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Selected
public import PolyFunTest.PFunctor.DisplaySelected
import Mathlib.Algebra.BigOperators.Fin

/-!
# The finder inequality: regression tests

* The slack of a program that asks a list of requests is the product of the factors.
* With one mark the threshold is zero: a postcondition of positive probability holds on some
  path.
* One fair coin, with both answers marked. The postcondition "heads" has probability one half,
  which is one minus the slack, and no selected tree satisfies it. So the threshold cannot be
  lowered.
* Two answers, each one of three with equal probability, and two marked answers at every
  request. One minus the slack is `5 / 9`, and the two answers differ with probability `6 / 9`.
  The existence threshold gives the selected tree that `PolyFunTest/PFunctor/DisplaySelected.lean`
  builds by hand.
-/

public section

namespace PolyFunTest.FreeFinder

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

universe uA uB

/-! ## The product form of the slack -/

/-- Ask the requests of a list in order. -/
def askAll {P : PFunctor.{uA, uB}} : List P.A → FreeM P PUnit.{1}
  | [] => pure ⟨⟩
  | a :: as => FreeM.liftBind a fun _ => askAll as

example {P : PFunctor.{uA, uB}} [∀ a, Nonempty (P.B a)] (obs : P.A → ℝ≥0∞) (as : List P.A) :
    slack obs (askAll (P := P) as) = (as.map fun a => 1 - obs a).prod := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [askAll, slack_liftBind_of_forall_eq obs a fun _ => ih, List.map_cons, List.prod_cons]

-- The slack ignores the outputs.
example {P : PFunctor.{uA, uB}} (obs : P.A → ℝ≥0∞) (as : List P.A) :
    slack obs ((fun _ => as.length) <$> askAll (P := P) as) = slack obs (askAll (P := P) as) :=
  slack_map obs _ _

/-! ## One mark -/

-- A postcondition of positive probability holds on some path.
example {P : PFunctor.{uA, uB}} [∀ a, Finite (P.B a)] [∀ a, MeasurableSpace (P.B a)]
    [∀ a, MeasurableSingletonClass (P.B a)] (ν : (a : P.A) → Measure (P.B a))
    [∀ a, IsProbabilityMeasure (ν a)] {α : Type} (post : α → Prop) [DecidablePred post]
    (t : FreeM P α)
    (h : 0 < t.wpFold (OpSpec.lintegral ν) fun x => if post x then 1 else 0) :
    t.wpFold (OpSpec.angelic P) post := by
  have : ∀ a, Nonempty (P.B a) := fun a => (ν a).nonempty_of_neZero
  rw [← Display.toOpSpec_single]
  refine wpFold_toOpSpec_of_one_sub_slack_lt (Display.single P) ν (obs := fun _ => 0)
    (fun a G hG => ?_) post t (by rwa [slack_zero, tsub_self])
  rw [Display.containsMarked_single_iff, Set.not_nonempty_iff_eq_empty] at hG
  rw [hG, measure_empty]

/-! ## The threshold is attained -/

/-- One position, two directions. -/
abbrev Coin : PFunctor.{0, 0} := monomial Unit Bool

/-- One coin. -/
def flip : FreeM Coin Bool :=
  FreeM.liftBind () pure

section Coin

variable [∀ a, MeasurableSpace (Coin.B a)] [∀ a, MeasurableSingletonClass (Coin.B a)]
  (ν : (a : Coin.A) → Measure (Coin.B a)) (hν : ∀ b : Bool, ν () {b} = 2⁻¹)

include hν

-- The postcondition "heads" has probability one half.
example : flip.wpFold (OpSpec.lintegral ν) (fun x => if x = true then 1 else 0) = 2⁻¹ := by
  have : Fintype (Coin.B ()) := inferInstanceAs (Fintype Bool)
  rw [flip, wpFold_liftBind, OpSpec.lintegral_apply, lintegral_fintype]
  simp [wpFold_pure, hν]

omit hν in
-- One minus the slack is one half as well.
example : 1 - slack (fun _ => 2⁻¹) flip = 2⁻¹ := by
  have : ∀ a, Nonempty (Coin.B a) := fun _ => ⟨true⟩
  have hslack : slack (fun _ : Coin.A => (2 : ℝ≥0∞)⁻¹) flip = (1 - 2⁻¹) * 1 :=
    slack_liftBind_of_forall_eq (P := Coin) _ () fun b => slack_pure _ b
  rw [hslack, mul_one, ENNReal.one_sub_inv_two, ENNReal.one_sub_inv_two]

omit hν in
-- No selected tree with both answers marked has "heads" at every leaf.
example : ¬ flip.wpFold (Display.all Coin).toOpSpec (fun x => x = true) := by
  rw [Display.toOpSpec_all]
  exact fun h => Bool.false_ne_true (h false)

end Coin

/-! ## Two of three answers -/

section TwoOfThree

open PFunctor.DisplaySelectedTest

instance : ∀ a, Fintype (P.B a) := fun _ => inferInstanceAs (Fintype (Fin 3))

/-- Two answers, each one of three with equal probability. One minus the slack is `5 / 9` and
the answers differ with probability `6 / 9`, so a selected tree with two answers at every request
and different answers at every leaf exists. -/
example [∀ a, MeasurableSpace (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)]
    (hν : ∀ b : Fin 3, ν () {b} = 3⁻¹) :
    Nonempty (Display.Selected (Display.subsetsOfCard fun _ => 2)
      (fun x : Fin 3 × Fin 3 => PLift (x.1 ≠ x.2)) askTwice) := by
  have : ∀ a, Nonempty (P.B a) := fun _ => ⟨(0 : Fin 3)⟩
  have hc : 3 * (3 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hc0 : (3 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by norm_num)
  have hctop : (3 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by norm_num)
  have hsub : 1 - (3 : ℝ≥0∞)⁻¹ = 2 * 3⁻¹ :=
    ENNReal.sub_eq_of_eq_add hctop (by rw [← hc]; ring)
  -- The slack is `(2 / 3) ^ 2`.
  have hslack : slack (fun _ : P.A => (3 : ℝ≥0∞)⁻¹) askTwice = 2 * 3⁻¹ * (2 * 3⁻¹) := by
    have hsecond : ∀ first, slack (fun _ : P.A => (3 : ℝ≥0∞)⁻¹) (askSecond first) = 2 * 3⁻¹ :=
      fun first =>
        (slack_liftBind_of_forall_eq (P := P) _ () fun b => slack_pure _ (first, b)).trans
          (by rw [mul_one, hsub])
    exact (slack_liftBind_of_forall_eq (P := P) _ () hsecond).trans (by rw [hsub])
  -- The answers differ with probability `6 / 9`.
  have hval : askTwice.wpFold (OpSpec.lintegral ν)
      (fun x => if x.1 ≠ x.2 then 1 else 0) = 6 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) := by
    simp only [askTwice, askSecond, wpFold_liftBind, wpFold_pure, OpSpec.lintegral_apply,
      lintegral_fintype, hν]
    change ∑ x : Fin 3, (∑ y : Fin 3, (if x ≠ y then (1 : ℝ≥0∞) else 0) * 3⁻¹) * 3⁻¹ = _
    simp [Fin.sum_univ_three]
    ring
  refine nonempty_selected_of_one_sub_slack_lt _ ν (obs := fun _ => (3 : ℝ≥0∞)⁻¹)
    (fun a G hG => ?_) _ askTwice ?_
  · refine (measure_le_of_not_containsMarked_subsetsOfCard ν (fun _ => 2) a
      (fun b => (hν b).le) G hG).trans_eq ?_
    simp
  · rw [hslack, hval]
    have hnine : (1 : ℝ≥0∞) = 9 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) := by
      calc (1 : ℝ≥0∞) = 3 * 3⁻¹ * (3 * 3⁻¹) := by rw [hc, one_mul]
        _ = 9 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) := by ring
    have hd0 : (3 : ℝ≥0∞)⁻¹ * 3⁻¹ ≠ 0 := mul_ne_zero hc0 hc0
    have hdtop : (3 : ℝ≥0∞)⁻¹ * 3⁻¹ ≠ ∞ := ENNReal.mul_ne_top hctop hctop
    refine ENNReal.sub_lt_of_lt_add ?_ ?_
    · rw [hnine]
      calc 2 * (3 : ℝ≥0∞)⁻¹ * (2 * 3⁻¹) = 4 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) := by ring
        _ ≤ 9 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) := by gcongr; norm_num
    · calc (1 : ℝ≥0∞) = 9 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) := hnine
        _ < 9 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) + (3 : ℝ≥0∞)⁻¹ * 3⁻¹ :=
            ENNReal.lt_add_right (ENNReal.mul_ne_top (by norm_num) hdtop) hd0
        _ = 6 * ((3 : ℝ≥0∞)⁻¹ * 3⁻¹) + 2 * (3 : ℝ≥0∞)⁻¹ * (2 * 3⁻¹) := by ring

end TwoOfThree

end PolyFunTest.FreeFinder

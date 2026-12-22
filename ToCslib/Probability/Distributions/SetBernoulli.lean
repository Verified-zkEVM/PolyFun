/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.Powerset

/-!
# Independent trials on a finite type, as finite sums

Each element `i` of a finite set `s` is taken with weight `p i` and left out with weight `q i`.
The subset `t` of `s` then has the weight `(∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i`. With
`q i = 1 - p i` this is the product of Bernoulli distributions on the subsets of `s`, with one
parameter for each element. Mathlib's `ProbabilityTheory.setBernoulli` is that measure for one
parameter shared by every element. The statements here are finite sums and use no measure.

## Main statements

* `Finset.sum_powerset_prod_mul_prod_sdiff_mul_sum`: pointing. A subset with one of its elements
  marked is an element that is taken, together with a subset of the other elements.
* `Finset.sum_powerset_prod_mul_prod_sdiff_mul_sum_eq`: the mean total of a weight over the
  random subset is the sum of each weight times the weight with which its element is taken.
* `ENNReal.sum_prod_mul_prod_compl_one_sub`: over `ℝ≥0∞` the weights of the subsets sum to one.
* `ENNReal.sum_mul_le_add_mul_sum_indicator`: the weight of the random subset is bounded through
  the subsets of a family `good`, when every subset outside the family has weight at most `obs`.
-/

public section

open scoped ENNReal

namespace Finset

variable {ι : Type*} [DecidableEq ι]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Pointing.** Take each `i ∈ s` with weight `p i` and leave it out with weight `q i`. A
subset with one of its elements marked is an element that is taken, together with a subset of
the other elements. -/
theorem sum_powerset_prod_mul_prod_sdiff_mul_sum (p q : ι → R) (s : Finset ι)
    (h : Finset ι → ι → R) :
    ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * (∏ i ∈ s \ t, q i) * ∑ i ∈ t, h t i =
      ∑ i ∈ s, p i * ∑ t ∈ (s.erase i).powerset,
        (∏ j ∈ t, p j) * (∏ j ∈ s.erase i \ t, q j) * h (insert i t) i := by
  calc ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * (∏ i ∈ s \ t, q i) * ∑ i ∈ t, h t i
      = ∑ t ∈ s.powerset, ∑ i ∈ s,
          if i ∈ t then (∏ i ∈ t, p i) * (∏ i ∈ s \ t, q i) * h t i else 0 := by
        refine sum_congr rfl fun t ht => ?_
        rw [mul_sum, sum_ite_mem, inter_eq_right.2 (mem_powerset.1 ht)]
    _ = ∑ i ∈ s, ∑ t ∈ s.powerset,
          if i ∈ t then (∏ i ∈ t, p i) * (∏ i ∈ s \ t, q i) * h t i else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        have hs : s.powerset = (insert i (s.erase i)).powerset := by rw [insert_erase hi]
        have h0 : ∑ t ∈ (s.erase i).powerset,
            (if i ∈ t then (∏ i ∈ t, p i) * (∏ i ∈ s \ t, q i) * h t i else 0) = 0 :=
          sum_eq_zero fun t ht => ite_eq_right fun hit => notMem_erase i s (mem_powerset.1 ht hit)
        rw [hs, sum_powerset_insert (notMem_erase i s), h0, zero_add, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hit : i ∉ t := fun hit => notMem_erase i s (mem_powerset.1 ht hit)
        have hsd : s \ insert i t = s.erase i \ t := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_erase]
          tauto
        rw [ite_eq_left (mem_insert_self i t), prod_insert hit, hsd]
        ring

/-- Take each `i ∈ s` with weight `p i` and leave it out with weight `q i`, where
`p i + q i = 1`. The mean total of `w` over the subset is the sum of `p i * w i`. -/
theorem sum_powerset_prod_mul_prod_sdiff_mul_sum_eq (p q : ι → R) (s : Finset ι)
    (hpq : ∀ i ∈ s, p i + q i = 1) (w : ι → R) :
    ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * (∏ i ∈ s \ t, q i) * ∑ i ∈ t, w i =
      ∑ i ∈ s, p i * w i := by
  rw [sum_powerset_prod_mul_prod_sdiff_mul_sum p q s fun _ i => w i]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, ← prod_add, prod_eq_one fun j hj => hpq j (mem_of_mem_erase hj), one_mul]

end CommSemiring

end Finset

namespace ENNReal

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Take each element with probability `p b`. The weights of the subsets sum to one. -/
theorem sum_prod_mul_prod_compl_one_sub (p : B → ℝ≥0∞) (hp : ∀ b, p b ≤ 1) :
    ∑ R : Finset B, (∏ b ∈ R, p b) * ∏ b ∈ Rᶜ, (1 - p b) = 1 := by
  rw [← Fintype.prod_add]
  exact Finset.prod_eq_one fun b _ => add_tsub_cancel_of_le (hp b)

/-- Take each element with probability `p b`. The mean weight of the subset is the sum of
`w b * p b`. -/
theorem sum_prod_mul_prod_compl_one_sub_mul_sum (p : B → ℝ≥0∞) (hp : ∀ b, p b ≤ 1)
    (w : B → ℝ≥0∞) :
    ∑ R : Finset B, (∏ b ∈ R, p b) * (∏ b ∈ Rᶜ, (1 - p b)) * ∑ b ∈ R, w b =
      ∑ b, w b * p b := by
  have h := Finset.sum_powerset_prod_mul_prod_sdiff_mul_sum_eq p (fun b => 1 - p b) Finset.univ
    (fun b _ => add_tsub_cancel_of_le (hp b)) w
  simp only [Finset.powerset_univ, ← Finset.compl_eq_univ_sdiff] at h
  rw [h]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Take each element with probability `p b`, and let `w` be weights with total at most one.
If every subset outside the family `good` has weight at most `obs`, the mean weight of the
subset is at most `obs` plus `1 - obs` times the mean weight of the subset on the event that it
is in `good`. -/
theorem sum_mul_le_add_mul_sum_indicator (w p : B → ℝ≥0∞) (hw : ∑ b, w b ≤ 1)
    (hp : ∀ b, p b ≤ 1) (good : Set (Finset B)) {obs : ℝ≥0∞}
    (hobs : ∀ R : Finset B, R ∉ good → ∑ b ∈ R, w b ≤ obs) :
    ∑ b, w b * p b ≤ obs + (1 - obs) *
      ∑ R : Finset B, (∏ b ∈ R, p b) * (∏ b ∈ Rᶜ, (1 - p b)) *
        good.indicator (fun R => ∑ b ∈ R, w b) R := by
  -- One inequality for each subset.
  have hone : ∀ R : Finset B, ∑ b ∈ R, w b ≤
      obs + (1 - obs) * good.indicator (fun R => ∑ b ∈ R, w b) R := by
    intro R
    have hR1 : ∑ b ∈ R, w b ≤ 1 :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ R)).trans hw
    by_cases hR : R ∈ good
    · rw [Set.indicator_of_mem hR]
      rcases le_total obs 1 with hobs1 | hobs1
      · calc ∑ b ∈ R, w b = (obs + (1 - obs)) * ∑ b ∈ R, w b := by
              rw [add_tsub_cancel_of_le hobs1, one_mul]
          _ = obs * ∑ b ∈ R, w b + (1 - obs) * ∑ b ∈ R, w b := add_mul _ _ _
          _ ≤ obs + (1 - obs) * ∑ b ∈ R, w b := by
              gcongr
              exact mul_le_of_le_one_right' hR1
      · exact (hR1.trans hobs1).trans le_self_add
    · rw [Set.indicator_of_notMem hR, mul_zero, add_zero]
      exact hobs R hR
  calc ∑ b, w b * p b
      = ∑ R : Finset B, (∏ b ∈ R, p b) * (∏ b ∈ Rᶜ, (1 - p b)) * ∑ b ∈ R, w b :=
        (sum_prod_mul_prod_compl_one_sub_mul_sum p hp w).symm
    _ ≤ ∑ R : Finset B, (∏ b ∈ R, p b) * (∏ b ∈ Rᶜ, (1 - p b)) *
          (obs + (1 - obs) * good.indicator (fun R => ∑ b ∈ R, w b) R) :=
        Finset.sum_le_sum fun R _ => mul_le_mul_right (hone R) _
    _ = (∑ R : Finset B, (∏ b ∈ R, p b) * ∏ b ∈ Rᶜ, (1 - p b)) * obs + (1 - obs) *
          ∑ R : Finset B, (∏ b ∈ R, p b) * (∏ b ∈ Rᶜ, (1 - p b)) *
            good.indicator (fun R => ∑ b ∈ R, w b) R := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun R _ => by ring
    _ = _ := by rw [sum_prod_mul_prod_compl_one_sub p hp, one_mul]

end ENNReal

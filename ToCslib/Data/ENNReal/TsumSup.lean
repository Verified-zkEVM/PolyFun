/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Countable sums of suprema in `ℝ≥0∞`

A sum of suprema is at most the supremum of the sums taken over choice functions: the choices in
the summands are independent of each other. The statement holds for finite sums and, by taking the
supremum over finite partial sums, for unconditional sums.

## Main results

* `ENNReal.finset_sum_iSup_le_iSup_sum`: the case of finite sums.
* `ENNReal.tsum_iSup_le_iSup_tsum`: the case of unconditional sums.
-/

public section

open scoped ENNReal

namespace ENNReal
/-- A finite sum of suprema is at most the supremum, over choice functions, of the sums. -/
theorem finset_sum_iSup_le_iSup_sum {ι : Type*} {J : ι → Type*}
    [hne : ∀ i, Nonempty (J i)] (g : (i : ι) → J i → ℝ≥0∞) (s : Finset ι) :
    ∑ i ∈ s, ⨆ j, g i j ≤ ⨆ (f : ∀ i, J i), ∑ i ∈ s, g i (f i) := by
  classical
  have : Nonempty (∀ i, J i) := ⟨fun i ↦ (hne i).some⟩
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  calc (⨆ j, g a j) + ∑ i ∈ s, ⨆ j, g i j
      ≤ (⨆ j, g a j) + ⨆ (f : ∀ i, J i), ∑ i ∈ s, g i (f i) := add_le_add le_rfl ih
    _ = ⨆ j, ⨆ (f : ∀ i, J i), (g a j + ∑ i ∈ s, g i (f i)) := by
        rw [ENNReal.iSup_add]; congr 1; ext j; rw [ENNReal.add_iSup]
    _ ≤ ⨆ (f : ∀ i, J i), (g a (f a) + ∑ i ∈ s, g i (f i)) := by
        refine iSup_le fun j ↦ iSup_le fun f ↦ ?_
        refine le_iSup_of_le (Function.update f a j) (le_of_eq ?_)
        rw [Function.update_self]
        exact congrArg _ <| Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]

/-- A countable sum of suprema is at most the supremum, over choice functions, of the sums. -/
theorem tsum_iSup_le_iSup_tsum {ι : Type*} {J : ι → Type*}
    [∀ i, Nonempty (J i)] (g : (i : ι) → J i → ℝ≥0∞) :
    ∑' i, ⨆ j, g i j ≤ ⨆ (f : ∀ i, J i), ∑' i, g i (f i) := by
  classical
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (finset_sum_iSup_le_iSup_sum g s).trans
    (iSup_mono fun f ↦ sum_le_tsum _)

end ENNReal

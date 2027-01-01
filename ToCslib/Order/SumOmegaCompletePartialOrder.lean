/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.Sum.Order

/-!
# Disjoint sums of omega-CPOs

The default order on `α ⊕ β` keeps the two summands incomparable. Every increasing sequence
stays in the summand of its first term, and its supremum is computed there. This makes the sum
of two omega-CPOs an omega-CPO, with continuous inclusions. Case analysis is continuous when both
branches are.

## Main definitions

* `Sum.omegaCompletePartialOrder`: the omega-CPO structure on a disjoint sum.
* `Sum.inlChain`: the left components of an increasing sequence that starts in the left summand.
* `Sum.elimContinuous`: case analysis on a disjoint sum, as a continuous map.

## Main statements

* `Sum.ωSup_eq_inl`: an increasing sequence that starts in the left summand has its supremum
  there.
* `Sum.ωScottContinuous_inl`, `Sum.ωScottContinuous_inr`, `Sum.ωScottContinuous_elim`: the
  inclusions are continuous, and case analysis is continuous when both branches are.
-/

public section

-- upstream candidate: disjoint sums for Mathlib's omega-CPO API.

open OmegaCompletePartialOrder

namespace Sum

variable {α β : Type*} [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β]

/-- A chain initially in the left summand stays there. -/
theorem chain_eq_inl (c : Chain (α ⊕ β)) {a : α} (h : c 0 = inl a) (n : ℕ) : ∃ x, c n = inl x := by
  have hn : c 0 ≤ c n := c.monotone (Nat.zero_le n)
  cases heq : c n with
  | inl x => exact ⟨x, rfl⟩
  | inr x => rw [h, heq] at hn; exact (not_inl_le_inr hn).elim

/-- The left components of a chain in the left summand. -/
noncomputable def inlChain (c : Chain (α ⊕ β)) {a : α} (h : c 0 = inl a) : Chain α where
  toFun n := (chain_eq_inl c h n).choose
  monotone' i j hij := by
    have hc : c i ≤ c j := c.monotone hij
    rwa [(chain_eq_inl c h i).choose_spec, (chain_eq_inl c h j).choose_spec, inl_le_inl_iff] at hc

@[simp] theorem inl_inlChain (c : Chain (α ⊕ β)) {a : α} (h : c 0 = inl a) (n : ℕ) :
    inl (inlChain c h n) = c n := (chain_eq_inl c h n).choose_spec.symm

/-- A chain in the left summand has its least upper bound there. -/
theorem isLUB_inlChain (c : Chain (α ⊕ β)) {a : α} (h : c 0 = inl a) :
    IsLUB (Set.range c) (inl (ωSup (inlChain c h))) := by
  refine ⟨?_, fun bound hb => ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [← inl_inlChain c h, inl_le_inl_iff]
    exact le_ωSup _ n
  · cases bound with
    | inl b =>
        refine inl_le_inl_iff.mpr (ωSup_le _ _ fun n => ?_)
        rw [← inl_le_inl_iff (β := β), inl_inlChain]
        exact hb (Set.mem_range_self n)
    | inr b =>
        have hn := hb (Set.mem_range_self 0)
        rw [h] at hn
        exact (not_inl_le_inr hn).elim

/-- An increasing sequence in a disjoint sum has a least upper bound. -/
theorem exists_isLUB_chain (c : Chain (α ⊕ β)) : ∃ x, IsLUB (Set.range c) x := by
  cases h : c 0 with
  | inl a => exact ⟨_, isLUB_inlChain c h⟩
  | inr b =>
      have hs : c.map ⟨swap, swap_monotone⟩ 0 = inl b := congrArg swap h
      obtain ⟨hub, hleast⟩ := isLUB_inlChain _ hs
      refine ⟨inr (ωSup (inlChain _ hs)), ?_, fun bound hb => ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact swap_le_swap_iff.mp (hub (Set.mem_range_self n))
      · refine swap_le_swap_iff.mp (hleast ?_)
        rintro _ ⟨n, rfl⟩
        exact swap_monotone (hb (Set.mem_range_self n))

/-- The omega-CPO structure on a disjoint sum: the supremum of an increasing sequence is its least
upper bound (`Sum.exists_isLUB_chain`). -/
noncomputable instance omegaCompletePartialOrder : OmegaCompletePartialOrder (α ⊕ β) where
  ωSup c := (exists_isLUB_chain c).choose
  le_ωSup c n := (exists_isLUB_chain c).choose_spec.1 (Set.mem_range_self n)
  ωSup_le c _ hx := (exists_isLUB_chain c).choose_spec.2 (Set.forall_mem_range.mpr hx)

/-- A chain in the left summand has its supremum in the left summand. -/
theorem ωSup_eq_inl (c : Chain (α ⊕ β)) {a : α} (h : c 0 = inl a) :
    ωSup c = inl (ωSup (inlChain c h)) :=
  (ωSup_eq_of_isLUB (isLUB_inlChain c h)).symm

/-- The left inclusion is continuous for the disjoint sum order. -/
@[fun_prop] theorem ωScottContinuous_inl : ωScottContinuous (inl : α → α ⊕ β) := by
  refine .of_monotone_map_ωSup ⟨inl_mono, fun c => ?_⟩
  rw [ωSup_eq_inl _ (a := c 0) rfl]
  congr 2
  ext n
  exact (Sum.inl.inj (inl_inlChain _ rfl n)).symm

/-- Swapping the two summands is continuous. -/
@[fun_prop] theorem ωScottContinuous_swap : ωScottContinuous (swap : α ⊕ β → β ⊕ α) := by
  refine .of_monotone_map_ωSup ⟨swap_monotone, fun c => ωSup_eq_of_isLUB ⟨?_, fun bound hb => ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact swap_monotone (le_ωSup c n)
  · rw [← swap_le_swap_iff, swap_swap]
    refine ωSup_le _ _ fun n => ?_
    rw [← swap_le_swap_iff, swap_swap]
    exact hb (Set.mem_range_self n)

/-- The right inclusion is continuous for the disjoint sum order. -/
@[fun_prop] theorem ωScottContinuous_inr : ωScottContinuous (inr : β → α ⊕ β) :=
  ωScottContinuous_swap.comp ωScottContinuous_inl

variable {γ : Type*} [OmegaCompletePartialOrder γ]

/-- Case analysis on a disjoint sum is continuous when each branch is. -/
@[fun_prop] theorem ωScottContinuous_elim (f : α →𝒄 γ) (g : β →𝒄 γ) :
    ωScottContinuous (Sum.elim f g) := by
  have mono : Monotone (Sum.elim f g) := by
    rintro _ _ (h | h)
    exacts [f.monotone h, g.monotone h]
  refine .of_monotone_map_ωSup ⟨mono, fun c => ?_⟩
  -- The sequence is the image of a sequence `d` in one summand, where its supremum is computed.
  cases h : c 0 with
  | inl a =>
      obtain ⟨d, rfl⟩ : ∃ d : Chain α, c = d.map ⟨inl, inl_mono⟩ :=
        ⟨_, Chain.ext (funext fun n => (inl_inlChain c h n).symm)⟩
      rw [← ωScottContinuous_inl.map_ωSup]
      exact f.continuous d
  | inr b =>
      obtain ⟨d, rfl⟩ : ∃ d : Chain β, c = d.map ⟨inr, inr_mono⟩ := by
        have hswap := inl_inlChain (c.map ⟨swap, swap_monotone⟩) (a := b) (congrArg swap h)
        exact ⟨_, Chain.ext (funext fun n => swap_injective (hswap n).symm)⟩
      rw [← ωScottContinuous_inr.map_ωSup]
      exact g.continuous d

/-- Continuous case analysis on a disjoint sum. -/
@[expose] noncomputable def elimContinuous (f : α →𝒄 γ) (g : β →𝒄 γ) : (α ⊕ β) →𝒄 γ :=
  .ofFun (Sum.elim f g) (ωScottContinuous_elim f g)

end Sum

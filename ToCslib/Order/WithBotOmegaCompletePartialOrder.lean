/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.WithBot

/-!
# Lifting an omega-CPO

Adjoining a fresh bottom preserves omega-completeness and the order within
defined values. This is the lift used for lazy values: a defined pair whose
fields are partial can acquire more information without changing its tag.

## Main definitions

* `WithBot.omegaCompletePartialOrder`: the omega-CPO structure on `WithBot α`.
* `WithBot.unbotChain`: the tail of a lifted increasing sequence from a given defined term on,
  as a sequence in `α`.
* `WithBot.coeContinuous`: the inclusion of `α` into `WithBot α`, as a continuous map.
* `WithBot.extend`: the strict extension of a continuous map to `WithBot α`.

## Main statements

* `WithBot.ωSup_eq_coe_unbotChain`: a sequence with a defined term has the supremum of its
  defined tail.
* `WithBot.ωSup_eq_bot_iff`: the supremum is bottom exactly when every term is bottom.
-/

public section

-- upstream candidate: bottom lifting for Mathlib's omega-CPO API.

open OmegaCompletePartialOrder

namespace WithBot

variable {α : Type*} [OmegaCompletePartialOrder α]

/-- A lifted chain stays defined after its first defined element. -/
theorem tail_ne_bot (c : Chain (WithBot α)) (k : ℕ) (hk : c k ≠ ⊥) (n : ℕ) :
    c (k + n) ≠ ⊥ :=
  ne_bot_of_le_ne_bot hk (c.monotone (Nat.le_add_right k n))

/-- Once a lifted chain becomes defined, its remaining values form a chain in
the original domain. -/
@[expose] def unbotChain (c : Chain (WithBot α)) (k : ℕ) (hk : c k ≠ ⊥) : Chain α where
  toFun n := (c (k + n)).unbot (tail_ne_bot c k hk n)
  monotone' _ _ h := unbot_mono _ _ (c.monotone (Nat.add_le_add_left h k))

private theorem isLUB_unbotChain (c : Chain (WithBot α)) (k : ℕ) (hk : c k ≠ ⊥) :
    IsLUB (Set.range c) (↑(ωSup (unbotChain c k hk)) : WithBot α) := by
  refine ⟨?_, fun bound hbound => ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine le_trans (c.monotone (Nat.le_add_left n k)) ?_
    exact (unbot_le_iff (tail_ne_bot c k hk n)).mp (le_ωSup (unbotChain c k hk) n)
  · lift bound to α using ne_bot_of_le_ne_bot hk (hbound (Set.mem_range_self k))
    refine coe_le_coe.mpr (ωSup_le _ _ fun n => ?_)
    exact (unbot_le_iff _).mpr (hbound (Set.mem_range_self (k + n)))

/-- Every increasing sequence in the lifted order has a least upper bound. -/
theorem exists_isLUB_chain (c : Chain (WithBot α)) : ∃ x, IsLUB (Set.range c) x := by
  by_cases! h : ∃ k, c k ≠ ⊥
  · obtain ⟨k, hk⟩ := h
    exact ⟨_, isLUB_unbotChain c k hk⟩
  · refine ⟨⊥, ?_, fun _ _ => bot_le⟩
    rintro _ ⟨n, rfl⟩
    exact (h n).le

/-- The supremum of a lifted chain is bottom precisely when every term is
bottom, and otherwise is the lifted supremum of its defined tail. -/
noncomputable instance omegaCompletePartialOrder : OmegaCompletePartialOrder (WithBot α) where
  ωSup c := (exists_isLUB_chain c).choose
  le_ωSup c n := (exists_isLUB_chain c).choose_spec.1 (Set.mem_range_self n)
  ωSup_le c _ hx := (exists_isLUB_chain c).choose_spec.2 (Set.forall_mem_range.mpr hx)

/-- A nonbottom tail computes the supremum of the whole lifted chain. -/
theorem ωSup_eq_coe_unbotChain (c : Chain (WithBot α)) (k : ℕ) (hk : c k ≠ ⊥) :
    ωSup c = ↑(ωSup (unbotChain c k hk)) :=
  (ωSup_eq_of_isLUB (isLUB_unbotChain c k hk)).symm

/-- A lifted chain has no information exactly when every term is bottom. -/
theorem ωSup_eq_bot_iff (c : Chain (WithBot α)) : ωSup c = ⊥ ↔ ∀ n, c n = ⊥ := by
  simp only [← le_bot_iff, ωSup_le_iff]

/-- Including defined values preserves suprema of increasing sequences. -/
@[fun_prop] theorem ωScottContinuous_coe : ωScottContinuous (fun x : α => (x : WithBot α)) := by
  refine .of_monotone_map_ωSup ⟨coe_mono, fun c => ωSup_eq_of_isLUB ⟨?_, fun bound hb => ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact coe_le_coe.mpr (le_ωSup c n)
  · obtain ⟨b, rfl, _⟩ := coe_le_iff.mp (hb (Set.mem_range_self 0))
    exact coe_le_coe.mpr (ωSup_le c b fun n => coe_le_coe.mp (hb (Set.mem_range_self n)))

/-- The inclusion of a value into its lifted domain. -/
@[expose] noncomputable def coeContinuous : α →𝒄 WithBot α :=
  .ofFun (fun x => (x : WithBot α)) ωScottContinuous_coe

variable {β : Type*} [OmegaCompletePartialOrder β] [OrderBot β]

/-- Strict extension of a continuous map to a lifted argument. -/
@[expose] def extendFun (f : α →𝒄 β) : WithBot α → β := recBotCoe ⊥ f

@[simp] theorem extendFun_bot (f : α →𝒄 β) : extendFun f ⊥ = ⊥ := rfl

@[simp] theorem extendFun_coe (f : α →𝒄 β) (x : α) : extendFun f x = f x := rfl

theorem monotone_extendFun (f : α →𝒄 β) : Monotone (extendFun f) := by
  intro x y h
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
      obtain ⟨y, rfl, hxy⟩ := coe_le_iff.mp h
      exact f.monotone hxy

/-- Strict extension preserves increasing suprema, including chains that
become defined only after a finite delay. -/
@[fun_prop] theorem ωScottContinuous_extendFun (f : α →𝒄 β) : ωScottContinuous (extendFun f) := by
  refine .of_monotone_map_ωSup ⟨monotone_extendFun f, fun c => ?_⟩
  by_cases! h : ∃ k, c k ≠ ⊥
  · obtain ⟨k, hk⟩ := h
    have heq (n : ℕ) : f (unbotChain c k hk n) = extendFun f (c (k + n)) := by
      rw [← coe_unbot (c (k + n)) (tail_ne_bot c k hk n)]
      rfl
    rw [ωSup_eq_coe_unbotChain c k hk, extendFun_coe, f.continuous]
    refine le_antisymm (ωSup_le _ _ fun n => ?_) (ωSup_le _ _ fun n => ?_)
    · change f (unbotChain c k hk n) ≤ _
      rw [heq]
      exact le_ωSup (c.map ⟨extendFun f, monotone_extendFun f⟩) (k + n)
    · refine le_trans (monotone_extendFun f (c.monotone (Nat.le_add_left n k))) ?_
      change extendFun f (c (k + n)) ≤ _
      rw [← heq]
      exact le_ωSup ((unbotChain c k hk).map f.toOrderHom) n
  · rw [(ωSup_eq_bot_iff c).mpr h, extendFun_bot]
    refine le_antisymm bot_le (ωSup_le _ _ fun n => ?_)
    change extendFun f (c n) ≤ ⊥
    rw [h n, extendFun_bot]

/-- A continuous map extended strictly to a lifted domain. -/
@[expose] noncomputable def extend (f : α →𝒄 β) : WithBot α →𝒄 β :=
  .ofFun (extendFun f) (ωScottContinuous_extendFun f)

end WithBot

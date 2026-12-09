/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Logic.Function.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators

/-!
# No pair encoding of bit strings with constant overhead

No injective encoding of pairs of bit strings as bit strings stays within the total length of the
components plus a constant `K`. The `(n + 1) * 2 ^ n` pairs whose components have total length `n`
would need distinct strings of length at most `n + K`, and there are fewer than `2 ^ (n + K + 1)`
of those.

## Main statements

* `List.exists_add_lt_length_of_injective`: an injective encoding of pairs of bit strings encodes
  some pair with more than `K` bits beyond its components, for every `K`.
-/

public section

-- upstream candidate

/-- **No pair encoding with constant overhead.** An injective encoding of pairs of bit strings as
bit strings encodes some pair with more than `K` bits beyond its components, for every `K`. -/
theorem List.exists_add_lt_length_of_injective {e : List Bool × List Bool → List Bool}
    (he : Function.Injective e) (K : ℕ) :
    ∃ x y : List Bool, x.length + y.length + K < (e (x, y)).length := by
  by_contra! h
  set n := 2 ^ (K + 1) with hn
  -- A split point and a word of length `n` give a pair of total length `n`.
  let split : Fin (n + 1) × List.Vector Bool n → List Bool := fun kw =>
    e (kw.2.1.take kw.1, kw.2.1.drop kw.1)
  have hsplit : Function.Injective split := by
    rintro ⟨k, w⟩ ⟨k', w'⟩ hkw
    have h := he hkw
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have hk : (k : ℕ) = k' := by
      have := congrArg List.length h₁
      simp only [List.length_take, w.2, w'.2] at this
      have := k.isLt
      have := k'.isLt
      omega
    refine Prod.ext (Fin.ext hk) (Subtype.ext ?_)
    rw [← List.take_append_drop k w.1, ← List.take_append_drop k' w'.1, h₁, h₂]
  let g : Fin (n + 1) × List.Vector Bool n → (i : Fin (n + K + 1)) × List.Vector Bool i :=
    fun kw => ⟨⟨(split kw).length, by
      change (e (kw.2.1.take kw.1, kw.2.1.drop kw.1)).length < n + K + 1
      have := h (kw.2.1.take kw.1) (kw.2.1.drop kw.1)
      simp only [List.length_take, List.length_drop, kw.2.2] at this
      omega⟩, ⟨split kw, rfl⟩⟩
  have hg : Function.Injective g :=
    Function.Injective.of_comp (f := fun s : (i : Fin (n + K + 1)) × List.Vector Bool i => s.2.1)
      hsplit
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_prod, Fintype.card_fin, card_vector, Fintype.card_bool,
    Fintype.card_sigma] at hcard
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)] at hcard
  have hlt := Nat.geomSum_lt (s := Finset.range (n + K + 1)) le_rfl
    fun k hk => Finset.mem_range.1 hk
  have hpow : 2 ^ (n + K + 1) = n * 2 ^ n := by rw [add_assoc, pow_add, hn, mul_comm]
  rw [hpow] at hlt
  exact absurd (hcard.trans_lt hlt) (not_lt.2 (Nat.mul_le_mul_right _ (Nat.le_succ n)))

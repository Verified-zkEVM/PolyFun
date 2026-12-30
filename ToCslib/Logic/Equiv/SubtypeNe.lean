/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Logic.Equiv.Basic

/-!
# Complements of a point in sum and sigma types

The complement of a point in a sum type is the complement of that point in its own summand,
together with the other summand. The complement of a point `⟨a, b⟩` in a sigma type is the
points over another base point, together with the complement of `b` in the fibre over `a`.

## Main definitions

* `Equiv.subtypeNeInl`, `Equiv.subtypeNeInr`: the complement of a point in a sum type.
* `Sigma.subtypeNeMkOfSum`: the map into the complement of a point in a sigma type. It takes no
  decidability hypothesis.
* `Equiv.subtypeNeSigmaMk`: the complement of a point in a sigma type, as an equivalence. Its
  forward map compares base points, so it takes decidable equality on the base.

## Main statements

* `Sigma.subtypeNeMkOfSum_bijective`: the map into the complement is a bijection, with no
  decidability hypothesis.
-/

@[expose] public section

-- upstream candidate: Mathlib's `Mathlib/Logic/Equiv/Sum.lean`, beside `Equiv.subtypeSum`.

universe u v

namespace Equiv

variable {α : Type u} {β : Type v}

/-- The complement of a left point in a sum type: the complement of the point in the left
summand, or any point of the right summand. -/
def subtypeNeInl (a : α) : {d : α ⊕ β // d ≠ .inl a} ≃ {x : α // x ≠ a} ⊕ β :=
  Equiv.subtypeSum.trans <| Equiv.sumCongr
    (Equiv.subtypeEquivRight fun _ => not_congr Sum.inl.inj_iff)
    (Equiv.subtypeUnivEquiv fun _ => Sum.inr_ne_inl)

/-- The complement of a right point in a sum type: any point of the left summand, or the
complement of the point in the right summand. -/
def subtypeNeInr (b : β) : {d : α ⊕ β // d ≠ .inr b} ≃ α ⊕ {y : β // y ≠ b} :=
  Equiv.subtypeSum.trans <| Equiv.sumCongr
    (Equiv.subtypeUnivEquiv fun _ => Sum.inl_ne_inr)
    (Equiv.subtypeEquivRight fun _ => not_congr Sum.inr.inj_iff)

@[simp]
theorem subtypeNeInl_inl (a x : α) (h : (.inl x : α ⊕ β) ≠ .inl a) :
    subtypeNeInl a ⟨.inl x, h⟩ = .inl ⟨x, fun e => h (congrArg Sum.inl e)⟩ :=
  rfl

@[simp]
theorem subtypeNeInl_inr (a : α) (y : β) (h : (.inr y : α ⊕ β) ≠ .inl a) :
    subtypeNeInl a ⟨.inr y, h⟩ = .inr y :=
  rfl

@[simp]
theorem subtypeNeInl_symm_inl (a : α) (x : {x : α // x ≠ a}) :
    ((subtypeNeInl (β := β) a).symm (.inl x) : α ⊕ β) = .inl x.val :=
  rfl

@[simp]
theorem subtypeNeInl_symm_inr (a : α) (y : β) :
    ((subtypeNeInl a).symm (.inr y) : α ⊕ β) = .inr y :=
  rfl

@[simp]
theorem subtypeNeInr_inl (b : β) (x : α) (h : (.inl x : α ⊕ β) ≠ .inr b) :
    subtypeNeInr b ⟨.inl x, h⟩ = .inl x :=
  rfl

@[simp]
theorem subtypeNeInr_inr (b y : β) (h : (.inr y : α ⊕ β) ≠ .inr b) :
    subtypeNeInr b ⟨.inr y, h⟩ = .inr ⟨y, fun e => h (congrArg Sum.inr e)⟩ :=
  rfl

@[simp]
theorem subtypeNeInr_symm_inl (b : β) (x : α) :
    ((subtypeNeInr b).symm (.inl x) : α ⊕ β) = .inl x :=
  rfl

@[simp]
theorem subtypeNeInr_symm_inr (b : β) (y : {y : β // y ≠ b}) :
    ((subtypeNeInr (α := α) b).symm (.inr y) : α ⊕ β) = .inr y.val :=
  rfl

end Equiv

section Sigma

variable {α : Type u} {β : α → Type v}

/-- The two ways to differ from `⟨a, b⟩` in a sigma type: lie over another base point, or lie
over `a` and differ from `b`. This map takes no decidability hypothesis.
`Equiv.subtypeNeSigmaMk` is the equivalence whose inverse it is. -/
def Sigma.subtypeNeMkOfSum (a : α) (b : β a) :
    (Σ x : {x : α // x ≠ a}, β x.val) ⊕ {y : β a // y ≠ b} → {d : Σ x, β x // d ≠ ⟨a, b⟩}
  | .inl d => ⟨⟨d.1.val, d.2⟩, fun e => d.1.property (congrArg Sigma.fst e)⟩
  | .inr y => ⟨⟨a, y.val⟩, fun e => y.property (sigma_mk_injective e)⟩

@[simp]
theorem Sigma.subtypeNeMkOfSum_inl (a : α) (b : β a) (d : Σ x : {x : α // x ≠ a}, β x.val) :
    (Sigma.subtypeNeMkOfSum a b (.inl d) : Σ x, β x) = ⟨d.1.val, d.2⟩ :=
  rfl

@[simp]
theorem Sigma.subtypeNeMkOfSum_inr (a : α) (b : β a) (y : {y : β a // y ≠ b}) :
    (Sigma.subtypeNeMkOfSum a b (.inr y) : Σ x, β x) = ⟨a, y.val⟩ :=
  rfl

/-- The map into the complement of a point in a sigma type is a bijection. This is a
proposition, so it takes no decidability hypothesis. -/
theorem Sigma.subtypeNeMkOfSum_bijective (a : α) (b : β a) :
    Function.Bijective (Sigma.subtypeNeMkOfSum a b) := by
  constructor
  · rintro (⟨⟨x, hx⟩, y⟩ | ⟨y, hy⟩) (⟨⟨x', hx'⟩, y'⟩ | ⟨y', hy'⟩) h
    all_goals have h' := congrArg Subtype.val h
    all_goals simp only [Sigma.subtypeNeMkOfSum] at h'
    · obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp h'
      obtain rfl := eq_of_heq h''
      rfl
    · exact absurd (Sigma.mk.inj_iff.mp h').1 hx
    · exact absurd (Sigma.mk.inj_iff.mp h').1.symm hx'
    · obtain rfl := sigma_mk_injective h'
      rfl
  · rintro ⟨⟨x, y⟩, h⟩
    by_cases hx : x = a
    · subst hx
      exact ⟨.inr ⟨y, fun e => h (by rw [e])⟩, rfl⟩
    · exact ⟨.inl ⟨⟨x, hx⟩, y⟩, rfl⟩

/-- The complement of the point `⟨a, b⟩` in a sigma type: the points over another base point,
or the complement of `b` in the fibre over `a`. The forward map compares base points with `a`.
The inverse is `Sigma.subtypeNeMkOfSum`. -/
def Equiv.subtypeNeSigmaMk [DecidableEq α] (a : α) (b : β a) :
    {d : Σ x, β x // d ≠ ⟨a, b⟩} ≃ (Σ x : {x : α // x ≠ a}, β x.val) ⊕ {y : β a // y ≠ b} where
  toFun d :=
    if h : d.val.1 = a then .inr ⟨h ▸ d.val.2, fun e => d.property (Sigma.eq h e)⟩
    else .inl ⟨⟨d.val.1, h⟩, d.val.2⟩
  invFun := Sigma.subtypeNeMkOfSum a b
  left_inv := by
    rintro ⟨⟨x, y⟩, hd⟩
    by_cases h : x = a
    · subst h
      simp [Sigma.subtypeNeMkOfSum]
    · simp [h, Sigma.subtypeNeMkOfSum]
  right_inv := by
    rintro (⟨⟨x, hx⟩, y⟩ | ⟨y, hy⟩)
    · simp [Sigma.subtypeNeMkOfSum, hx]
    · simp [Sigma.subtypeNeMkOfSum]

@[simp]
theorem Equiv.coe_subtypeNeSigmaMk_symm [DecidableEq α] (a : α) (b : β a) :
    ⇑(Equiv.subtypeNeSigmaMk a b).symm = Sigma.subtypeNeMkOfSum a b :=
  rfl

end Sigma

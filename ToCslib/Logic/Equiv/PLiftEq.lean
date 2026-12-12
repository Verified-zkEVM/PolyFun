/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Logic.Equiv.Option

/-!
# Dependent functions on the values equal to a point

A dependent function whose argument carries a proof that it equals `c` is a value at `c`. The
proof is wrapped in `PLift`, so the argument lives in `Type`. The same holds for an optional
point: the function has a value when the point is `some b`, and no argument when it is `none`.

## Main definitions

* `Equiv.piPLiftEqEquiv`: `((b : β) → PLift (b = c) → X b) ≃ X c`.
* `Equiv.sigmaOptionPiPLiftEquiv`:
  `(Σ c : Option β, (b : β) → PLift (c = some b) → X b) ≃ Option (Σ b, X b)`.
-/

@[expose] public section

universe u w

namespace Equiv

variable {β : Type u}

/-- A dependent function on the values equal to `c` is a value at `c`. -/
def piPLiftEqEquiv (c : β) (X : β → Sort w) : ((b : β) → PLift (b = c) → X b) ≃ X c where
  toFun f := f c ⟨rfl⟩
  invFun x b h := h.down ▸ x
  left_inv f := by funext b ⟨h⟩; subst h; rfl
  right_inv _ := rfl

@[simp]
theorem piPLiftEqEquiv_apply (c : β) (X : β → Sort w) (f : (b : β) → PLift (b = c) → X b) :
    piPLiftEqEquiv c X f = f c ⟨rfl⟩ :=
  rfl

@[simp]
theorem piPLiftEqEquiv_symm_apply_self (c : β) (X : β → Sort w) (x : X c) (h : PLift (c = c)) :
    (piPLiftEqEquiv c X).symm x c h = x :=
  rfl

/-- An optional point with a dependent function on the value it holds is nothing, or a point
with a value. -/
def sigmaOptionPiPLiftEquiv (X : β → Type w) :
    (Σ c : Option β, (b : β) → PLift (c = some b) → X b) ≃ Option (Σ b, X b) where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some c, k⟩ => some ⟨c, k c ⟨rfl⟩⟩
  invFun
    | none => ⟨none, fun _ h => nomatch h.down⟩
    | some ⟨c, x⟩ => ⟨some c, fun _ h => Option.some.inj h.down ▸ x⟩
  left_inv := by
    rintro ⟨_ | c, k⟩
    · exact congrArg (Sigma.mk none) (funext fun b => funext fun h => nomatch h.down)
    · refine congrArg (Sigma.mk (some c)) (funext fun b => funext fun ⟨h⟩ => ?_)
      cases h; rfl
  right_inv := by rintro (_ | ⟨c, x⟩) <;> rfl

@[simp]
theorem sigmaOptionPiPLiftEquiv_none (X : β → Type w)
    (k : (b : β) → PLift ((none : Option β) = some b) → X b) :
    sigmaOptionPiPLiftEquiv X ⟨none, k⟩ = none :=
  rfl

@[simp]
theorem sigmaOptionPiPLiftEquiv_some (X : β → Type w) (c : β)
    (k : (b : β) → PLift (some c = some b) → X b) :
    sigmaOptionPiPLiftEquiv X ⟨some c, k⟩ = some ⟨c, k c ⟨rfl⟩⟩ :=
  rfl

end Equiv

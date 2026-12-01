/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Categorical.Backdoor
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Backdoored-morphism examples

Regression checks for `BdHom`, coPara 2-cells and the category `C_bd`. The generic examples use
the unit and associativity laws up to (III.1) and the category structure of `BdCat`. The examples
in `Type`, with its cartesian monoidal structure, compare a protocol that leaks its input on the
backdoor with one that leaks nothing. Discarding the leak is a 2-cell between them, but it is not
invertible, so the two are not identified by (III.1) and stay distinct in `C_bd`: the
identification may use only invertible 2-cells. Negating the leak is invertible, and identifies
two leaking protocols.
-/

@[expose] public section

namespace Interaction.Open.Categorical.BackdoorExamples

open CategoryTheory MonoidalCategory

/-! ## Generic laws -/

section Generic

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z : C}

example (f : BdHom X Y) : ((BdHom.id X).comp f).Equiv f := BdHom.id_comp_equiv f

example (f : BdHom X Y) (g : BdHom Y Z) {W : C} (h : BdHom Z W) :
    BdCat.mk ((f.comp g).comp h) = (BdCat.mk (f.comp (g.comp h)) : BdCat.of X ⟶ BdCat.of W) :=
  BdCat.mk_eq_mk_iff.2 (BdHom.comp_assoc_equiv f g h)

/-- `C_bd` is a Mathlib category, so the generic category laws apply to it. -/
example {P Q : BdCat C} (f : P ⟶ Q) : 𝟙 P ≫ f = f := Category.id_comp f

/-- The inclusion of `C` is a functor. -/
example (f : X ⟶ Y) (g : Y ⟶ Z) : BdCat.incl.map (f ≫ g) = BdCat.incl.map f ≫ BdCat.incl.map g :=
  BdCat.incl.map_comp f g

/-- Equivalence under (III.1) is isomorphism in the coPara hom-category. -/
example (f g : BdHom X Y) : f.Equiv g ↔ Nonempty (f ≅ g) := BdHom.equiv_iff_nonempty_iso

end Generic

/-! ## A leak and its discard in `Type` -/

/-- Output the input, and leak it on the backdoor. -/
def leak : BdHom (C := Type) Bool Bool := ⟨Bool, ↾ fun x => (x, x)⟩

/-- Output the input, and leak its negation on the backdoor. -/
def leakNot : BdHom (C := Type) Bool Bool := ⟨Bool, ↾ fun x => (x, !x)⟩

/-- Output the input, and leak nothing. -/
def quiet : BdHom (C := Type) Bool Bool := ⟨PUnit, ↾ fun x => (x, PUnit.unit)⟩

/-- Discarding the leak is a coPara 2-cell `leak ⇒ quiet`. -/
def discard : leak ⟶ quiet := ⟨↾ fun _ => PUnit.unit, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

/-- No 2-cell recovers the leak: there is none `quiet ⇒ leak`. -/
theorem isEmpty_quiet_to_leak : IsEmpty (quiet ⟶ leak) := by
  refine ⟨fun σ => ?_⟩
  have h₁ : σ.hom PUnit.unit = true := congrArg Prod.snd (types_congr_hom σ.w true)
  have h₂ : σ.hom PUnit.unit = false := congrArg Prod.snd (types_congr_hom σ.w false)
  exact Bool.false_ne_true (h₂.symm.trans h₁)

/-- The leaking and the quiet protocol are not equivalent under (III.1): `Bool` is not
isomorphic to `PUnit`, so the discard 2-cell is not invertible. -/
theorem not_leak_equiv_quiet : ¬ leak.Equiv quiet := by
  rintro ⟨c, -⟩
  have h : c.hom true = c.hom false := Subsingleton.elim (α := PUnit) _ _
  have h₁ : c.inv (c.hom true) = true := types_congr_hom c.hom_inv_id true
  have h₂ : c.inv (c.hom false) = false := types_congr_hom c.hom_inv_id false
  rw [h, h₂] at h₁
  exact Bool.false_ne_true h₁

/-- The discard 2-cell has no inverse. -/
example : ¬ IsIso discard := fun _ => not_leak_equiv_quiet
  (BdHom.equiv_iff_nonempty_iso.2 ⟨asIso discard⟩)

/-- The leaking and the quiet protocol are distinct morphisms of `C_bd`. -/
example : (BdCat.mk leak : BdCat.of Bool ⟶ BdCat.of Bool) ≠ BdCat.mk quiet :=
  fun h => not_leak_equiv_quiet (BdCat.mk_eq_mk_iff.1 h)

/-- Negation, an isomorphism of backdoors, identifies the two leaking protocols. -/
def negIso : leak.bd ≅ leakNot.bd where
  hom := ↾ fun b => !b
  inv := ↾ fun b => !b
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun b => Bool.not_not b
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun b => Bool.not_not b

theorem leak_equiv_leakNot : leak.Equiv leakNot :=
  ⟨negIso, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

example : (BdCat.mk leak : BdCat.of Bool ⟶ BdCat.of Bool) = BdCat.mk leakNot :=
  BdCat.mk_eq_mk_iff.2 leak_equiv_leakNot

/-- Horizontal composition discards both leaks of a twice-leaking composite. -/
example : leak.comp leak ⟶ quiet.comp quiet := BdHom.hcomp discard discard

end Interaction.Open.Categorical.BackdoorExamples

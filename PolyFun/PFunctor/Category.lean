/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Lens.Basic
public import PolyFun.PFunctor.Chart.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Categories of Polynomial Functors

Polynomial functors carry two different categorical structures on the *same*
objects: lenses and charts. This file packages each as a Mathlib `Category`, which makes
Mathlib's category theory apply to polynomial functors.

A `Category` instance is keyed on its object type, and both therefore cannot be registered on
`PFunctor` itself. Instance search would pick one arbitrarily, and `≫` / `𝟙` would silently mean
whichever won. Each structure therefore gets its own carrier, a one-field structure over
`PFunctor` in the style of Mathlib's `CategoryTheory.Core`. Instances and notation on a carrier
then do not unfold to `PFunctor`.

The constructor `LensCat.of` / `ChartCat.of` moves a `PFunctor` into the chosen carrier, and the
projection `toPFunctor` moves back. They are mutually inverse by `rfl`. A proof about a
polynomial functor therefore transports to its categorical avatar by `rfl`.
`PFunctor/Category/Monoidal.lean` adds the cartesian structure on `LensCat` and the
carriers `TensorCat` and `CompCat` for the parallel and composition products.

## Main definitions

* `PFunctor.LensCat`: polynomial functors with lenses as morphisms, the category **Poly** of
  Niu and Spivak [NS24].
* `PFunctor.ChartCat`: polynomial functors with charts as morphisms.

## Main statements

* `PFunctor.LensCat.hom_ext`, `PFunctor.ChartCat.hom_ext`: two morphisms are equal when their
  position maps and their direction maps agree.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u v uA uB

open CategoryTheory

namespace PFunctor

/-! ## Lenses -/

-- The position and direction universes stay independent, exactly as they do
-- for `PFunctor` itself; the carrier only ever mentions them jointly.
set_option linter.checkUnivs false in
/-- `PFunctor` regarded as the category whose morphisms are lenses: the
category **Poly**. -/
structure LensCat : Type max (uA + 1) (uB + 1) where
  /-- Regard a polynomial functor as an object of `LensCat`. -/
  of ::
  /-- The polynomial functor underlying an object of `LensCat`. -/
  toPFunctor : PFunctor.{uA, uB}

namespace LensCat

/-- The category structure on `LensCat`: a morphism `P ⟶ Q` is a `Lens P.toPFunctor Q.toPFunctor`,
identities are `Lens.id`, and `f ≫ g` is `Lens.comp g f`. The category laws hold by `rfl`. -/
instance instCategory : Category LensCat.{uA, uB} where
  Hom P Q := Lens P.toPFunctor Q.toPFunctor
  id P := Lens.id P.toPFunctor
  comp f g := Lens.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] theorem id_eq (P : LensCat.{uA, uB}) : 𝟙 P = Lens.id P.toPFunctor := rfl

@[simp] theorem comp_eq {P Q R : LensCat.{uA, uB}} (f : P ⟶ Q) (g : Q ⟶ R) :
    f ≫ g = Lens.comp g f := rfl

/-- Morphisms of `LensCat` are lenses, compared as `Lens.ext` compares them. -/
@[ext (iff := false)]
theorem hom_ext {P Q : LensCat.{uA, uB}} {f g : P ⟶ Q}
    (h₁ : ∀ a, Lens.toFunA f a = Lens.toFunA g a)
    (h₂ : ∀ a, Lens.toFunB f a = (h₁ a) ▸ Lens.toFunB g a) : f = g :=
  Lens.ext f g h₁ h₂

end LensCat

/-! ## Charts -/

-- Independent position and direction universes, as for `LensCat` above.
set_option linter.checkUnivs false in
/-- `PFunctor` regarded as the category whose morphisms are charts. -/
structure ChartCat : Type max (uA + 1) (uB + 1) where
  /-- Regard a polynomial functor as an object of `ChartCat`. -/
  of ::
  /-- The polynomial functor underlying an object of `ChartCat`. -/
  toPFunctor : PFunctor.{uA, uB}

namespace ChartCat

/-- The category structure on `ChartCat`: a morphism `P ⟶ Q` is a `Chart P.toPFunctor Q.toPFunctor`,
identities are `Chart.id`, and `f ≫ g` is `Chart.comp g f`. The category laws hold by `rfl`. -/
instance instCategory : Category ChartCat.{uA, uB} where
  Hom P Q := Chart P.toPFunctor Q.toPFunctor
  id P := Chart.id P.toPFunctor
  comp f g := Chart.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] theorem id_eq (P : ChartCat.{uA, uB}) : 𝟙 P = Chart.id P.toPFunctor := rfl

@[simp] theorem comp_eq {P Q R : ChartCat.{uA, uB}} (f : P ⟶ Q) (g : Q ⟶ R) :
    f ≫ g = Chart.comp g f := rfl

/-- Morphisms of `ChartCat` are charts, compared as `Chart.ext` compares them. -/
@[ext (iff := false)]
theorem hom_ext {P Q : ChartCat.{uA, uB}} {f g : P ⟶ Q}
    (h₁ : ∀ a, Chart.toFunA f a = Chart.toFunA g a)
    (h₂ : ∀ a, Chart.toFunB f a = (h₁ a) ▸ Chart.toFunB g a) : f = g :=
  Chart.ext f g h₁ h₂

end ChartCat

end PFunctor

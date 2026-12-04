/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Category
public import PolyFun.PFunctor.InternalHom
public import PolyFun.PFunctor.Lens.Coherence
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Monoidal structures on the category of lenses

The category of polynomials and lenses carries three monoidal structures (Niu–Spivak §3.10,
p. 65, and §6.3, pp. 202–213). A `MonoidalCategory` instance is keyed on its carrier, so each
structure gets its own carrier, a one-field structure over `PFunctor` as in
`PFunctor/Category.lean`:

* `LensCat` is cartesian monoidal for the categorical product `*` with terminal object `1`
  (`CartesianMonoidalCategory`, Prop 3.56), built from the limit cones `prodFan` and
  `isTerminalOne`.
* `TensorCat` carries the parallel product `⊗` with unit `y`, a symmetric monoidal category
  (Prop 3.73). On polynomials whose positions and directions share a universe it is monoidal
  closed, with the internal hom `PFunctor.ihom` (Ex 4.78).
* `CompCat.{u, v}` carries the composition product `◃` with unit `y` on polynomials in the
  universe pair `{max u v, v}`, a monoidal category (§6.3). This universe pair is closed under
  `◃` and contains the counit target `y.{max uA uB, uB}` of a `PFunctor.Comonoid`.

Every coherence field of the `⊗` and `◃` structures holds by `rfl`. The naturality, pentagon,
triangle and hexagon laws are also stated as named lemmas in `PFunctor/Lens/Coherence.lean` and
`PFunctor/Lens/Basic.lean`. `LensCat.Iso.mk`, `TensorCat.Iso.mk` and `CompCat.Iso.mk` turn lens
equivalences `≃ₗ` into isomorphisms, and `Iso.toLensEquiv` inverts each of them definitionally
(`lensEquivEquivIso`). These carriers fix one universe pair, while `≃ₗ` relates polynomials in
independent universes, so the lens equivalence stays the general notion of isomorphism.

## Main definitions

* `PFunctor.TensorCat`, `PFunctor.CompCat`: the carriers for the parallel and the composition
  products.
* `PFunctor.LensCat.prodFan`, `PFunctor.LensCat.prodFanIsLimit`: `P * Q` with its projections is
  a product in `LensCat`.
* `PFunctor.LensCat.lensEquivEquivIso`, `PFunctor.TensorCat.lensEquivEquivIso`,
  `PFunctor.CompCat.lensEquivEquivIso`: isomorphisms in each carrier are lens equivalences.
* `PFunctor.LensCat.instCartesianMonoidalCategory`: the cartesian monoidal structure on
  `LensCat`.
* `PFunctor.TensorCat.instSymmetricCategory`, `PFunctor.TensorCat.instMonoidalClosed`: the
  symmetric monoidal structure of `⊗` and its internal hom. The internal hom is given only
  for polynomials whose positions and directions share one universe.
* `PFunctor.CompCat.instMonoidalCategory`: the monoidal structure of `◃`.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u v uA uB

open CategoryTheory Limits

namespace PFunctor

/-! ## The cartesian structure on `LensCat` -/

namespace LensCat

/-- A lens equivalence is an isomorphism in `LensCat`. -/
abbrev Iso.mk {P Q : LensCat.{uA, uB}} (e : P.toPFunctor ≃ₗ Q.toPFunctor) : P ≅ Q :=
  ⟨e.toLens, e.invLens, e.left_inv, e.right_inv⟩

/-- An isomorphism in `LensCat` is a lens equivalence. -/
def Iso.toLensEquiv {P Q : LensCat.{uA, uB}} (f : P ≅ Q) : P.toPFunctor ≃ₗ Q.toPFunctor :=
  ⟨f.hom, f.inv, f.hom_inv_id, f.inv_hom_id⟩

theorem Iso.toLensEquiv_mk {P Q : LensCat.{uA, uB}} (e : P.toPFunctor ≃ₗ Q.toPFunctor) :
    Iso.toLensEquiv (Iso.mk e) = e := rfl

theorem Iso.mk_toLensEquiv {P Q : LensCat.{uA, uB}} (f : P ≅ Q) :
    Iso.mk (Iso.toLensEquiv f) = f := rfl

/-- Isomorphisms in `LensCat` are exactly the lens equivalences of the underlying polynomials. -/
def lensEquivEquivIso {P Q : LensCat.{uA, uB}} : (P.toPFunctor ≃ₗ Q.toPFunctor) ≃ (P ≅ Q) where
  toFun := Iso.mk
  invFun := Iso.toLensEquiv
  left_inv _ := rfl
  right_inv _ := rfl

/-- `1` is terminal in `LensCat`. -/
def isTerminalOne : IsTerminal (LensCat.of (1 : PFunctor.{uA, uB})) :=
  IsTerminal.ofUniqueHom (fun _ => Lens.terminal) fun _ _ =>
    Lens.ext _ _ (fun _ => rfl) fun _ => funext fun d => d.elim

/-- The product cone `P * Q` with its two projections. -/
def prodFan (P Q : LensCat.{uA, uB}) : BinaryFan P Q :=
  BinaryFan.mk (P := LensCat.of (P.toPFunctor * Q.toPFunctor)) Lens.fst Lens.snd

/-- `P * Q` is the product of `P` and `Q` in `LensCat` (Niu–Spivak Prop 3.56). -/
def prodFanIsLimit (P Q : LensCat.{uA, uB}) : IsLimit (prodFan P Q) :=
  BinaryFan.IsLimit.mk _ (fun f g => Lens.prodPair f g) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ m h₁ h₂ => by
      rw [← h₁, ← h₂]
      exact (Lens.comp_fst_snd m).symm

/-- `LensCat` is cartesian monoidal for the categorical product `*` with unit `1`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory LensCat.{uA, uB} :=
  .ofChosenFiniteProducts ⟨_, isTerminalOne⟩ fun P Q => ⟨prodFan P Q, prodFanIsLimit P Q⟩

end LensCat

/-! ## The parallel product -/

-- The position and direction universes stay independent, as for `LensCat`.
set_option linter.checkUnivs false in
/-- The category of polynomials and lenses with the parallel product `⊗` as its monoidal
structure. -/
structure TensorCat : Type max (uA + 1) (uB + 1) where
  /-- Regard a polynomial functor as an object of `TensorCat`. -/
  of ::
  /-- The polynomial functor underlying an object of `TensorCat`. -/
  toPFunctor : PFunctor.{uA, uB}

namespace TensorCat

/-- The category structure on `TensorCat`: the same lenses, identities and composition as
`LensCat`. -/
instance instCategory : Category TensorCat.{uA, uB} where
  Hom P Q := Lens P.toPFunctor Q.toPFunctor
  id P := Lens.id P.toPFunctor
  comp f g := Lens.comp g f

/-- A lens equivalence is an isomorphism in `TensorCat`. -/
abbrev Iso.mk {P Q : TensorCat.{uA, uB}} (e : P.toPFunctor ≃ₗ Q.toPFunctor) : P ≅ Q :=
  ⟨e.toLens, e.invLens, e.left_inv, e.right_inv⟩

/-- An isomorphism in `TensorCat` is a lens equivalence. -/
def Iso.toLensEquiv {P Q : TensorCat.{uA, uB}} (f : P ≅ Q) : P.toPFunctor ≃ₗ Q.toPFunctor :=
  ⟨f.hom, f.inv, f.hom_inv_id, f.inv_hom_id⟩

theorem Iso.toLensEquiv_mk {P Q : TensorCat.{uA, uB}} (e : P.toPFunctor ≃ₗ Q.toPFunctor) :
    Iso.toLensEquiv (Iso.mk e) = e := rfl

theorem Iso.mk_toLensEquiv {P Q : TensorCat.{uA, uB}} (f : P ≅ Q) :
    Iso.mk (Iso.toLensEquiv f) = f := rfl

/-- Isomorphisms in `TensorCat` are exactly the lens equivalences of the underlying polynomials. -/
def lensEquivEquivIso {P Q : TensorCat.{uA, uB}} : (P.toPFunctor ≃ₗ Q.toPFunctor) ≃ (P ≅ Q) where
  toFun := Iso.mk
  invFun := Iso.toLensEquiv
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms of `TensorCat` are lenses, compared as `Lens.ext` compares them. -/
@[ext (iff := false)]
theorem hom_ext {P Q : TensorCat.{uA, uB}} {f g : P ⟶ Q}
    (h₁ : ∀ a, Lens.toFunA f a = Lens.toFunA g a)
    (h₂ : ∀ a, Lens.toFunB f a = (h₁ a) ▸ Lens.toFunB g a) : f = g :=
  Lens.ext f g h₁ h₂

instance instMonoidalCategoryStruct : MonoidalCategoryStruct TensorCat.{uA, uB} where
  tensorObj P Q := of (P.toPFunctor ⊗ Q.toPFunctor)
  whiskerLeft P _ _ g := Lens.id P.toPFunctor ⊗ₗ g
  whiskerRight f Q := f ⊗ₗ Lens.id Q.toPFunctor
  tensorHom f g := f ⊗ₗ g
  tensorUnit := of y
  associator P Q R := Iso.mk
    (Lens.Equiv.tensorAssoc (P := P.toPFunctor) (Q := Q.toPFunctor) (R := R.toPFunctor))
  leftUnitor P := Iso.mk (Lens.Equiv.yTensor (P := P.toPFunctor))
  rightUnitor P := Iso.mk (Lens.Equiv.tensorY (P := P.toPFunctor))

/-- `(TensorCat, ⊗, y)` is a monoidal category; every law holds definitionally. -/
instance instMonoidalCategory : MonoidalCategory TensorCat.{uA, uB} :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => rfl)
    (associator_naturality := fun _ _ _ => rfl)
    (leftUnitor_naturality := fun _ => rfl)
    (rightUnitor_naturality := fun _ => rfl)
    (pentagon := fun _ _ _ _ => rfl)
    (triangle := fun _ _ => rfl)

/-- `(TensorCat, ⊗, y)` is symmetric monoidal, with the braiding `tensorComm`. -/
instance instSymmetricCategory : SymmetricCategory TensorCat.{uA, uB} where
  braiding P Q := Iso.mk (Lens.Equiv.tensorComm P.toPFunctor Q.toPFunctor)
  braiding_naturality_right _ _ _ _ := rfl
  braiding_naturality_left _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

section Closed

open MonoidalCategory

/-- Currying on the right in `TensorCat`: `(P ⊗ Q ⟶ R) ≃ (P ⟶ [Q, R])`. -/
def curryRight (P Q R : TensorCat.{u, u}) :
    (P ⊗ Q ⟶ R) ≃ (P ⟶ of (PFunctor.ihom Q.toPFunctor R.toPFunctor)) :=
  Lens.curryEquiv

/-- The hom-set bijection of the tensor–hom adjunction for `tensorLeft P`:
`(P ⊗ Q ⟶ R) ≃ (Q ⟶ [P, R])`. -/
def curryLeft (P Q R : TensorCat.{u, u}) :
    (P ⊗ Q ⟶ R) ≃ (Q ⟶ of (PFunctor.ihom P.toPFunctor R.toPFunctor)) :=
  ((β_ P Q).homCongr (CategoryTheory.Iso.refl R)).trans (curryRight Q P R)

/-- The parallel product is monoidal closed, with `PFunctor.ihom` as internal hom (Niu–Spivak
Ex 4.78). The internal hom has the lenses `q ⇆ r` as positions, so its position universe is
`max uA uB`; the instance is stated for polynomials whose positions and directions share the
universe `u`. -/
instance instMonoidalClosed : MonoidalClosed TensorCat.{u, u} where
  closed P :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (G_obj := fun R =>
          of (PFunctor.ihom P.toPFunctor R.toPFunctor)) (curryLeft P) (fun _ _ _ _ _ => rfl)
      adj := Adjunction.adjunctionOfEquivRight _ _ }

end Closed

end TensorCat

/-! ## The composition product -/

-- `CompCat.{u, v}` has positions in `max u v` and directions in `v`; the two parameters are
-- the independent position and direction universes of the polynomials it contains.
set_option linter.checkUnivs false in
/-- The category of polynomials and lenses with the composition product `◃` as its monoidal
structure, on the universe pair `{max u v, v}`, which `◃` preserves. -/
structure CompCat : Type (max u v + 1) where
  /-- Regard a polynomial functor as an object of `CompCat`. -/
  of ::
  /-- The polynomial functor underlying an object of `CompCat`. -/
  toPFunctor : PFunctor.{max u v, v}

namespace CompCat

/-- The category structure on `CompCat`: the same lenses, identities and composition as
`LensCat`. -/
instance instCategory : Category CompCat.{u, v} where
  Hom P Q := Lens P.toPFunctor Q.toPFunctor
  id P := Lens.id P.toPFunctor
  comp f g := Lens.comp g f

/-- A lens equivalence is an isomorphism in `CompCat`. -/
abbrev Iso.mk {P Q : CompCat.{u, v}} (e : P.toPFunctor ≃ₗ Q.toPFunctor) : P ≅ Q :=
  ⟨e.toLens, e.invLens, e.left_inv, e.right_inv⟩

/-- An isomorphism in `CompCat` is a lens equivalence. -/
def Iso.toLensEquiv {P Q : CompCat.{u, v}} (f : P ≅ Q) : P.toPFunctor ≃ₗ Q.toPFunctor :=
  ⟨f.hom, f.inv, f.hom_inv_id, f.inv_hom_id⟩

theorem Iso.toLensEquiv_mk {P Q : CompCat.{u, v}} (e : P.toPFunctor ≃ₗ Q.toPFunctor) :
    Iso.toLensEquiv (Iso.mk e) = e := rfl

theorem Iso.mk_toLensEquiv {P Q : CompCat.{u, v}} (f : P ≅ Q) :
    Iso.mk (Iso.toLensEquiv f) = f := rfl

/-- Isomorphisms in `CompCat` are exactly the lens equivalences of the underlying polynomials. -/
def lensEquivEquivIso {P Q : CompCat.{u, v}} : (P.toPFunctor ≃ₗ Q.toPFunctor) ≃ (P ≅ Q) where
  toFun := Iso.mk
  invFun := Iso.toLensEquiv
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms of `CompCat` are lenses, compared as `Lens.ext` compares them. -/
@[ext (iff := false)]
theorem hom_ext {P Q : CompCat.{u, v}} {f g : P ⟶ Q}
    (h₁ : ∀ a, Lens.toFunA f a = Lens.toFunA g a)
    (h₂ : ∀ a, Lens.toFunB f a = (h₁ a) ▸ Lens.toFunB g a) : f = g :=
  Lens.ext f g h₁ h₂

instance instMonoidalCategoryStruct : MonoidalCategoryStruct CompCat.{u, v} where
  tensorObj P Q := of (P.toPFunctor ◃ Q.toPFunctor)
  whiskerLeft P _ _ g := Lens.id P.toPFunctor ◃ₗ g
  whiskerRight f Q := f ◃ₗ Lens.id Q.toPFunctor
  tensorHom f g := f ◃ₗ g
  tensorUnit := of y
  associator P Q R := Iso.mk
    (Lens.Equiv.compAssoc (P := P.toPFunctor) (Q := Q.toPFunctor) (R := R.toPFunctor))
  leftUnitor P := Iso.mk (Lens.Equiv.yComp (P := P.toPFunctor))
  rightUnitor P := Iso.mk (Lens.Equiv.compY (P := P.toPFunctor))

/-- `(CompCat, ◃, y)` is a monoidal category; every law holds definitionally. -/
instance instMonoidalCategory : MonoidalCategory CompCat.{u, v} :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => rfl)
    (associator_naturality := fun _ _ _ => rfl)
    (leftUnitor_naturality := fun _ => rfl)
    (rightUnitor_naturality := fun _ => rfl)
    (pentagon := fun _ _ _ _ => rfl)
    (triangle := fun _ _ => rfl)

end CompCat

end PFunctor

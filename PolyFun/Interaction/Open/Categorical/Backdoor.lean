/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Backdoored morphisms

Section III-A of Farshim–Karvonen–Knispel–Kohlweiss–Wadler, *UC, Categorically* ([FKKKW26]; see
`REFERENCES.md`) builds, from a monoidal category `C`, a category `C_bd` whose morphisms carry a
*backdoor*: an extra output port reserved for the adversary. This file states that construction
over an arbitrary Mathlib monoidal category.

A backdoored morphism `BdHom X Y` is an object `bd` of `C` and a morphism `hom : X ⟶ Y ⊗ bd`;
the backdoor is the right tensor factor. Two backdoored morphisms are identified when an
isomorphism of backdoors carries one to the other (the paper's (III.1)), and `C_bd` is the
category of backdoored morphisms modulo this identification.

## Main definitions

* `Interaction.Open.Categorical.BdHom`: a backdoored morphism.
* `Interaction.Open.Categorical.BdHom.comp`: runs `f` and then `g`. Its backdoor is
  `g.bd ⊗ f.bd`, the later backdoor first, as in the paper. Composing therefore needs only
  an associator. `Interaction.Open.Categorical.BdHom.id X` has backdoor `𝟙_ C`.
* `Interaction.Open.Categorical.CoParaCell`: a 2-cell of the coPara bicategory of
  Capucci–Gavranović–Hedges–Rischel ([CGHR21], Remark 4), with the coparameter written on the
  right as in FKKKW26: a morphism `σ : f.bd ⟶ g.bd` with `f.hom ≫ (Y ◁ σ) = g.hom`. The 2-cells
  make `BdHom X Y` a category, the hom-category of coPara, and
  `Interaction.Open.Categorical.BdHom.hcomp` composes them horizontally.
* `Interaction.Open.Categorical.BdHom.Equiv`: the identification (III.1).
* `Interaction.Open.Categorical.BdCat`: the category `C_bd`, with the objects of `C` and
  backdoored morphisms modulo `BdHom.Equiv`.
* `Interaction.Open.Categorical.BdCat.incl`: embeds `C` as the morphisms with trivial backdoor.

## Main statements

* `Interaction.Open.Categorical.BdHom.equiv_iff_nonempty_iso`: (III.1) is isomorphism in the
  hom-category. Hence `C_bd` is the quotient of coPara by its invertible 2-cells. A non-invertible
  2-cell, such as discarding a leak, does not identify two morphisms;
  `PolyFunTest/Interaction/Open/Categorical/BackdoorExamples.lean` checks this.
* `Interaction.Open.Categorical.BdHom.id_comp_equiv`,
  `Interaction.Open.Categorical.BdHom.comp_id_equiv`,
  `Interaction.Open.Categorical.BdHom.comp_assoc_equiv`: the unit and associativity laws of
  `BdHom.comp` hold up to (III.1), which gives the category laws of `BdCat`.

## Implementation notes

The monoidal product on `C_bd` collects the two backdoors with a braiding, and the paper uses it
for the symmetric monoidal category of resources and secure emulations (Theorem III.11). Neither
is formalized here. `PolyFun/Interaction/Open/Categorical/SecureEmulation.lean` builds the secure
emulation judgment on these definitions.

## References

* Farshim, Karvonen, Knispel, Kohlweiss and Wadler [FKKKW26]; see `REFERENCES.md`.
* Capucci, Gavranović, Hedges and Rischel [CGHR21]; see `REFERENCES.md`.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace Interaction.Open.Categorical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A backdoored morphism `X → Y` (Section III-A of FKKKW26): a backdoor object `bd` and a
morphism `X ⟶ Y ⊗ bd`. The backdoor is an extra output reserved for the adversary. -/
structure BdHom (X Y : C) where
  /-- The backdoor object. -/
  bd : C
  /-- The underlying morphism; the backdoor is the right tensor factor of its target. -/
  hom : X ⟶ Y ⊗ bd

namespace BdHom

variable {X Y Z W : C}

/-! ## Composition and identities -/

/-- The identity backdoored morphism, with backdoor `𝟙_ C`. -/
@[expose] def id (X : C) : BdHom X X where
  bd := 𝟙_ C
  hom := (ρ_ X).inv

/-- Run `f` and then `g`. The composite's backdoor is `g.bd ⊗ f.bd`, the later backdoor first,
as in FKKKW26 §III-A. -/
@[expose] def comp (f : BdHom X Y) (g : BdHom Y Z) : BdHom X Z where
  bd := g.bd ⊗ f.bd
  hom := f.hom ≫ g.hom ▷ f.bd ≫ (α_ Z g.bd f.bd).hom

/-- A morphism of `C` as a backdoored morphism with trivial backdoor. -/
@[expose] def ofHom (f : X ⟶ Y) : BdHom X Y where
  bd := 𝟙_ C
  hom := f ≫ (ρ_ Y).inv

@[simp] theorem id_bd (X : C) : (id X).bd = 𝟙_ C := rfl

@[simp] theorem id_hom (X : C) : (id X).hom = (ρ_ X).inv := rfl

@[simp] theorem comp_bd (f : BdHom X Y) (g : BdHom Y Z) : (f.comp g).bd = g.bd ⊗ f.bd := rfl

@[simp] theorem comp_hom (f : BdHom X Y) (g : BdHom Y Z) :
    (f.comp g).hom = f.hom ≫ g.hom ▷ f.bd ≫ (α_ Z g.bd f.bd).hom := rfl

@[simp] theorem ofHom_bd (f : X ⟶ Y) : (ofHom f).bd = 𝟙_ C := rfl

@[simp] theorem ofHom_hom (f : X ⟶ Y) : (ofHom f).hom = f ≫ (ρ_ Y).inv := rfl

theorem ofHom_id (X : C) : ofHom (𝟙 X) = id X := by
  simp [ofHom, id]

end BdHom

/-! ## 2-cells -/

/-- A 2-cell `f ⇒ g` of the coPara bicategory (CGHR21, Remark 4) between backdoored morphisms
with the same endpoints: a morphism of backdoors `hom` that carries `f` to `g` by
post-composition. -/
@[ext]
structure CoParaCell {X Y : C} (f g : BdHom X Y) where
  /-- The morphism of backdoors. -/
  hom : f.bd ⟶ g.bd
  /-- Post-composing `f` with the backdoor morphism gives `g`. -/
  w : f.hom ≫ Y ◁ hom = g.hom

attribute [reassoc (attr := simp)] CoParaCell.w

/-- The coPara 2-cells make `BdHom X Y` a category: the hom-category of coPara. -/
instance BdHom.instCategory {X Y : C} : Category.{v} (BdHom X Y) where
  Hom := CoParaCell
  id f := ⟨𝟙 f.bd, by simp⟩
  comp σ τ := ⟨σ.hom ≫ τ.hom, by simp⟩

namespace CoParaCell

variable {X Y : C}

@[simp] theorem id_hom (f : BdHom X Y) : CoParaCell.hom (𝟙 f) = 𝟙 f.bd := rfl

@[simp] theorem comp_hom {f g h : BdHom X Y} (σ : f ⟶ g) (τ : g ⟶ h) :
    (σ ≫ τ).hom = σ.hom ≫ τ.hom := rfl

end CoParaCell

namespace BdHom

variable {X Y Z : C}

/-- 2-cells are equal when their backdoor morphisms are. -/
@[ext]
theorem hom_ext {f g : BdHom X Y} {σ τ : f ⟶ g} (h : σ.hom = τ.hom) : σ = τ :=
  CoParaCell.ext h

/-- An isomorphism of backdoors that carries `f` to `g` is an invertible 2-cell. -/
@[expose] def isoOfBd {f g : BdHom X Y} (c : f.bd ≅ g.bd) (h : f.hom ≫ Y ◁ c.hom = g.hom) :
    f ≅ g where
  hom := ⟨c.hom, h⟩
  inv := ⟨c.inv, by rw [← h, Category.assoc, ← whiskerLeft_comp, c.hom_inv_id,
    whiskerLeft_id, Category.comp_id]⟩

/-- An invertible 2-cell gives an isomorphism of backdoors. -/
@[expose] def bdIso {f g : BdHom X Y} (e : f ≅ g) : f.bd ≅ g.bd where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg CoParaCell.hom e.hom_inv_id
  inv_hom_id := congrArg CoParaCell.hom e.inv_hom_id

@[simp] theorem bdIso_hom {f g : BdHom X Y} (e : f ≅ g) : (bdIso e).hom = e.hom.hom := rfl

/-! ## Horizontal composition -/

/-- Horizontal composition of coPara 2-cells: 2-cells `σ : f ⇒ f'` and `τ : g ⇒ g'` give a
2-cell `f.comp g ⇒ f'.comp g'` on the composite backdoor `g.bd ⊗ f.bd`. -/
@[expose] def hcomp {f f' : BdHom X Y} {g g' : BdHom Y Z} (σ : f ⟶ f') (τ : g ⟶ g') :
    f.comp g ⟶ f'.comp g' where
  hom := τ.hom ⊗ₘ σ.hom
  w := by
    dsimp only [comp_hom, comp_bd]
    rw [← σ.w, ← τ.w]
    simp only [Category.assoc, comp_whiskerRight, whisker_exchange_assoc, tensorHom_def]
    monoidal

@[simp] theorem hcomp_hom {f f' : BdHom X Y} {g g' : BdHom Y Z} (σ : f ⟶ f') (τ : g ⟶ g') :
    (hcomp σ τ).hom = τ.hom ⊗ₘ σ.hom := rfl

/-! ## Equivalence of backdoored morphisms -/

/-- The identification (III.1) of FKKKW26: `f` and `g` are equivalent when an isomorphism of
backdoors `c` carries `f` to `g`, that is `f.hom ≫ (Y ◁ c.hom) = g.hom`. -/
@[expose] def Equiv (f g : BdHom X Y) : Prop :=
  ∃ c : f.bd ≅ g.bd, f.hom ≫ Y ◁ c.hom = g.hom

/-- Two backdoored morphisms are equivalent exactly when an invertible coPara 2-cell relates
them. -/
theorem equiv_iff_nonempty_iso {f g : BdHom X Y} : f.Equiv g ↔ Nonempty (f ≅ g) :=
  ⟨fun ⟨c, h⟩ => ⟨isoOfBd c h⟩, fun ⟨e⟩ => ⟨bdIso e, e.hom.w⟩⟩

/-- Equivalence of backdoored morphisms is an equivalence relation. -/
theorem equiv_equivalence : _root_.Equivalence (Equiv (X := X) (Y := Y)) where
  refl f := equiv_iff_nonempty_iso.2 ⟨Iso.refl f⟩
  symm h := equiv_iff_nonempty_iso.2 ⟨(Classical.choice (equiv_iff_nonempty_iso.1 h)).symm⟩
  trans h₁ h₂ := equiv_iff_nonempty_iso.2
    ⟨Classical.choice (equiv_iff_nonempty_iso.1 h₁) ≪≫
      Classical.choice (equiv_iff_nonempty_iso.1 h₂)⟩

/-- The setoid of backdoored morphisms under (III.1). -/
instance setoid (X Y : C) : Setoid (BdHom X Y) := ⟨Equiv, equiv_equivalence⟩

theorem Equiv.refl (f : BdHom X Y) : f.Equiv f := equiv_equivalence.refl f

theorem Equiv.symm {f g : BdHom X Y} (h : f.Equiv g) : g.Equiv f := equiv_equivalence.symm h

theorem Equiv.trans {f g h : BdHom X Y} (h₁ : f.Equiv g) (h₂ : g.Equiv h) : f.Equiv h :=
  equiv_equivalence.trans h₁ h₂

/-- Composition respects (III.1): the composite backdoor isomorphism is `c_g ⊗ c_f`. -/
theorem Equiv.comp {f f' : BdHom X Y} {g g' : BdHom Y Z} (hf : f.Equiv f') (hg : g.Equiv g') :
    (f.comp g).Equiv (f'.comp g') := by
  obtain ⟨cf, hf⟩ := hf
  obtain ⟨cg, hg⟩ := hg
  exact ⟨cg ⊗ᵢ cf, (hcomp (isoOfBd cf hf).hom (isoOfBd cg hg).hom).w⟩

/-! ## Unit and associativity laws up to (III.1) -/

theorem id_comp_equiv (f : BdHom X Y) : ((id X).comp f).Equiv f :=
  ⟨ρ_ f.bd, by dsimp only [comp_hom, id_hom, comp_bd, id_bd]; monoidal⟩

theorem comp_id_equiv (f : BdHom X Y) : (f.comp (id Y)).Equiv f :=
  ⟨λ_ f.bd, by dsimp only [comp_hom, id_hom, comp_bd, id_bd]; monoidal⟩

theorem comp_assoc_equiv {W : C} (f : BdHom X Y) (g : BdHom Y Z) (h : BdHom Z W) :
    ((f.comp g).comp h).Equiv (f.comp (g.comp h)) :=
  ⟨(α_ h.bd g.bd f.bd).symm, by dsimp only [comp_hom, comp_bd, Iso.symm_hom]; monoidal⟩

theorem ofHom_comp_equiv (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((ofHom f).comp (ofHom g)).Equiv (ofHom (f ≫ g)) :=
  ⟨λ_ (𝟙_ C), by dsimp only [comp_hom, ofHom_hom, comp_bd, ofHom_bd]; monoidal⟩

end BdHom

/-! ## The category `C_bd` -/

/-- The category `C_bd` of FKKKW26 §III-A, as a carrier over the objects of `C`: its morphisms
are backdoored morphisms modulo (III.1). -/
structure BdCat (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- Regard an object of `C` as an object of `C_bd`. -/
  of ::
  /-- The underlying object of `C`. -/
  obj : C

namespace BdCat

/-- `C_bd` is a category: composition of backdoored morphisms is associative and unital up to
the backdoor isomorphisms that (III.1) identifies. -/
instance instCategory : Category.{max u v} (BdCat C) where
  Hom X Y := Quotient (BdHom.setoid X.obj Y.obj)
  id X := ⟦BdHom.id X.obj⟧
  comp := Quotient.map₂ BdHom.comp fun _ _ hf _ _ hg => BdHom.Equiv.comp hf hg
  id_comp f := Quotient.inductionOn f fun f => Quotient.sound (BdHom.id_comp_equiv f)
  comp_id f := Quotient.inductionOn f fun f => Quotient.sound (BdHom.comp_id_equiv f)
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h =>
    Quotient.sound (BdHom.comp_assoc_equiv f g h)

/-- The class of a backdoored morphism as a morphism of `C_bd`. -/
@[expose] def mk {X Y : BdCat C} (f : BdHom X.obj Y.obj) : X ⟶ Y := ⟦f⟧

theorem mk_comp {X Y Z : BdCat C} (f : BdHom X.obj Y.obj) (g : BdHom Y.obj Z.obj) :
    mk f ≫ mk g = mk (f.comp g) := rfl

theorem id_eq (X : BdCat C) : 𝟙 X = mk (BdHom.id X.obj) := rfl

theorem mk_eq_mk_iff {X Y : BdCat C} {f g : BdHom X.obj Y.obj} : mk f = mk g ↔ f.Equiv g :=
  Quotient.eq

/-- The inclusion of `C` into `C_bd`, as the morphisms with trivial backdoor. -/
@[expose] def incl : C ⥤ BdCat C where
  obj := of
  map f := mk (BdHom.ofHom f)
  map_id X := congrArg mk (BdHom.ofHom_id X)
  map_comp f g := (Quotient.sound (BdHom.ofHom_comp_equiv f g)).symm

end BdCat

end Interaction.Open.Categorical

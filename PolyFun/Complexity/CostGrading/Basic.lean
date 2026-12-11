/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Order.Monotone.Basic

/-!
# Cost gradings of categories

A cost grading of a category `C` by a preordered additive monoid `G` is a predicate
`Costed f g` on the morphisms of `C` and the grades, monotone in the grade, holding at the
identities at a unit grade and closed under composition at the sum of the grades plus an
overhead grade. The morphisms with some grade form a multiplicative `MorphismProperty` and
hence a wide subcategory.

A change of cost model (`GradingHom`) is a functor with a monotone map of grades that sends an
arrow costed at `g` to an arrow costed at the image of `g`. No law relates the map of grades to
the units and overheads; `GradingHom.Lax` and `GradingHom.Oplax` are the two comparisons.

## Main definitions

* `Complexity.CostGrading`: a cost grading; `CostGrading.wide` the morphisms with some
  grade, `CostGrading.Cat` the wide subcategory on them.
* `Complexity.CostGrading.comap`: the grading induced along a functor.
* `Complexity.GradingHom`: a change of cost model, with `GradingHom.id`,
  `GradingHom.comp` and the cartesian lift `GradingHom.ofComap`.
* `Complexity.GradingHom.Lax`, `Complexity.GradingHom.Oplax`: the unit grade and the grade of a
  composite in the target model are at most, respectively at least, the translations of those in
  the source model.

## Main results

* `Complexity.CostGrading.wide_isMultiplicative`: the costed morphisms contain the identities
  and are closed under composition.
## Provenance

The declarations of this module are taken from CatCrypt-core
(https://github.com/spitters/CatCrypt-core),
`CatCryptCore/Crypto/CostCore.lean` and `CatCryptCore/Crypto/CostDouble.lean` at commit
`6055c8d3c9d950c2af7c9abadcd62f062d5e8a01`, Copyright (c) 2026 CatCrypt Contributors, released
under the MIT license; the notice is reproduced in `LICENSES/CatCrypt-MIT.txt`.

## References

* [Kat14] Katsumata, *Parametric effect monads and semantics of effect systems*; see
  `REFERENCES.md`.
-/

@[expose] public section

universe u v w u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

namespace Complexity

open CategoryTheory

/-- A cost grading of the category `C` by the preordered additive monoid `G`: a predicate
`Costed f g`, monotone in the grade `g`, holding at each identity at the grade `unit`, and
closed under composition at the sum of the grades plus the grade `overhead`. -/
structure CostGrading (C : Type u) [Category.{v} C] (G : Type w) [AddMonoid G] [Preorder G] where
  /-- The morphism `f` has cost at most the grade `g`. -/
  Costed : ∀ {X Y : C}, (X ⟶ Y) → G → Prop
  /-- The grade of the identities. -/
  unit : G
  /-- The grade added by a composite. -/
  overhead : G
  /-- A grade may be weakened. -/
  mono : ∀ {X Y : C} {f : X ⟶ Y} {g g' : G}, Costed f g → g ≤ g' → Costed f g'
  /-- The identities have the grade `unit`. -/
  id_mem : ∀ X : C, Costed (𝟙 X) unit
  /-- The grades of a composite add, plus `overhead`. -/
  comp_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {f' : Y ⟶ Z} {g g' : G}, Costed f g → Costed f' g' →
    Costed (f ≫ f') (g + g' + overhead)

namespace CostGrading

variable {C : Type u} [Category.{v} C] {G : Type w} [AddMonoid G] [Preorder G]

/-- The costed morphisms: those with some grade. -/
def wide (c : CostGrading C G) : MorphismProperty C := fun _ _ f => ∃ g, c.Costed f g

/-- The costed morphisms contain the identities and are closed under composition. -/
instance wide_isMultiplicative (c : CostGrading C G) : c.wide.IsMultiplicative where
  id_mem X := ⟨c.unit, c.id_mem X⟩
  comp_mem _ _ hf hg := by
    obtain ⟨g, hf⟩ := hf
    obtain ⟨g', hg⟩ := hg
    exact ⟨_, c.comp_mem hf hg⟩

/-- The wide subcategory of the costed morphisms. -/
abbrev Cat (c : CostGrading C G) : Type u := WideSubcategory c.wide

/-- A composite has every grade above the sum of the grades plus the overhead. -/
theorem costed_comp_of_le (c : CostGrading C G) {X Y Z : C} {f : X ⟶ Y} {f' : Y ⟶ Z}
    {g g' h : G} (hf : c.Costed f g) (hf' : c.Costed f' g') (hle : g + g' + c.overhead ≤ h) :
    c.Costed (f ≫ f') h :=
  c.mono (c.comp_mem hf hf') hle

end CostGrading

/-! ## Changes of cost model -/

section Hom

variable {C : Type u₁} [Category.{v₁} C] {G : Type w₁} [AddMonoid G] [Preorder G]
  {D : Type u₂} [Category.{v₂} D] {H : Type w₂} [AddMonoid H] [Preorder H]
  {E : Type u₃} [Category.{v₃} E] {K : Type w₃} [AddMonoid K] [Preorder K]

/-- A change of cost model: a functor and a monotone map of grades such that an arrow costed at
`g` is sent to an arrow costed at `φ g`. No law relates `φ` to the units and overheads. -/
structure GradingHom (c : CostGrading C G) (d : CostGrading D H) where
  /-- The functor between the categories of the two models. -/
  F : C ⥤ D
  /-- The map of grades. -/
  φ : G → H
  /-- The map of grades is monotone. -/
  mono : Monotone φ
  /-- The adequacy statement of the change of model. -/
  map_costed : ∀ {X Y : C} {f : X ⟶ Y} {g : G}, c.Costed f g → d.Costed (F.map f) (φ g)

namespace GradingHom

variable {c : CostGrading C G} {d : CostGrading D H} {e : CostGrading E K}

/-- The identity change of model. -/
def id (c : CostGrading C G) : GradingHom c c := ⟨𝟭 C, _root_.id, monotone_id, fun h => h⟩

/-- The composite of two changes of model. -/
def comp (Φ : GradingHom c d) (Ψ : GradingHom d e) : GradingHom c e :=
  ⟨Φ.F ⋙ Ψ.F, Ψ.φ ∘ Φ.φ, Ψ.mono.comp Φ.mono, fun h => Ψ.map_costed (Φ.map_costed h)⟩

/-- A change of model sends costed arrows to costed arrows. -/
theorem map_wide (Φ : GradingHom c d) {X Y : C} {f : X ⟶ Y} (h : c.wide f) :
    d.wide (Φ.F.map f) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, Φ.map_costed hg⟩

/-- A change of model is lax when translating the grades of two arrows and composing below costs
at most the translation of the grade of the composite above. -/
def Lax (Φ : GradingHom c d) : Prop :=
  d.unit ≤ Φ.φ c.unit ∧ ∀ g g', Φ.φ g + Φ.φ g' + d.overhead ≤ Φ.φ (g + g' + c.overhead)

/-- A change of model is oplax when the translation of the grade of the composite above is at
most the grade of the composite of the translated arrows below. -/
def Oplax (Φ : GradingHom c d) : Prop :=
  Φ.φ c.unit ≤ d.unit ∧ ∀ g g', Φ.φ (g + g' + c.overhead) ≤ Φ.φ g + Φ.φ g' + d.overhead

end GradingHom

/-- The grading induced along a functor: an arrow is costed when its image is. -/
def CostGrading.comap (F : C ⥤ D) (d : CostGrading D H) : CostGrading C H where
  Costed f g := d.Costed (F.map f) g
  unit := d.unit
  overhead := d.overhead
  mono h hle := d.mono h hle
  id_mem X := by
    rw [F.map_id]
    exact d.id_mem _
  comp_mem hf hg := by
    rw [F.map_comp]
    exact d.comp_mem hf hg

/-- The change of model from an induced grading: the cartesian lift of the functor. -/
def GradingHom.ofComap (F : C ⥤ D) (d : CostGrading D H) : GradingHom (d.comap F) d :=
  ⟨F, _root_.id, monotone_id, fun h => h⟩

end Hom

end Complexity

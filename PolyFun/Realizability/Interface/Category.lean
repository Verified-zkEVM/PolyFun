/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Category
public import PolyFun.Realizability.Interface
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The category of represented interfaces

A represented interface is an interface whose positions and answer indices carry
representations in a step class `C`, and whose identity lens is admissible. Its morphisms are the
lenses admissible between the representations. These form a category, `RepresentedInterface C`,
whose composition is `Lens.IsInterfaceAdmissible.comp`. Forgetting the representations is a
faithful functor to `LensCat`, the category of interfaces and lenses.

A change of encoding whose position and index encodings translate into each other is an
isomorphism in this category, over the identity lens (`RepresentedInterface.isoOfPolyTranslatable`).
A refinement of step classes acts as a functor over `LensCat` (`RepresentedInterface.mapRefines`).

The objects carry the tag, the admissibility of their identity lens, because a step class need not
compare encoded positions (`InterfaceBoundary.IsTagged`). Without it, admissible lenses still
compose, but identity lenses need not be admissible.

## Main definitions

* `PFunctor.DynSystem.DynComputation.RepresentedInterface`: an interface with tagged
  representations.
* `PFunctor.DynSystem.DynComputation.RepresentedInterface.Hom`: an admissible lens.
* `PFunctor.DynSystem.DynComputation.RepresentedInterface.forget`: the faithful functor to
  `LensCat`.
* `PFunctor.DynSystem.DynComputation.RepresentedInterface.isoOfPolyTranslatable`: a translatable
  change of encoding, as an isomorphism over the identity lens.
* `PFunctor.DynSystem.DynComputation.RepresentedInterface.mapRefines`: translation along a
  refinement of step classes.

## Main statements

* `PFunctor.DynSystem.DynComputation.RepresentedInterface.mapRefines_comp_forget`: translation
  along a refinement keeps the underlying lenses.
-/

@[expose] public section

universe u v v₂

open CategoryTheory

namespace PFunctor.DynSystem.DynComputation

variable (C : StepClass.{u, v}) [C.HasProd] [C.HasOption]

/-- An interface whose positions and answer indices carry representations in `C`, with an
admissible identity lens. -/
structure RepresentedInterface where
  /-- The interface. -/
  toPFunctor : PFunctor.{u, u}
  /-- Decidable equality of positions, which the answer pullback of a lens uses. -/
  [decEq : DecidableEq toPFunctor.A]
  /-- The representations of the positions and of the answer indices. -/
  boundary : InterfaceBoundary C toPFunctor
  /-- The identity lens is admissible. -/
  isTagged : boundary.IsTagged

namespace RepresentedInterface

attribute [instance] decEq

variable {C}

/-- A morphism of represented interfaces: a lens admissible between the representations. -/
@[ext]
structure Hom (X Y : RepresentedInterface C) where
  /-- The underlying lens. -/
  lens : Lens X.toPFunctor Y.toPFunctor
  /-- The lens is admissible between the representations. -/
  isInterfaceAdmissible : lens.IsInterfaceAdmissible C X.boundary Y.boundary

/-- Represented interfaces and admissible lenses. Identities are the tags, and `f ≫ g` is the
composite lens `g.lens ∘ₗ f.lens`. The category laws hold by `rfl`. -/
instance instCategory : Category.{u} (RepresentedInterface C) where
  Hom := Hom
  id X := ⟨Lens.id X.toPFunctor, X.isTagged⟩
  comp f g := ⟨g.lens ∘ₗ f.lens, g.isInterfaceAdmissible.comp f.isInterfaceAdmissible⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] theorem lens_id (X : RepresentedInterface C) :
    Hom.lens (𝟙 X) = Lens.id X.toPFunctor :=
  rfl

@[simp] theorem lens_comp {X Y Z : RepresentedInterface C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.lens (f ≫ g) = g.lens ∘ₗ f.lens :=
  rfl

/-- Morphisms of represented interfaces are compared by their lenses. -/
@[ext]
theorem hom_ext {X Y : RepresentedInterface C} {f g : X ⟶ Y} (h : f.lens = g.lens) : f = g :=
  Hom.ext h

variable (C) in
/-- Forget the representations: a represented interface is an interface, and an admissible lens is
a lens. -/
@[simps]
def forget : RepresentedInterface C ⥤ LensCat.{u, u} where
  obj X := LensCat.of X.toPFunctor
  map f := f.lens
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithful_forget : (forget C).Faithful where
  map_injective h := Hom.ext h

/-- A change of encoding along translations of the position and index representations, as an
isomorphism over the identity lens. The translated representations stay tagged
(`InterfaceBoundary.IsTagged.of_polyTranslatable`). -/
@[simps]
def isoOfPolyTranslatable (X : RepresentedInterface C) (tgt : InterfaceBoundary C X.toPFunctor)
    (hpos : StepClass.PolyTranslatable X.boundary.pos tgt.pos)
    (hidx : StepClass.PolyTranslatable X.boundary.idx tgt.idx) :
    X ≅ ⟨X.toPFunctor, tgt, X.isTagged.of_polyTranslatable hpos hidx⟩ where
  hom := ⟨Lens.id X.toPFunctor, InterfaceBoundary.isInterfaceAdmissible_id_of_polyTranslatable
    hpos hidx (X.isTagged.of_polyTranslatable hpos hidx)⟩
  inv := ⟨Lens.id X.toPFunctor, InterfaceBoundary.isInterfaceAdmissible_id_of_polyTranslatable
    hpos.symm hidx.symm X.isTagged⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-! ## Refinements of the step class -/

variable [C.HasSum] {D : StepClass.{u, v₂}} [D.HasProd] [D.HasSum] [D.HasOption]

/-- Translate represented interfaces along a refinement of step classes. Lenses are unchanged. -/
@[simps]
def mapRefines (Ref : C.Refines D) : RepresentedInterface C ⥤ RepresentedInterface D where
  obj X := ⟨X.toPFunctor, X.boundary.mapRefines Ref, X.isTagged.mapRefines Ref⟩
  map f := ⟨f.lens, f.isInterfaceAdmissible.mapRefines Ref⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Translation along a refinement lies over `LensCat`: it keeps the interfaces and the lenses. -/
theorem mapRefines_comp_forget (Ref : C.Refines D) : mapRefines Ref ⋙ forget D = forget C :=
  rfl

end RepresentedInterface

end PFunctor.DynSystem.DynComputation

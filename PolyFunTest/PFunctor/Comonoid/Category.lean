/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Comonoid.Category

/-!
# Regression tests for the category encoded by a polynomial comonoid

Reconstructing a homomorphism from its category laws is checked with position and
direction universes independent. A one-object comonoid of Boolean lists makes the
path order of `PFunctor.Comonoid.compose` observable: the category laws would
still hold if composition reversed its arguments, but the computed composite
would not.
-/

@[expose] public section

universe uA uB

namespace PFunctor
namespace ComonoidCategoryTest

/-! ## Reconstruction from the outgoing-category laws -/

/-- Reconstructing an existing homomorphism from its derived category laws
preserves its exact underlying lens. -/
example {C D : Comonoid.{uA, uB}} (F : Comonoid.Hom C D) :
    Comonoid.Hom.ofCategoryLaws F.toLens
        (fun c => F.map_identity c)
        (fun c d => F.map_target c d)
        (fun c d e => F.map_compose c d e) = F :=
  F.ofCategoryLaws_map

/-! ## Path order of composition

`ThreeState` and `fstHom` are fixtures for `PolyFunTest/PFunctor/CofreeUniversal.lean`. -/

/-- Three genuinely distinct objects make the source, intermediate target, and
final target of a two-arrow path independently observable. -/
inductive ThreeState where
  | source
  | middle
  | final
  deriving DecidableEq, Repr

/-- A one-object, non-thin category with Boolean lists as arrows. This
test-local comonoid makes composition order observable independently of arrow
targets: the composite of `first` and `second` is `first ++ second`. -/
def listMonoidComonoid : Comonoid where
  carrier := y^ (List Bool)
  counit := (fun _ => PUnit.unit) ⇆ (fun _ _ => [])
  comul :=
    (fun _ => ⟨PUnit.unit, fun _ => PUnit.unit⟩) ⇆
      (fun _ directions =>
        (show List Bool from directions.1) ++
          (show List Bool from directions.2))
  counit_comul := Lens.ext _ _ (fun _ => rfl) fun _ => funext List.nil_append
  comul_counit := Lens.ext _ _ (fun _ => rfl) fun _ => funext List.append_nil
  comul_assoc := Lens.ext _ _ (fun _ => rfl) fun _ =>
    funext fun direction =>
      List.append_assoc direction.1 direction.2.1 direction.2.2

/-- Unlike the codiscrete state model, this category has parallel arrows.
Composition must preserve both arrows and their path order. -/
example :
    Comonoid.compose listMonoidComonoid PUnit.unit
      [false] [true] = [false, true] := rfl

/-- The first projection is a nontrivial retrofunctor between state
comonoids: it maps objects by `Prod.fst` and reconstructs a source-state arrow
by retaining the hidden second component. -/
def fstHom : Comonoid.Hom
    (stateComonoid (ThreeState × Bool)) (stateComonoid ThreeState) :=
  Comonoid.Hom.ofStateLens (Lens.State.fst ThreeState Bool)

end ComonoidCategoryTest
end PFunctor

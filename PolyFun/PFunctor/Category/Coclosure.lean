/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.PFunctor.Category.Monoidal
public import PolyFun.PFunctor.Lens.Coclosure

/-!
# The left coclosure as a left adjoint

On `CompCat.{u, u}`, the functor `tensorRight q = − ◃ q` has the left coclosure `[q/−]` as
left adjoint (Niu–Spivak, Prop 6.57 (p. 204)), built by `Adjunction.leftAdjointOfEquiv` from the
hom-set equivalence `Lens.fromCoclosureEquiv`. Its action on lenses is `Lens.coclosureMap` with
the identity on `q`, by `rfl`. Hence `− ◃ q` preserves limits (Niu–Spivak, Prop 6.68 (p. 207)).
The hom-set equivalence of the adjunction is `Lens.fromCoclosureEquiv` by `rfl`, and that is part
of the contract.

`− ◃ q` is a Mathlib functor on `CompCat`. On `CompCat.{u, v}`, `coclosure q p` has direction
universe `max u v`, and the adjunction is stated on `CompCat.{u, u}`. The equivalence of hom-sets
itself holds across universes (`PFunctor/Lens/Coclosure.lean`).

Through the instance `instIsRightAdjointTensorRight`, instance search finds that `− ◃ q`
preserves whatever limits exist, for index categories of every size (`PreservesLimitsOfSize`).
This does not give the isomorphism (6.69) `lim (p_j ◃ q) ≅ (lim p_j) ◃ q`, which needs the limit
of the `p_j` to exist. PolyFun has no `HasLimits` instance for lenses.

## Main definitions

* `PFunctor.CompCat.coclosureFunctor`: the left coclosure `[q/−]` as a functor.
* `PFunctor.CompCat.coclosureAdjunction`: `coclosureFunctor q ⊣ tensorRight q`.

## Main statements

* `PFunctor.CompCat.instIsRightAdjointTensorRight`: `− ◃ q` is a right adjoint, so instance
  search finds that it preserves limits.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace PFunctor

namespace CompCat

/-- The left coclosure `[q/−]` as a functor on `CompCat.{u, u}` (Niu–Spivak, Prop 6.57
(p. 204)), the left adjoint of `tensorRight q` built from `Lens.fromCoclosureEquiv`. -/
def coclosureFunctor (q : CompCat.{u, u}) : CompCat.{u, u} ⥤ CompCat.{u, u} :=
  Adjunction.leftAdjointOfEquiv (G := tensorRight q)
    (F_obj := fun p => of (coclosure q.toPFunctor p.toPFunctor))
    (fun _ _ => Lens.fromCoclosureEquiv) fun _ _ _ _ _ => rfl

/-- `coclosureFunctor q` sends a lens `φ` to `Lens.coclosureMap (Lens.id q) φ`. -/
theorem coclosureFunctor_map (q : CompCat.{u, u}) {p p' : CompCat.{u, u}} (φ : p ⟶ p') :
    (coclosureFunctor q).map φ = Lens.coclosureMap (Lens.id q.toPFunctor) φ := rfl

/-- The left coclosure is left adjoint to `− ◃ q` (Niu–Spivak, Prop 6.57 (p. 204)). -/
def coclosureAdjunction (q : CompCat.{u, u}) : coclosureFunctor q ⊣ tensorRight q :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- `− ◃ q` is a right adjoint, with left adjoint `coclosureFunctor q`. Through this instance,
instance search finds `PreservesLimitsOfSize (tensorRight q)`: `− ◃ q` preserves limits for index
categories of every size (Niu–Spivak, Prop 6.68 (p. 207)). -/
instance instIsRightAdjointTensorRight (q : CompCat.{u, u}) : (tensorRight q).IsRightAdjoint :=
  ⟨_, ⟨coclosureAdjunction q⟩⟩

end CompCat

end PFunctor

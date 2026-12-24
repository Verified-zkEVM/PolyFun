/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.PatternRunsOnMatter.Basic
public import PolyFun.PFunctor.Cofree.Universal
public import PolyFun.PFunctor.Free.Universal
public import PolyFun.PFunctor.SubstMonoid.Convolution

/-!
# Universal characterization of pattern running

Libkind and Spivak construct the interaction

`FreeP P ⊗ CofreeP Q ⇆ FreeP (P ⊗ Q)`

by currying the one-generator synchronized step, extending it from the free substitution monoid
into the convolution monoid `[CofreeP Q, FreeP (P ⊗ Q)]`, and uncurrying. This file implements
that construction as `xi` and proves that it equals the executable `FreeP.runOn` of
`PolyFun/PFunctor/PatternRunsOnMatter/Basic.lean`, which is defined independently.

## Main definitions

* `PFunctor.FreeP.xiGenerator`: the one-generator synchronized step, curried into the
  convolution carrier.
* `PFunctor.FreeP.xiHom`: the substitution-monoid homomorphism that `FreeP.extend` induces from
  the generator.
* `PFunctor.FreeP.xi`: the interaction lens obtained by uncurrying `xiHom`.

## Main statements

* `PFunctor.FreeP.runObj_eq_mapObj_xi`: `runObj` is the object map of `xi`, with its backward map.
* `PFunctor.FreeP.runOn_eq_xi`: the executable `runOn` equals `xi`.
* `PFunctor.FreeP.xi_natural`: `xi` is natural in both generators.

## Implementation notes

The universal construction keeps the position universes independent, and the two universes of
`Q`. Its only constraint is that the direction universe of `P` is `max qA qB`. `CofreeP Q` raises
both carrier universes to that maximum. `SubstMonoid.Hom` and `FreeP.extend` require the position
universes of the free source and convolution target to agree, and likewise for the direction
universes. Setting the direction universe of `P` to the maximum meets both requirements
without resizing. The executable `runOn` keeps all four generator universes independent.

## References

* Libkind and Spivak [LS25], Section 3.2; see `REFERENCES.md`.
-/

@[expose] public section

universe pA pA' pB qA qB qA' qB' u

namespace PFunctor
namespace FreeP

/-- The one-generator synchronized step, curried into the convolution
carrier. -/
def xiGenerator (P : PFunctor.{pA, max qA qB}) (Q : PFunctor.{qA, qB}) :
    Lens P (SubstMonoid.convolution (CofreeP.comonoid Q)
      (FreeP.substMonoid (P ⊗ Q))).carrier :=
  Lens.curry (FreeP.generator (P ⊗ Q) ∘ₗ
    (Lens.id P ⊗ₗ CofreeP.cogenerator Q))

/-- The substitution-monoid homomorphism induced from the synchronized
generator by the free universal property. -/
def xiHom (P : PFunctor.{pA, max qA qB}) (Q : PFunctor.{qA, qB}) :
    SubstMonoid.Hom (FreeP.substMonoid P)
      (SubstMonoid.convolution (CofreeP.comonoid Q)
        (FreeP.substMonoid (P ⊗ Q))) :=
  FreeP.extend _ (xiGenerator P Q)

/-- The Libkind and Spivak interaction obtained by uncurrying the universal
substitution-monoid homomorphism. -/
def xi (P : PFunctor.{pA, max qA qB}) (Q : PFunctor.{qA, qB}) :
    Lens (FreeP P ⊗ CofreeP Q) (FreeP (P ⊗ Q)) :=
  Lens.uncurry (xiHom P Q).toLens

/-- Running a one-node pattern is exactly the synchronized generator step.
This operational equation is fully heterogeneous. -/
theorem runOn_comp_generator (P : PFunctor.{pA, pB}) (Q : PFunctor.{qA, qB}) :
    runOn P Q ∘ₗ
        (FreeP.generator P ⊗ₗ Lens.id (CofreeP Q)) =
      FreeP.generator (P ⊗ Q) ∘ₗ
        (Lens.id P ⊗ₗ CofreeP.cogenerator Q) := rfl

/-- The universal interaction restricts to the synchronized generator step. -/
theorem xi_comp_generator (P : PFunctor.{pA, max qA qB}) (Q : PFunctor.{qA, qB}) :
    xi P Q ∘ₗ
        (FreeP.generator P ⊗ₗ Lens.id (CofreeP Q)) =
      FreeP.generator (P ⊗ Q) ∘ₗ
        (Lens.id P ⊗ₗ CofreeP.cogenerator Q) := rfl

/-- Strong operational characterization of the universal interaction.
It identifies the complete output object, including the backward map from
output paths to source pattern paths and matter vertices. -/
theorem runObj_eq_mapObj_xi (P : PFunctor.{pA, max qA qB}) (Q : PFunctor.{qA, qB})
    (pattern : (FreeP P).A) (matter : (CofreeP Q).A) :
    runObj pattern matter =
      Lens.mapObj (xi P Q)
        (⟨(pattern, matter), id⟩ :
          (FreeP P ⊗ CofreeP Q).Obj
            (FreeM.Path pattern × M.Vertex matter)) := by
  induction pattern generalizing matter with
  | pure _ => rfl
  | liftBind a rest ih =>
      rw [runObj_liftBind]
      simp only [ih]
      rfl

/-- The executable synchronized traversal is exactly the paper's
internal-hom/convolution construction. -/
theorem runOn_eq_xi (P : PFunctor.{pA, max qA qB}) (Q : PFunctor.{qA, qB}) :
    runOn P Q = xi P Q :=
  Lens.ext_mapObj _ _ fun ⟨pattern, matter⟩ => runObj_eq_mapObj_xi P Q pattern matter

/-- The universal interaction is natural in both generators at the minimal
direction-universe ceilings required by its convolution construction. -/
theorem xi_natural {P : PFunctor.{pA, max qA qB}} {P' : PFunctor.{pA', max qA' qB'}}
    {Q : PFunctor.{qA, qB}} {Q' : PFunctor.{qA', qB'}} (f : Lens P P') (g : Lens Q Q') :
    xi P' Q' ∘ₗ (FreeP.map f ⊗ₗ CofreeP.map g) = FreeP.map (f ⊗ₗ g) ∘ₗ xi P Q := by
  simpa only [runOn_eq_xi] using runOn_natural f g

end FreeP
end PFunctor

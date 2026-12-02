/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.PatternRunsOnMatter.Module

/-!
# Regression tests for pattern running on matter

`FreeP.runOn` is natural in both generators with all eight source and target generator universes
independent. `FreeP.xi` is natural when the pattern's directions live in the universe
`max qA qB` that the matter polynomial `Q : PFunctor.{qA, qB}` induces.
-/

@[expose] public section

universe pA pB pA' pB' qA qB qA' qB'

namespace PFunctor
namespace PatternRunsOnMatterTest

/-- Naturality preserves all eight source/target generator universes. -/
example {P : PFunctor.{pA, pB}} {P' : PFunctor.{pA', pB'}}
    {Q : PFunctor.{qA, qB}} {Q' : PFunctor.{qA', qB'}}
    (f : Lens P P') (g : Lens Q Q') :
    FreeP.runOn P' Q' ∘ₗ (FreeP.map f ⊗ₗ CofreeP.map g) =
      FreeP.map (f ⊗ₗ g) ∘ₗ FreeP.runOn P Q :=
  FreeP.runOn_natural f g

example {P : PFunctor.{pA, max qA qB}}
    {P' : PFunctor.{pA', max qA' qB'}}
    {Q : PFunctor.{qA, qB}} {Q' : PFunctor.{qA', qB'}}
    (f : Lens P P') (g : Lens Q Q') :
    FreeP.xi P' Q' ∘ₗ (FreeP.map f ⊗ₗ CofreeP.map g) =
      FreeP.map (f ⊗ₗ g) ∘ₗ FreeP.xi P Q :=
  FreeP.xi_natural f g

end PatternRunsOnMatterTest
end PFunctor

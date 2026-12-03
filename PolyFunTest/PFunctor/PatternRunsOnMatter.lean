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
`max qA qB` that the matter polynomial `Q : PFunctor.{qA, qB}` induces. Concrete matter mapped by
`CofreeP.map` computes its labels by `rfl`.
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

/-! `rfl` computes the labels of a concrete matter tree mapped by `CofreeP.map`, at the root and at
a child reached through a pulled-back direction. These examples fail if `M.mapLens` stops
computing, for example because it is made irreducible. -/

inductive MatterLabel where
  | initial
  | afterZero
  | afterOne
  | afterTwo
  deriving DecidableEq

abbrev matterP : PFunctor := ⟨MatterLabel, fun _ => Fin 3⟩

def matterStep (history : List (Fin 3)) : matterP (List (Fin 3)) :=
  ⟨match history.head? with
    | none => .initial
    | some 0 => .afterZero
    | some 1 => .afterOne
    | some _ => .afterTwo,
    fun direction => direction :: history⟩

def matter : (CofreeP matterP).A := M.corec matterStep []

/-- Rotate ternary directions while changing the visible matter state. -/
def matterRotate : Lens matterP matterP :=
  (fun label => match label with
    | .initial => .afterOne
    | .afterZero => .afterTwo
    | .afterOne => .initial
    | .afterTwo => .afterZero) ⇆
  (fun _ direction => (direction + 1) % 3)

example : M.head ((CofreeP.map matterRotate).toFunA matter) = .afterOne := rfl

example : M.head (M.children ((CofreeP.map matterRotate).toFunA matter) 2) = .afterTwo := rfl

attribute [local irreducible] M.mapLens in
/-- Control: once `M.mapLens` is irreducible, `rfl` no longer computes the mapped label. -/
example : True := by
  fail_if_success
    have : M.head ((CofreeP.map matterRotate).toFunA matter) = .afterOne := rfl
  trivial

end PatternRunsOnMatterTest
end PFunctor

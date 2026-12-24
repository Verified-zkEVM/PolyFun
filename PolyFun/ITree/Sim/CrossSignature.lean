/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Bisim.CrossSignature
public import PolyFun.ITree.Sim.Facts

/-! # Event-renaming facts for relational interaction trees

This file connects `ITree.CrossSignatureWeakBisim`, defined in
`PolyFun/ITree/Bisim/CrossSignature.lean`, to pure event renaming by `ITree.mapSpec`. Every tree
is related to its renaming along a lens.

## Main definitions

* `ITree.EventSignatureRel.ofLens`: the graph of a lens as an event-signature relation. An event
  is related to its image, and a target reply is related to the source reply it pulls back to.

## Main statements

* `ITree.CrossSignatureWeakBisim.mapSpec`: every tree is related to its renaming
  `ITree.mapSpec φ t` by the graph of `φ`.

## Implementation notes

This file is separate from `PolyFun/ITree/Bisim/CrossSignature.lean` so that the relational
theory there does not import the simulation laws of `PolyFun/ITree/Sim/Facts.lean`.
-/

@[expose] public section

universe uEA uEB uFA uFB uα

namespace ITree

namespace EventSignatureRel

/-- The graph relation induced by a polynomial-functor lens.

A target reply is related precisely to the source reply obtained by pulling
it back along the lens. -/
def ofLens {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    (φ : PFunctor.Lens E F) : EventSignatureRel E F where
  event a b := b = φ.toFunA a
  reply a b hab x y := by
    subst b
    exact x = φ.toFunB a y

end EventSignatureRel

namespace CrossSignatureWeakBisim

variable {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
  {α : Type uα}

/-- Every tree is related to its pure event-renaming by the lens's graph
relation. -/
theorem mapSpec (φ : PFunctor.Lens E F) (t : ITree E α) :
    CrossSignatureWeakBisim (EventSignatureRel.ofLens φ) Eq t (ITree.mapSpec φ t) := by
  refine coinduct (EventSignatureRel.ofLens φ) Eq (fun x y => y = ITree.mapSpec φ x) ?_ rfl
  rintro t _ rfl
  refine ⟨_, _, .refl _, .refl _, ?_⟩
  induction t using shape_cases with
  | pure r =>
      rw [ITree.mapSpec_pure]
      exact .pure r r rfl (shape'_pure r) (shape'_pure r)
  | step t =>
      rw [ITree.mapSpec_step]
      exact .tau _ _ (shape'_step _) (shape'_step _) rfl
  | query a k =>
      rw [ITree.mapSpec_query]
      refine .query a (φ.toFunA a) rfl _ _ (shape'_query a k) (shape'_query _ _) ?_
      rintro _ y rfl
      rfl

end CrossSignatureWeakBisim

end ITree

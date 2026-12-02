/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.M.Vertex

/-!
# Regression tests for finite M-type vertices

These examples exercise lens mapping and vertex transport at independent position/direction
universes, and the `simp` rules that compose and cancel vertex transports.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃

namespace PFunctor
namespace MVertexTest

/-- Lens mapping fuses with an independently universe-polymorphic coalgebra. -/
example {α : Type uA₃} (P : PFunctor.{uA, uB})
    (Q : PFunctor.{uA₂, uB₂}) (l : Lens P Q) (step : α → P α)
    (seed : α) :
    M.mapLens l (M.corec step seed) =
      M.corec (fun state => Lens.mapObj l (step state)) seed :=
  M.mapLens_corec l step seed

/-- Vertex transport composes without exposing the underlying dependent
cast. -/
example (P : PFunctor.{uA, uB}) {tree tree' tree'' : M P}
    (h : tree = tree') (h' : tree' = tree'')
    (vertex : M.Vertex tree) :
    M.Vertex.castEquiv h' (M.Vertex.castEquiv h vertex) =
      M.Vertex.castEquiv (h.trans h') vertex := by
  simp

/-- Forward and backward vertex transports cancel. -/
example (P : PFunctor.{uA, uB}) {tree tree' : M P}
    (h : tree = tree') (vertex : M.Vertex tree) :
    M.Vertex.castEquiv h.symm (M.Vertex.castEquiv h vertex) = vertex := by
  simp

/-- Contravariant vertex transport is itself functorial across fully
independent polynomial universes. -/
example (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₂, uB₂})
    (R : PFunctor.{uA₃, uB₃}) (f : Lens P Q) (g : Lens Q R)
    (tree : M P) (vertex : M.Vertex (M.mapLens (g ∘ₗ f) tree)) :
    M.Vertex.pullMapLens (g ∘ₗ f) tree vertex =
      M.Vertex.pullMapLens f tree
        (M.Vertex.pullMapLens g (M.mapLens f tree)
          (M.Vertex.castEquiv (M.mapLens_comp g f tree) vertex)) :=
  M.Vertex.pullMapLens_comp g f tree vertex

end MVertexTest
end PFunctor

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
universes, the `simp` rules that compose and cancel vertex transports, and the `simp` rules for
splitting a vertex and pulling it back along a lens.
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

/-!
## Splitting and pulling back under `simp`

`simp` alone recombines a split vertex, pushes a transport through a child, and reads the depth
and the identity case of `pullMapLens`. Each example first checks that `simp` fails without the
lemma it needs, then closes the goal. `subtree_pullMapLens` needs no example here, because a
`simp_all` proof in `PolyFun/PFunctor/Cofree/Polynomial.lean` depends on its attribute.
-/

example (P : PFunctor.{uA, uB}) {tree : M P} (n : ℕ) (vertex : M.Vertex tree) :
    M.Vertex.append (M.Vertex.splitAt n vertex).1 (M.Vertex.splitAt n vertex).2 = vertex := by
  fail_if_success simp [-M.Vertex.append_splitAt]
  simp

example (P : PFunctor.{uA, uB}) {tree tree' : M P} (h : tree = tree')
    (direction : P.B (M.head tree)) (next : M.Vertex (M.children tree direction)) :
    M.Vertex.castEquiv h (.child direction next) =
      .child (M.castDirection h direction)
        (M.Vertex.castEquiv (M.children_castDirection h direction) next) := by
  fail_if_success simp [-M.Vertex.castEquiv_child]
  simp

example (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₂, uB₂}) (l : Lens P Q) (tree : M P)
    (vertex : M.Vertex (M.mapLens l tree)) :
    (M.Vertex.pullMapLens l tree vertex).depth = vertex.depth := by
  fail_if_success simp [-M.Vertex.depth_pullMapLens]
  simp

example (P : PFunctor.{uA, uB}) (tree : M P) (vertex : M.Vertex (M.mapLens (Lens.id P) tree)) :
    M.Vertex.pullMapLens (Lens.id P) tree vertex =
      M.Vertex.castEquiv (M.mapLens_id tree) vertex := by
  fail_if_success simp [-M.Vertex.pullMapLens_id]
  simp

end MVertexTest
end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.PatternRunsOnMatter.Universal
public import PolyFun.PFunctor.Cofree.LaxMonoidal

/-!
# The pattern-runs-on-matter module laws

This file proves the unit and associativity equations of Libkind and Spivak, Theorem 3.4, for the
pattern-running lens `FreeP.runOn` of `PolyFun/PFunctor/PatternRunsOnMatter/Basic.lean` and the
universal construction `FreeP.xi` of `PolyFun/PFunctor/PatternRunsOnMatter/Universal.lean`.
These are the laws that make the free monad monad `FreeP` a module over the cofree comonad
comonad `CofreeP`, as in the title of the paper. The file uses the right-action orientation of
Equation (1) of the paper, `FreeP P ⊗ CofreeP Q ⇆ FreeP (P ⊗ Q)`. Appendix D of the paper draws
symmetry-equivalent left-action diagrams, and this file inserts no symmetry beyond the ones in the
statements.

## Main statements

* `PFunctor.FreeP.runOn_unit`, `PFunctor.FreeP.xi_unit`: right-unit coherence.
* `PFunctor.FreeP.runOn_assoc`, `PFunctor.FreeP.xi_assoc`: associativity coherence.

## Implementation notes

The laws are stated in one universe because they compare the universal construction `xi` and the
cofree lax-monoidal structure inside a fixed polynomial category. The executable `runOn` and its
naturality keep all universes independent in `PolyFun/PFunctor/PatternRunsOnMatter/Basic.lean`.

## References

* Libkind and Spivak [LS25], Theorem 3.4, Equation (1) and Appendix D; see `REFERENCES.md`.
-/

@[expose] public section

universe u

namespace PFunctor
namespace FreeP

/- Path indices are compared at implicit transparency; the node normal form
`(FreeM.lift a).bind rest` and the constructor `FreeM.liftBind a rest` must agree there. -/
attribute [local implicit_reducible] PFunctor.FreeM.bind PFunctor.FreeM.lift
  PFunctor.tensor FreeP.node Comonoid.Hom.ofCategoryLaws CofreeP.comonoid
  CofreeP.cogenerator CofreeP.extend CofreeP.laxTensorHom CofreeP.laxTensor

private theorem runObj_unit (P : PFunctor.{u, u})
    (pattern : (FreeP P).A) :
    Lens.mapObj (FreeP.map (Lens.Equiv.tensorY (P := P)).toLens)
        (FreeP.relabel
          (fun pulled => (pulled.1, PUnit.unit))
          (runObj pattern
            ((CofreeP.laxUnit.{u, u}).toFunA
              (PUnit.unit : y.{u, u}.A)))) =
      (.mk pattern (fun path => (path, PUnit.unit)) :
        (FreeP P).Obj (FreeM.Path pattern × PUnit.{u + 1})) := by
  induction pattern with
  | pure value => rfl
  | liftBind a rest ih =>
      exact congrArg (FreeP.node a) (funext fun direction => congrArg
        (FreeP.relabel fun pulled : FreeM.Path (rest direction) × PUnit.{u + 1} =>
          (FreeM.Path.cons a rest direction pulled.1, pulled.2))
        (ih direction))

private def unitLhs (P : PFunctor.{u, u}) :
    Lens (FreeP P ⊗ y.{u, u}) (FreeP P) :=
  (FreeP.map (Lens.Equiv.tensorY (P := P)).toLens ∘ₗ
      runOn P y.{u, u}) ∘ₗ
    (Lens.id (FreeP P) ⊗ₗ CofreeP.laxUnit.{u, u})

private theorem unitObj (P : PFunctor.{u, u})
    (pattern : (FreeP P).A) :
    Lens.mapObj (unitLhs P)
        (⟨(pattern, (PUnit.unit : y.{u, u}.A)), id⟩ :
          (FreeP P ⊗ y.{u, u}).Obj
            (FreeM.Path pattern × PUnit.{u + 1})) =
      Lens.mapObj (Lens.Equiv.tensorY (P := FreeP P)).toLens
        (⟨(pattern, (PUnit.unit : y.{u, u}.A)), id⟩ :
          (FreeP P ⊗ y.{u, u}).Obj
            (FreeM.Path pattern × PUnit.{u + 1})) :=
  runObj_unit P pattern

/-- Right-unit coherence for the executable pattern action. -/
theorem runOn_unit (P : PFunctor.{u, u}) :
    (FreeP.map (Lens.Equiv.tensorY (P := P)).toLens ∘ₗ
        runOn P y.{u, u}) ∘ₗ
        (Lens.id (FreeP P) ⊗ₗ CofreeP.laxUnit.{u, u}) =
      (Lens.Equiv.tensorY (P := FreeP P)).toLens :=
  Lens.ext_mapObj _ _ fun (pattern, _) => unitObj P pattern

/-- Right-unit coherence for the universal interaction. -/
theorem xi_unit (P : PFunctor.{u, u}) :
    (FreeP.map (Lens.Equiv.tensorY (P := P)).toLens ∘ₗ
        xi P y.{u, u}) ∘ₗ
        (Lens.id (FreeP P) ⊗ₗ CofreeP.laxUnit.{u, u}) =
      (Lens.Equiv.tensorY (P := FreeP P)).toLens := by
  simpa only [runOn_eq_xi] using runOn_unit P

/-! ## Associativity -/

@[implicit_reducible] private def vertexPairObj {Q R : PFunctor.{u, u}}
    (matterQ : (CofreeP Q).A) (matterR : (CofreeP R).A) :
    (CofreeP Q ⊗ CofreeP R).Obj
      (M.Vertex matterQ × M.Vertex matterR) :=
  Obj.mk (matterQ, matterR) id

@[implicit_reducible] private def laxTensorVertexObj {Q R : PFunctor.{u, u}}
    (matterQ : (CofreeP Q).A) (matterR : (CofreeP R).A) :
    (CofreeP (Q ⊗ R)).Obj (M.Vertex matterQ × M.Vertex matterR) :=
  Lens.mapObj (CofreeP.laxTensor Q R) (vertexPairObj matterQ matterR)

private theorem laxTensorVertexObj_child (Q R : PFunctor.{u, u})
    (matterQ : (CofreeP Q).A) (matterR : (CofreeP R).A)
    (direction : Q.B (M.head matterQ) × R.B (M.head matterR)) :
    (⟨M.children (laxTensorVertexObj matterQ matterR).1 direction,
        fun next => (laxTensorVertexObj matterQ matterR).2
          (.child direction next)⟩ :
      (CofreeP (Q ⊗ R)).Obj (M.Vertex matterQ × M.Vertex matterR)) =
    let mappedChild := Lens.mapObj (CofreeP.laxTensor Q R)
      (Obj.mk (M.children matterQ direction.1,
          M.children matterR direction.2) id :
        (CofreeP Q ⊗ CofreeP R).Obj
          (M.Vertex (M.children matterQ direction.1) ×
            M.Vertex (M.children matterR direction.2)))
    ⟨mappedChild.1, fun next =>
      let pulled := mappedChild.2 next
      (.child direction.1 pulled.1, .child direction.2 pulled.2)⟩ :=
  CofreeP.laxTensor_childObj Q R matterQ matterR direction

private theorem runObj_assoc (P Q R : PFunctor.{u, u})
    (pattern : (FreeP P).A) (matterQ : (CofreeP Q).A)
    (matterR : (CofreeP R).A) :
    FreeP.relabel (fun pulled => ((pulled.1, pulled.2.1), pulled.2.2))
      (runLabeled pattern (laxTensorVertexObj matterQ matterR)) =
      Lens.mapObj (FreeP.map
          (Lens.Equiv.tensorAssoc
            (P := P) (Q := Q) (R := R)).toLens)
        (FreeP.relabel
          (fun pulled => ((runObj pattern matterQ).2 pulled.1, pulled.2))
          (runObj (runObj pattern matterQ).1 matterR)) := by
  induction pattern generalizing matterQ matterR with
  | pure value =>
      refine Obj.ext rfl (heq_of_eq (funext fun _ => ?_))
      exact congrArg (fun vertices => ((PUnit.unit, vertices.1), vertices.2))
        (CofreeP.laxTensor_toFunB_root Q R matterQ matterR)
  | liftBind a rest ih =>
      -- `hpair` moves the paired matter to its child, and `hchild` runs the selected children.
      have hpair (direction : P.B a × Q.B (M.head matterQ) × R.B (M.head matterR)) :=
        congrArg
          (fun child => FreeP.relabel (P := P ⊗ (Q ⊗ R))
            (fun pulled : FreeM.Path (rest direction.1) × M.Vertex matterQ × M.Vertex matterR =>
              ((FreeM.Path.cons a rest direction.1 pulled.1, pulled.2.1), pulled.2.2))
            (runLabeled (rest direction.1) child))
          (laxTensorVertexObj_child Q R matterQ matterR direction.2)
      have hchild (direction : P.B a × Q.B (M.head matterQ) × R.B (M.head matterR)) :=
        congrArg
          (FreeP.relabel (P := P ⊗ (Q ⊗ R)) fun pulled :
              (FreeM.Path (rest direction.1) × M.Vertex (M.children matterQ direction.2.1)) ×
                M.Vertex (M.children matterR direction.2.2) =>
            ((FreeM.Path.cons a rest direction.1 pulled.1.1,
                M.Vertex.child direction.2.1 pulled.1.2),
              M.Vertex.child direction.2.2 pulled.2))
          (ih direction.1 (M.children matterQ direction.2.1) (M.children matterR direction.2.2))
      -- The two rewriting steps hold by `rfl`. They align the terms, so that unification is fast.
      rw [runLabeled_liftBind, FreeP.relabel_node, runObj_liftBind, FreeP.runObj_node,
        FreeP.relabel_node, FreeP.mapObj_node]
      refine congrArg (FreeP.node (P := P ⊗ (Q ⊗ R)) (a, (M.head matterQ, M.head matterR)))
        (funext fun direction => ((hpair direction).trans (hchild direction)).trans ?_)
      simp only [FreeP.mapObj_relabel, FreeP.relabel_relabel]
      rfl

/-- Associativity coherence for the executable pattern action. -/
theorem runOn_assoc (P Q R : PFunctor.{u, u}) :
    (runOn P (Q ⊗ R) ∘ₗ
        (Lens.id (FreeP P) ⊗ₗ CofreeP.laxTensor Q R)) ∘ₗ
        (Lens.Equiv.tensorAssoc
          (P := FreeP P) (Q := CofreeP Q)
          (R := CofreeP R)).toLens =
      (FreeP.map
          (Lens.Equiv.tensorAssoc
            (P := P) (Q := Q) (R := R)).toLens ∘ₗ
        runOn (P ⊗ Q) R) ∘ₗ
        (runOn P Q ⊗ₗ Lens.id (CofreeP R)) :=
  Lens.ext_mapObj _ _ fun ((pattern, matterQ), matterR) =>
    runObj_assoc P Q R pattern matterQ matterR

/-- Associativity coherence for the universal interaction. -/
theorem xi_assoc (P Q R : PFunctor.{u, u}) :
    (xi P (Q ⊗ R) ∘ₗ
        (Lens.id (FreeP P) ⊗ₗ CofreeP.laxTensor Q R)) ∘ₗ
        (Lens.Equiv.tensorAssoc
          (P := FreeP P) (Q := CofreeP Q)
          (R := CofreeP R)).toLens =
      (FreeP.map
          (Lens.Equiv.tensorAssoc
            (P := P) (Q := Q) (R := R)).toLens ∘ₗ
        xi (P ⊗ Q) R) ∘ₗ
        (xi P Q ⊗ₗ Lens.id (CofreeP R)) := by
  simpa only [runOn_eq_xi] using runOn_assoc P Q R

end FreeP
end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Cofree.Universal

/-!
# Finite projections of the cofree polynomial comonoid

For a polynomial `P`, the cofree polynomial `CofreeP P` stores an infinite
`P`-tree as its position and a finite vertex as its direction. The lens
`CofreeP.projectionN P n` truncates this data to the first `n` layers, with
codomain the right-nested composition power `compNth P n`. Use it to read off the first `n`
steps of a run of a comonoid morphism into the cofree comonoid.

The definition is structural and polymorphic in the two universes of `P`. When the positions
and directions of `P` share one universe `u`, `projectionN P n` agrees with `n`-fold
comultiplication followed by the `n`-fold cogenerator. This gives the general finite-run
equation of Niu and Spivak [NS24], Proposition 8.49.

## Main definitions

* `PFunctor.CofreeP.projectionN`: the depth-`n` projection `CofreeP P ⇆ compNth P n`.

## Main statements

* `PFunctor.CofreeP.depth_projectionN_toFunB`: every direction of `compNth P n` pulls back to a
  vertex of depth exactly `n`.
* `PFunctor.CofreeP.projectionN_eq_compNthMap_comp_comulN`: the projection is `n`-fold
  comultiplication followed by the `n`-fold cogenerator.
* `PFunctor.CofreeP.projectionN_comp_toLens`: a comonoid morphism into the cofree comonoid
  commutes with every finite projection.
* `PFunctor.CofreeP.projectionN_comp_extend`: [NS24], Proposition 8.49. Projecting the cofree
  extension of a lens to depth `n` gives its `n`-step run.

## Implementation notes

The file does not state the splitting equation for a sum of depths `l + m`. With right-nested
composition powers, that equation first needs an explicit reassociation equivalence between
`compNth P (l + m)` and `compNth P l ◃ compNth P m`.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uB u

namespace PFunctor
namespace CofreeP

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the depth calculations below rewrite finite-projection directions whose
types are indexed through `M.Vertex.depth`, `compNth`, and the composition
product, which must unfold there for the rewrites to type-check.
`implicit_reducible` (unlike `reducible`) keeps them opaque to simp and
typeclass resolution, and needs no `allowUnsafeReducibility`. -/
attribute [local implicit_reducible]
  M.Vertex.depth compNth Lens.comp Lens.compMap cogenerator comul M.Vertex.subtree M.head
  M.children

/-! ## Structural finite projections -/

/-- The depth-`n` finite projection of a cofree polynomial tree.

At depth zero it keeps only the composition unit and pulls its unique
direction back to the root.  At a successor depth it exposes the root layer
and recursively projects each child subtree.  Consequently every composite
direction pulls back to a vertex of exactly depth `n`. -/
@[implicit_reducible]
def projectionN (P : PFunctor.{uA, uB}) : (n : ℕ) →
    Lens (CofreeP P) (compNth P n)
  | 0 =>
      { toFunA := fun _ => PUnit.unit
        toFunB := fun tree _ => .root tree }
  | n + 1 =>
      (cogenerator P ◃ₗ projectionN P n) ∘ₗ comul

@[simp]
theorem projectionN_zero_toFunA (P : PFunctor.{uA, uB}) (tree : M P) :
    (projectionN P 0).toFunA tree = PUnit.unit :=
  rfl

@[simp]
theorem projectionN_zero_toFunB (P : PFunctor.{uA, uB}) (tree : M P)
    (direction : (compNth P 0).B ((projectionN P 0).toFunA tree)) :
    (projectionN P 0).toFunB tree direction = .root tree :=
  rfl

@[simp]
theorem projectionN_succ_toFunA (P : PFunctor.{uA, uB}) (n : ℕ)
    (tree : M P) :
    (projectionN P (n + 1)).toFunA tree =
      ⟨M.head tree, fun direction =>
        (projectionN P n).toFunA (M.children tree direction)⟩ :=
  rfl

@[simp]
theorem projectionN_succ_toFunB (P : PFunctor.{uA, uB}) (n : ℕ)
    (tree : M P)
    (direction :
      (compNth P (n + 1)).B ((projectionN P (n + 1)).toFunA tree)) :
    (projectionN P (n + 1)).toFunB tree direction =
      .child direction.1
        ((projectionN P n).toFunB
          (M.children tree direction.1) direction.2) :=
  rfl

/-- Pulling a depth-`n` composite direction back through `projectionN`
selects a cofree vertex at exactly depth `n`. -/
theorem depth_projectionN_toFunB (P : PFunctor.{uA, uB}) :
    (n : ℕ) → (tree : M P) →
      (direction :
        (compNth P n).B ((projectionN P n).toFunA tree)) →
      M.Vertex.depth ((projectionN P n).toFunB tree direction) = n
  | 0, tree, direction => by
      simp only [projectionN_zero_toFunB, M.Vertex.depth_root]
  | n + 1, tree, direction => by
      simp only [projectionN_succ_toFunB, M.Vertex.depth_child,
        depth_projectionN_toFunB P n]

/-! ## Low-depth coherence -/

/-- When the positions and directions of `P` share one universe, the zero-stage projection is
the cofree counit. -/
@[simp]
theorem projectionN_zero (P : PFunctor.{u, u}) :
    projectionN P 0 = counit :=
  rfl

/-- The first finite projection is the cogenerator after removing the
right-hand composition unit.  The unitor is necessary because
`compNth P 1 = P ◃ y`, not `P`. -/
theorem compY_comp_projectionN_one (P : PFunctor.{uA, uB}) :
    Lens.Equiv.compY.toLens ∘ₗ projectionN P 1 = cogenerator P :=
  rfl

/-- The second finite projection agrees with one comultiplication followed by
the cogenerator on both components, after removing the innermost right unit. -/
theorem compMap_compY_comp_projectionN_two (P : PFunctor.{uA, uB}) :
    (Lens.id P ◃ₗ Lens.Equiv.compY.toLens) ∘ₗ projectionN P 2 =
      (cogenerator P ◃ₗ cogenerator P) ∘ₗ comul :=
  rfl

/-! ## Algebraic characterization and Proposition 8.49 -/

/-- When the positions and directions of `P` share one universe, structural finite projection
is iterated comultiplication followed by the iterated cogenerator. -/
theorem projectionN_eq_compNthMap_comp_comulN
    (P : PFunctor.{u, u}) (n : ℕ) :
    projectionN P n =
      (cogenerator P).compNthMap n ∘ₗ (comonoid P).comulN n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [projectionN, Comonoid.comulN_succ, Lens.compNthMap_succ, ih]
      have hmap :
          cogenerator P ◃ₗ
              ((cogenerator P).compNthMap n ∘ₗ
                (comonoid P).comulN n) =
            (cogenerator P ◃ₗ (cogenerator P).compNthMap n) ∘ₗ
              (Lens.id (CofreeP P) ◃ₗ (comonoid P).comulN n) := by
        change
          ((cogenerator P ∘ₗ Lens.id (CofreeP P)) ◃ₗ
              ((cogenerator P).compNthMap n ∘ₗ
                (comonoid P).comulN n)) = _
        exact Lens.compMap_comp
          (Lens.id (CofreeP P)) ((comonoid P).comulN n)
          (cogenerator P) ((cogenerator P).compNthMap n)
      have houter := congrArg (fun lens => lens ∘ₗ comul) hmap
      have hassoc := Lens.comp_assoc
        (cogenerator P ◃ₗ (cogenerator P).compNthMap n)
        (Lens.id (CofreeP P) ◃ₗ (comonoid P).comulN n)
        comul
      have houter' :
          (cogenerator P ◃ₗ
              ((cogenerator P).compNthMap n ∘ₗ
                (comonoid P).comulN n)) ∘ₗ comul =
            ((cogenerator P ◃ₗ
                (cogenerator P).compNthMap n) ∘ₗ
              (Lens.id (CofreeP P) ◃ₗ
                (comonoid P).comulN n)) ∘ₗ comul := by
        simpa only [comonoid_carrier, comonoid_comul] using houter
      have hassoc' :
          ((cogenerator P ◃ₗ
              (cogenerator P).compNthMap n) ∘ₗ
            (Lens.id (CofreeP P) ◃ₗ
              (comonoid P).comulN n)) ∘ₗ comul =
            (cogenerator P ◃ₗ
              (cogenerator P).compNthMap n) ∘ₗ
              ((Lens.id (CofreeP P) ◃ₗ
                (comonoid P).comulN n) ∘ₗ comul) := by
        simpa only [comonoid_carrier, comonoid_comul] using hassoc
      exact houter'.trans hassoc'

/-- A retrofunctor into the cofree comonoid commutes with every finite
projection.  This is the structural form of the finite-run equation, with the
one-layer restriction of the retrofunctor on the right. -/
theorem projectionN_comp_toLens
    {P : PFunctor.{u, u}} {C : Comonoid.{u, u}}
    (hom : Comonoid.Hom C (comonoid P)) (n : ℕ) :
    projectionN P n ∘ₗ hom.toLens =
      (restrict C hom).compNthMap n ∘ₗ C.comulN n := by
  rw [projectionN_eq_compNthMap_comp_comulN]
  change ((cogenerator P).compNthMap n ∘ₗ
      (comonoid P).comulN n) ∘ₗ hom.toLens = _
  calc
    _ = (cogenerator P).compNthMap n ∘ₗ
          ((comonoid P).comulN n ∘ₗ hom.toLens) :=
      Lens.comp_assoc _ _ _
    _ = (cogenerator P).compNthMap n ∘ₗ
          (hom.toLens.compNthMap n ∘ₗ C.comulN n) := by
      simpa only [comonoid_carrier] using
        congrArg (fun lens => (cogenerator P).compNthMap n ∘ₗ lens)
          (hom.map_comulN n)
    _ = ((cogenerator P).compNthMap n ∘ₗ
          hom.toLens.compNthMap n) ∘ₗ C.comulN n :=
      (Lens.comp_assoc _ _ _).symm
    _ = (cogenerator P ∘ₗ hom.toLens).compNthMap n ∘ₗ
          C.comulN n := by
      exact congrArg (fun lens => lens ∘ₗ C.comulN n)
        (Lens.compNthMap_comp (cogenerator P) hom.toLens n).symm
    _ = _ := rfl

/-- **Niu–Spivak Proposition 8.49.** Projecting the cofree extension of a
generator lens to depth `n` is its `n`-step run. -/
theorem projectionN_comp_extend
    {P : PFunctor.{u, u}} (C : Comonoid.{u, u})
    (lens : Lens C.carrier P) (n : ℕ) :
    projectionN P n ∘ₗ (extend C lens).toLens =
      lens.compNthMap n ∘ₗ C.comulN n := by
  simpa only [restrict_extend] using
    projectionN_comp_toLens (extend C lens) n

end CofreeP
end PFunctor

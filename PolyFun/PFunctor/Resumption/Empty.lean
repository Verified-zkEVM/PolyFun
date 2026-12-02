/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Resumption
public import PolyFun.PFunctor.M.Vertex

/-!
# Non-returning resumptions and M-types

When the return type is empty, the return summand of the resumption polynomial `P + C PEmpty`
disappears. This file shows that `Resumption P PEmpty` is equivalent to the M-type `M P` of
possibly infinite behavior trees, whose nodes are all queries. A query with an empty answer
type can still be a leaf.

## Main definitions

* `PFunctor.M.toEmptyResumption`: regard a behavior tree as a resumption that never returns.
* `PFunctor.M.ofEmptyResumption`: forget the impossible return case of a resumption.
* `PFunctor.M.equivEmptyResumption`: the equivalence `M P ≃ Resumption P PEmpty`.
-/

@[expose] public section

universe uA uB uR

namespace PFunctor
namespace M

variable {P : PFunctor.{uA, uB}}

/-- Eliminate the empty return summand from the resumption polynomial. -/
def emptyResumptionPolyEquiv :
    Lens.Equiv.{max uA uR, uB, uA, uB}
      (P + C.{uR, uB} PEmpty.{uR + 1}) P := by
  simpa only [C_pempty] using
    (Lens.Equiv.sumZero (P := P) : Lens.Equiv.{max uA uR, uB, uA, uB}
      (P + (0 : PFunctor.{uR, uB})) P)

/-- Regard a behavior tree as a resumption that can only issue queries. -/
def toEmptyResumption (tree : M P) : Resumption P PEmpty.{uR + 1} :=
  M.mapLens (emptyResumptionPolyEquiv (P := P)).invLens tree

/-- The empty-resumption encoding preserves the current M-tree position and
recursively encodes the child selected by each direction. -/
@[simp] theorem dest_toEmptyResumption (tree : M P) :
    Resumption.dest
        (toEmptyResumption tree : Resumption P PEmpty.{uR + 1}) =
      Sum.inr ⟨M.head tree, fun direction =>
        toEmptyResumption (M.children tree direction)⟩ := by
  unfold Resumption.dest toEmptyResumption
  rw [M.dest_mapLens]
  rfl

/-- Forget the impossible return case of an empty-valued resumption. -/
def ofEmptyResumption
    (computation : Resumption P PEmpty.{uR + 1}) : M P :=
  M.mapLens (emptyResumptionPolyEquiv (P := P)).toLens computation

/-- Decoding an encoded behavior tree gives the tree back. -/
@[simp] theorem ofEmptyResumption_toEmptyResumption (tree : M P) :
    ofEmptyResumption (toEmptyResumption tree :
      Resumption P PEmpty.{uR + 1}) = tree := by
  unfold ofEmptyResumption toEmptyResumption
  rw [← M.mapLens_comp,
    (emptyResumptionPolyEquiv (P := P)).right_inv,
    M.mapLens_id]

/-- Encoding a decoded resumption gives the resumption back. -/
@[simp] theorem toEmptyResumption_ofEmptyResumption
    (computation : Resumption P PEmpty.{uR + 1}) :
    toEmptyResumption (ofEmptyResumption computation) = computation := by
  unfold ofEmptyResumption toEmptyResumption
  rw [← M.mapLens_comp,
    (emptyResumptionPolyEquiv (P := P)).left_inv,
    M.mapLens_id]

/-- Behavior trees are equivalent to resumptions with an empty return type. -/
def equivEmptyResumption :
    M P ≃ Resumption P PEmpty.{uR + 1} where
  toFun := toEmptyResumption
  invFun := ofEmptyResumption
  left_inv := ofEmptyResumption_toEmptyResumption
  right_inv := toEmptyResumption_ofEmptyResumption

end M
end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Lens.BangW.Euclidean

/-!
# Reading a Euclidean adjoint through the public lens module

Two distinct outputs select the same input. Their opposite weights cancel at that input.
-/

public section

namespace PolyFunTest.EuclideanGather

open PFunctor

/-- Outputs zero and one both read input zero. -/
def select : Lens (purePower.{0, 0} (Fin 2)) (purePower.{0, 0} (Fin 3)) where
  toFunA := id
  toFunB _ j := if j = 2 then 1 else 0

private noncomputable def weights : Fin 3 →₀ ℝ :=
  Finsupp.single 0 1 + Finsupp.single 1 (-1)

private theorem cancel :
    (select.euclideanGather PUnit.unit).adjoint (WithLp.toLp 2 (weights : Fin 3 → ℝ)) = 0 := by
  have h : (Lens.bangWMap select).toFunB PUnit.unit weights = 0 := by
    simp only [Lens.bangWMap, weights, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    change Finsupp.single (0 : Fin 2) (1 : ℝ) + Finsupp.single 0 (-1) = 0
    rw [← Finsupp.single_add]
    simp
  rw [select.euclideanGather_adjoint, h]
  rfl

example (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (select.euclideanGather PUnit.unit) x).adjoint
      (WithLp.toLp 2 (weights : Fin 3 → ℝ)) = 0 := by
  rw [(select.hasFDerivAt_euclideanGather PUnit.unit x).fderiv]
  exact cancel

end PolyFunTest.EuclideanGather

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Lens.BangW
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean derivatives of lens reindexing

At a fixed shape, a lens gathers real coordinates by reading one input for each output.
This coordinate map is continuous and linear, and its derivative at every input is the same map.
When both fibres are finite, its Hilbert adjoint adds weights along the lens's backward map. The
adjoint is taken for the standard dot product on each finite fibre (`EuclideanSpace ℝ ι`). At each
input coordinate it sums the weights of the outputs that read that coordinate.

## Main definitions

* `PFunctor.Lens.euclideanGather`: the continuous linear map that reads, for each output
  coordinate, the input coordinate that the lens selects.

## Main statements

* `PFunctor.Lens.hasFDerivAt_euclideanGather`: the Fréchet derivative of gathering at every input
  is gathering itself.
* `PFunctor.Lens.euclideanGather_adjoint`: the adjoint of gathering is the weight pushforward
  `PFunctor.Lens.bangWMap`.
* `PFunctor.Lens.fderiv_euclideanGather_adjoint`: the adjoint of the derivative at every input is
  the same pushforward.
-/

public section

namespace PFunctor.Lens

open scoped RealInnerProductSpace

universe u v u' v'

variable {P : PFunctor.{u, v}} {Q : PFunctor.{u', v'}} (l : Lens P Q) (a : P.A)

/-- The continuous linear map that reads the input coordinate selected by each output. -/
noncomputable def euclideanGather :
    EuclideanSpace ℝ (P.B a) →L[ℝ] EuclideanSpace ℝ (Q.B (l.toFunA a)) :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (l.toFunB a j))

@[simp]
theorem euclideanGather_apply (x : EuclideanSpace ℝ (P.B a)) (j : Q.B (l.toFunA a)) :
    l.euclideanGather a x j = x (l.toFunB a j) := by
  simp [euclideanGather]

/-- At each input the Fréchet derivative of gathering is the same coordinate map. -/
theorem hasFDerivAt_euclideanGather (x : EuclideanSpace ℝ (P.B a)) :
    HasFDerivAt (l.euclideanGather a) (l.euclideanGather a) x :=
  (l.euclideanGather a).hasFDerivAt

private theorem inner_toLp_finsupp {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (w : ι →₀ ℝ) :
    ⟪x, WithLp.toLp 2 (w : ι → ℝ)⟫ =
      Finsupp.liftAddHom (fun i => AddMonoidHom.mulRight (x i)) w := by
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [PiLp.inner_apply, mul_comm]

variable [Fintype (P.B a)] [Fintype (Q.B (l.toFunA a))]

/-- The adjoint of gathering pushes finite weights through the lens. A collision of
output coordinates adds their weights at the common input coordinate. -/
theorem euclideanGather_adjoint (w : Q.B (l.toFunA a) →₀ ℝ) :
    (l.euclideanGather a).adjoint (WithLp.toLp 2 (w : _ → ℝ)) =
      WithLp.toLp 2 (⇑((bangWMap (S := ℝ) l).toFunB a w)) := by
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_toLp_finsupp, inner_toLp_finsupp]
  exact (l.liftAddHom_bangWMap (PFunctor.Obj.mk a fun i => AddMonoidHom.mulRight (v i)) w).symm

/-- At every input the adjoint of the derivative returns the weights of the gather. -/
theorem fderiv_euclideanGather_adjoint (x : EuclideanSpace ℝ (P.B a))
    (w : Q.B (l.toFunA a) →₀ ℝ) :
    (fderiv ℝ (l.euclideanGather a) x).adjoint (WithLp.toLp 2 (w : _ → ℝ)) =
      WithLp.toLp 2 (⇑((bangWMap (S := ℝ) l).toFunB a w)) := by
  rw [(l.hasFDerivAt_euclideanGather a x).fderiv, l.euclideanGather_adjoint]

end PFunctor.Lens

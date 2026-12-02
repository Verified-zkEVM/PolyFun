/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Factorization

/-!
# Examples for the vertical–cartesian factorization

Regression tests: `simp` closes the triangles of the canonical diagonal and shows the inverse leg
of a lens equivalence vertical and cartesian, the two classes chain under instance inference at
independent universes, and a concrete cartesian lens (`inl`) fails to be vertical when the right
summand has a position.
-/

@[expose] public section

universe u v w z

namespace PFunctor

variable {P Q : PFunctor.{u, u}}

section Orthogonality

variable {R S : PFunctor.{u, u}}

/-- The canonical diagonal triangles are simp-normal forms. -/
example (v : Lens P Q) (f : Lens P R) (c : Lens R S) (g : Lens Q S) (hv : v.IsVertical)
    (hc : c.IsCartesian) (comm : c ∘ₗ f = g ∘ₗ v) :
    Lens.verticalCartesianDiagonal v f c g hv hc comm ∘ₗ v = f ∧
      c ∘ₗ Lens.verticalCartesianDiagonal v f c g hv hc comm = g := by
  simp

end Orthogonality

/-- `inl : P ⇆ P + Q` is not vertical: its position map `Sum.inl` is not surjective when `Q` has
positions. -/
example (q : Q.A) : ¬ (Lens.inl : Lens P (P + Q)).IsVertical := by
  intro h
  obtain ⟨a, ha⟩ := h.bijective.surjective (Sum.inr q)
  cases ha

section Inference

variable {X : PFunctor.{u, v}} {Y : PFunctor.{w, z}} (l : Lens X Y)

example [l.IsCartesian] : ((Lens.id Y ∘ₗ l) ⊎ₗ l).IsCartesian := inferInstance
example [l.IsVertical] : ((Lens.id Y ∘ₗ l) ⊎ₗ l).IsVertical := inferInstance

example {I : Type u} {F : I → PFunctor.{w, v}} {G : I → PFunctor.{u, z}}
    (f : ∀ i, Lens (F i) (G i)) [∀ i, (f i).IsCartesian] :
    (Lens.sigmaMap f).IsCartesian := inferInstance

end Inference

/-- The inverse leg of an equivalence lies in both factorization classes. -/
example (e : P ≃ₗ Q) : e.invLens.IsVertical ∧ e.invLens.IsCartesian := by simp

end PFunctor

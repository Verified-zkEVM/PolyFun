/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Factorization

/-!
# The vertical–cartesian factorization

`simp` recovers a lens from its factorization, closes the canonical diagonal's triangles and puts
both legs of a lens equivalence in both classes. Inference finds the classes of the factorization
legs and of lens combinators at independent universes, and `inl` is cartesian but not vertical, so
the classes differ.
-/

@[expose] public section

universe u v w z u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace PFunctor

variable {P Q : PFunctor.{u, u}}

/-! The factorization at independent universes: `simp` recovers the lens, and inference finds each
leg's class. These examples fail if `factorCart_comp_factorVert` loses `@[simp]` or a leg's
instance is lost. -/

example {P : PFunctor.{u, v}} {Q : PFunctor.{w, z}} (l : Lens P Q) :
    Lens.factorCart l ∘ₗ Lens.factorVert l = l := by
  fail_if_success simp [-Lens.factorCart_comp_factorVert]
  simp

example {P : PFunctor.{u, v}} {Q : PFunctor.{w, z}} (l : Lens P Q) :
    (Lens.factorVert l).IsVertical :=
  inferInstance

example {P : PFunctor.{u, v}} {Q : PFunctor.{w, z}} (l : Lens P Q) :
    (Lens.factorCart l).IsCartesian :=
  inferInstance

section Orthogonality

variable {R S : PFunctor.{u, u}}

/-- The canonical diagonal triangles are simp-normal forms. -/
example (v : Lens P Q) (f : Lens P R) (c : Lens R S) (g : Lens Q S) (hv : v.IsVertical)
    (hc : c.IsCartesian) (comm : c ∘ₗ f = g ∘ₗ v) :
    Lens.verticalCartesianDiagonal v f c g hv hc comm ∘ₗ v = f ∧
      c ∘ₗ Lens.verticalCartesianDiagonal v f c g hv hc comm = g := by
  simp

end Orthogonality

/-- `inl : P ⇆ P + Q` is cartesian but not vertical when `Q` has a position, which shows that the
classes differ. These examples fail if `IsCartesian.inl` stops being an instance or verticality
admits a position map that is not surjective. -/
example {P : PFunctor.{u, v}} {Q : PFunctor.{w, v}} (q : Q.A) :
    (Lens.inl : Lens.{u, v, max u w, v} P (P + Q)).IsCartesian ∧
      ¬ (Lens.inl : Lens.{u, v, max u w, v} P (P + Q)).IsVertical := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h.bijective.surjective (Sum.inr q)
  cases ha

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

/-! The closure instances keep every polynomial's universes independent, apart from the direction
universe that a sum shares between its summands. These examples fail if a closure instance is lost
or ties two of these universes. -/

example {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₁}} {R : PFunctor.{u₃, v₃}}
    {W : PFunctor.{u₄, v₃}} (l₁ : Lens P R) (l₂ : Lens Q W) [l₁.IsVertical] [l₂.IsVertical] :
    (l₁ ⊎ₗ l₂).IsVertical :=
  inferInstance

example {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}
    {W : PFunctor.{u₄, v₄}} (l₁ : Lens P R) (l₂ : Lens Q W) [l₁.IsVertical] [l₂.IsVertical] :
    (l₁ ×ₗ l₂).IsVertical ∧ (l₁ ⊗ₗ l₂).IsVertical :=
  ⟨inferInstance, inferInstance⟩

example {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}
    {W : PFunctor.{u₄, v₄}} (l₁ : Lens P R) (l₂ : Lens Q W) [l₁.IsCartesian]
    [l₂.IsCartesian] :
    (l₁ ×ₗ l₂).IsCartesian ∧ (l₁ ⊗ₗ l₂).IsCartesian ∧ (l₁ ◃ₗ l₂).IsCartesian :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Inference

/-- Both legs of a lens equivalence lie in both classes by `simp`. These examples fail if the
`toLens` or `invLens` instances lose `@[simp]`. -/
example {P : PFunctor.{u, v}} {Q : PFunctor.{w, z}} (e : P ≃ₗ Q) :
    e.toLens.IsVertical ∧ e.toLens.IsCartesian := by
  fail_if_success simp [-Lens.Equiv.toLens_isVertical, -Lens.Equiv.toLens_isCartesian]
  simp

example (e : P ≃ₗ Q) : e.invLens.IsVertical ∧ e.invLens.IsCartesian := by simp

end PFunctor

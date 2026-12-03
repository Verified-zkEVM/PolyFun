/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Duoidal

/-!
# Examples for the duoidal structure relating `⊗` and `◃`

Checks for the ordering lens `p ⊗ q → p ◃ q`, for the four cases of Exercise 6.84 in which `⊗` and
`◃` coincide, for the duoidal interchange and its laws at pairwise distinct universes, and for one
computation of the interchange through an ordinary import.
-/

@[expose] public section

universe u pA₁ pB₁ pA₂ pB₂ qA₁ qB₁ qA₂ qB₂
  rA₁ rB₁ rA₂ rB₂ sA₁ sB₁ sA₂ sB₂

namespace PFunctor

/-! ## The ordering lens

Instance search finds that the ordering and interchange lenses are cartesian, and the ordering
lens's naturality and lax-monoidal law keep four universe pairs independent. These fail if an
instance stops resolving or a law ties two pairs; the third example is the control for the
instances. -/

example (p : PFunctor.{pA₁, pB₁}) (q : PFunctor.{qA₁, qB₁}) :
    (Lens.orderingLens p q).IsCartesian := inferInstance

example (p : PFunctor.{pA₁, pB₁}) (p' : PFunctor.{pA₂, pB₂})
    (q : PFunctor.{qA₁, qB₁}) (q' : PFunctor.{qA₂, qB₂}) :
    (Lens.duoidalLens p p' q q').IsCartesian := inferInstance

attribute [-instance] Lens.orderingLens_isCartesian Lens.duoidalLens_isCartesian in
example : True := by
  fail_if_success
    have : ∀ (p : PFunctor.{pA₁, pB₁}) (q : PFunctor.{qA₁, qB₁}),
      (Lens.orderingLens p q).IsCartesian := fun _ _ => inferInstance
  fail_if_success
    have : ∀ (p : PFunctor.{pA₁, pB₁}) (p' : PFunctor.{pA₂, pB₂})
        (q : PFunctor.{qA₁, qB₁}) (q' : PFunctor.{qA₂, qB₂}),
      (Lens.duoidalLens p p' q q').IsCartesian := fun _ _ _ _ => inferInstance
  trivial

example {p : PFunctor.{pA₁, pB₁}} {p' : PFunctor.{pA₂, pB₂}}
    {q : PFunctor.{qA₁, qB₁}} {q' : PFunctor.{qA₂, qB₂}} (f : Lens p p') (g : Lens q q') :
    Lens.orderingLens p' q' ∘ₗ (f ⊗ₗ g) = (f ◃ₗ g) ∘ₗ Lens.orderingLens p q :=
  Lens.orderingLens_natural f g

example (p : PFunctor.{pA₁, pB₁}) (p' : PFunctor.{pA₂, pB₂})
    (q : PFunctor.{qA₁, qB₁}) (q' : PFunctor.{qA₂, qB₂}) :
    Lens.duoidalLens p p' q q' ∘ₗ (Lens.orderingLens p p' ⊗ₗ Lens.orderingLens q q') =
      Lens.orderingLens (p ⊗ q) (p' ⊗ q') ∘ₗ
        (Lens.Equiv.tensorTensorTensorComm p p' q q').toLens :=
  Lens.orderingLens_duoidal p p' q q'

/-! ## Exercise 6.84 catalogue

These blocks instantiate each `⊗`/`◃` coincidence at concrete small polynomials, the check that
`PolyFun/PFunctor/Lens/Duoidal.lean` names this file for. They fail if an equivalence comes to need
a hypothesis that these polynomials do not meet. -/

/-- The `Ay ⊗ By ≅ Ay ◃ By` catalogue isomorphism on concrete small polynomials. -/
example : (linear.{0, 0} Bool ⊗ linear.{0, 0} (Fin 3)) ≃ₗ
    (linear.{0, 0} Bool ◃ linear.{0, 0} (Fin 3)) :=
  Lens.Equiv.linearTensorLinear Bool (Fin 3)

/-- The `y^A ⊗ y^B ≅ y^A ◃ y^B` catalogue isomorphism on concrete small polynomials. -/
example : (purePower.{0, 0} Bool ⊗ purePower.{0, 0} (Fin 3)) ≃ₗ
    (purePower.{0, 0} Bool ◃ purePower.{0, 0} (Fin 3)) :=
  Lens.Equiv.purePowerTensorPurePower Bool (Fin 3)

/-- The `By ⊗ p ≅ By ◃ p` catalogue isomorphism (linear factor on the left). -/
example : (linear.{0, 0} Bool ⊗ purePower.{0, 0} (Fin 3)) ≃ₗ
    (linear.{0, 0} Bool ◃ purePower.{0, 0} (Fin 3)) :=
  Lens.Equiv.linearTensor Bool (y^ (Fin 3))

/-- The `p ⊗ y^A ≅ p ◃ y^A` catalogue isomorphism (pure-power factor on the right). -/
example : (linear.{0, 0} Bool ⊗ purePower.{0, 0} (Fin 3)) ≃ₗ
    (linear.{0, 0} Bool ◃ purePower.{0, 0} (Fin 3)) :=
  Lens.Equiv.tensorPurePower (linear Bool) (Fin 3)

/-! ## Interchange laws at independent universes

The duoidal interchange, its naturality and its coherence laws are stated at pairwise distinct
universes, so each check fails if a law ties two universe pairs together. -/

/-- Naturality does not identify the universe pairs of any source or target
interface. -/
example {p₁ : PFunctor.{pA₁, pB₁}} {p₂ : PFunctor.{pA₂, pB₂}}
    {q₁ : PFunctor.{qA₁, qB₁}} {q₂ : PFunctor.{qA₂, qB₂}}
    {r₁ : PFunctor.{rA₁, rB₁}} {r₂ : PFunctor.{rA₂, rB₂}}
    {s₁ : PFunctor.{sA₁, sB₁}} {s₂ : PFunctor.{sA₂, sB₂}}
    (f₁ : Lens p₁ r₁) (f₂ : Lens p₂ r₂)
    (g₁ : Lens q₁ s₁) (g₂ : Lens q₂ s₂) :
    Lens.duoidalLens r₁ r₂ s₁ s₂ ∘ₗ ((f₁ ◃ₗ f₂) ⊗ₗ (g₁ ◃ₗ g₂)) =
      ((f₁ ⊗ₗ g₁) ◃ₗ (f₂ ⊗ₗ g₂)) ∘ₗ Lens.duoidalLens p₁ p₂ q₁ q₂ :=
  Lens.duoidalLens_natural f₁ f₂ g₁ g₂

/-- Tensor-unitor naturality leaves the source and target position and
direction universes independent. -/
example {p : PFunctor.{pA₁, pB₁}} {q : PFunctor.{qA₁, qB₁}}
    (f : Lens p q) :
    f ∘ₗ (Lens.Equiv.yTensor (P := p)).toLens =
      (Lens.Equiv.yTensor (P := q)).toLens ∘ₗ
        ((Lens.unitComparison : Lens y.{pA₁, pB₁} y.{qA₁, qB₁}) ⊗ₗ f) :=
  Lens.yTensor_natural f

example {p : PFunctor.{pA₁, pB₁}} {q : PFunctor.{qA₁, qB₁}}
    (f : Lens p q) :
    f ∘ₗ (Lens.Equiv.tensorY (P := p)).toLens =
      (Lens.Equiv.tensorY (P := q)).toLens ∘ₗ
        (f ⊗ₗ
          (Lens.unitComparison : Lens y.{pA₁, pB₁} y.{qA₁, qB₁})) :=
  Lens.tensorY_natural f

/-- Tensor-associator naturality leaves all six polynomial universe pairs
independent. -/
example
    {p₁ : PFunctor.{pA₁, pB₁}} {p₂ : PFunctor.{pA₂, pB₂}}
    {q₁ : PFunctor.{qA₁, qB₁}} {q₂ : PFunctor.{qA₂, qB₂}}
    {r₁ : PFunctor.{rA₁, rB₁}} {r₂ : PFunctor.{rA₂, rB₂}}
    (f : Lens p₁ p₂) (g : Lens q₁ q₂) (h : Lens r₁ r₂) :
    (f ⊗ₗ (g ⊗ₗ h)) ∘ₗ
        (Lens.Equiv.tensorAssoc (P := p₁) (Q := q₁) (R := r₁)).toLens =
      (Lens.Equiv.tensorAssoc (P := p₂) (Q := q₂) (R := r₂)).toLens ∘ₗ
        ((f ⊗ₗ g) ⊗ₗ h) :=
  Lens.tensorAssoc_natural f g h

example :
    Lens y.{max pA₁ qA₁ pB₁, max pB₁ qB₁}
      (y.{pA₁, pB₁} ◃ y.{qA₁, qB₁}) :=
  Lens.compUnitMap

/-- The shared unit satisfies its tensor-monoid and composition-comonoid
laws. -/
example :
    (Lens.tensorUnitMap :
        Lens (y.{pA₁, pB₁} ⊗ y.{pA₁, pB₁}) y.{pA₁, pB₁}) ∘ₗ
      ((Lens.unitComparison : Lens y.{pA₁, pB₁} y.{pA₁, pB₁}) ⊗ₗ
        Lens.id y.{pA₁, pB₁}) =
      Lens.Equiv.yTensor.toLens :=
  Lens.tensorUnitMap_one_mul

example :
    (Lens.tensorUnitMap :
        Lens (y.{pA₁, pB₁} ⊗ y.{pA₁, pB₁}) y.{pA₁, pB₁}) ∘ₗ
      (Lens.id y.{pA₁, pB₁} ⊗ₗ
        (Lens.unitComparison : Lens y.{pA₁, pB₁} y.{pA₁, pB₁})) =
      Lens.Equiv.tensorY.toLens :=
  Lens.tensorUnitMap_mul_one

example :
    (Lens.tensorUnitMap :
        Lens (y.{pA₁, pB₁} ⊗ y.{pA₁, pB₁}) y.{pA₁, pB₁}) ∘ₗ
        ((Lens.tensorUnitMap :
          Lens (y.{pA₁, pB₁} ⊗ y.{pA₁, pB₁}) y.{pA₁, pB₁}) ⊗ₗ
          Lens.id y.{pA₁, pB₁}) =
      (Lens.tensorUnitMap :
        Lens (y.{pA₁, pB₁} ⊗ y.{pA₁, pB₁}) y.{pA₁, pB₁}) ∘ₗ
        (Lens.id y.{pA₁, pB₁} ⊗ₗ (Lens.tensorUnitMap :
          Lens (y.{pA₁, pB₁} ⊗ y.{pA₁, pB₁}) y.{pA₁, pB₁})) ∘ₗ
        Lens.Equiv.tensorAssoc.toLens :=
  Lens.tensorUnitMap_mul_assoc

example :
    (Lens.Equiv.yComp (P := y.{pA₁, pB₁})).toLens ∘ₗ
        ((Lens.unitComparison : Lens y.{pA₁, pB₁} y.{pA₁, pB₁}) ◃ₗ
          Lens.id y.{pA₁, pB₁}) ∘ₗ
        (Lens.compUnitMap ∘ₗ
          (Lens.unitComparison :
            Lens y.{pA₁, pB₁} y.{max pA₁ pB₁, pB₁})) =
      Lens.id y.{pA₁, pB₁} :=
  Lens.compUnitMap_counit_comul

example :
    (Lens.Equiv.compY (P := y.{pA₁, pB₁})).toLens ∘ₗ
        (Lens.id y.{pA₁, pB₁} ◃ₗ
          (Lens.unitComparison : Lens y.{pA₁, pB₁} y.{pA₁, pB₁})) ∘ₗ
        (Lens.compUnitMap ∘ₗ
          (Lens.unitComparison :
            Lens y.{pA₁, pB₁} y.{max pA₁ pB₁, pB₁})) =
      Lens.id y.{pA₁, pB₁} :=
  Lens.compUnitMap_comul_counit

example :
    (Lens.Equiv.compAssoc (P := y.{pA₁, pB₁})
      (Q := y.{pA₁, pB₁}) (R := y.{pA₁, pB₁})).toLens ∘ₗ
        ((Lens.compUnitMap ∘ₗ
          (Lens.unitComparison :
            Lens y.{pA₁, pB₁} y.{max pA₁ pB₁, pB₁})) ◃ₗ
          Lens.id y.{pA₁, pB₁}) ∘ₗ
        (Lens.compUnitMap ∘ₗ
          (Lens.unitComparison :
            Lens y.{pA₁, pB₁} y.{max pA₁ pB₁, pB₁})) =
      (Lens.id y.{pA₁, pB₁} ◃ₗ
        (Lens.compUnitMap ∘ₗ
          (Lens.unitComparison :
            Lens y.{pA₁, pB₁} y.{max pA₁ pB₁, pB₁}))) ∘ₗ
        (Lens.compUnitMap ∘ₗ
          (Lens.unitComparison :
            Lens y.{pA₁, pB₁} y.{max pA₁ pB₁, pB₁})) :=
  Lens.compUnitMap_comul_assoc

/-- The internal interchange unit laws preserve independent universe pairs. -/
example (p : PFunctor.{pA₁, pB₁}) (q : PFunctor.{qA₁, qB₁}) :
    Lens.Equiv.yComp.toLens ∘ₗ
        (Lens.tensorUnitMap ◃ₗ Lens.id (p ⊗ q)) ∘ₗ
        Lens.duoidalLens y p y q =
      (Lens.Equiv.yComp.toLens ⊗ₗ Lens.Equiv.yComp.toLens) :=
  Lens.duoidalLens_comp_unit_left p q

example (p : PFunctor.{pA₁, pB₁}) (q : PFunctor.{qA₁, qB₁}) :
    Lens.Equiv.compY.toLens ∘ₗ
        (Lens.id (p ⊗ q) ◃ₗ Lens.tensorUnitMap) ∘ₗ
        Lens.duoidalLens p y q y =
      (Lens.Equiv.compY.toLens ⊗ₗ Lens.Equiv.compY.toLens) :=
  Lens.duoidalLens_comp_unit_right p q

/-- Three-interchange associativity keeps all six polynomial universe pairs
independent. -/
example (p₁ : PFunctor.{pA₁, pB₁}) (p₂ : PFunctor.{pA₂, pB₂})
    (p₃ : PFunctor.{qA₁, qB₁}) (q₁ : PFunctor.{qA₂, qB₂})
    (q₂ : PFunctor.{rA₁, rB₁}) (q₃ : PFunctor.{rA₂, rB₂}) :
    (Lens.id (p₁ ⊗ q₁) ◃ₗ Lens.duoidalLens p₂ p₃ q₂ q₃) ∘ₗ
        Lens.duoidalLens p₁ (p₂ ◃ p₃) q₁ (q₂ ◃ q₃) ∘ₗ
        (Lens.Equiv.compAssoc.toLens ⊗ₗ Lens.Equiv.compAssoc.toLens) =
      Lens.Equiv.compAssoc.toLens ∘ₗ
        (Lens.duoidalLens p₁ p₂ q₁ q₂ ◃ₗ
          Lens.id (p₃ ⊗ q₃)) ∘ₗ
        Lens.duoidalLens (p₁ ◃ p₂) p₃ (q₁ ◃ q₂) q₃ :=
  Lens.duoidalLens_comp_assoc p₁ p₂ p₃ q₁ q₂ q₃

/-- External tensor associativity also retains six independent universe
pairs. -/
example (p₁ : PFunctor.{pA₁, pB₁}) (p₂ : PFunctor.{pA₂, pB₂})
    (q₁ : PFunctor.{qA₁, qB₁}) (q₂ : PFunctor.{qA₂, qB₂})
    (r₁ : PFunctor.{rA₁, rB₁}) (r₂ : PFunctor.{rA₂, rB₂}) :
    Lens.duoidalLens p₁ p₂ (q₁ ⊗ r₁) (q₂ ⊗ r₂) ∘ₗ
        (Lens.id (p₁ ◃ p₂) ⊗ₗ Lens.duoidalLens q₁ q₂ r₁ r₂) ∘ₗ
        Lens.Equiv.tensorAssoc.toLens =
      (Lens.Equiv.tensorAssoc.toLens ◃ₗ
        Lens.Equiv.tensorAssoc.toLens) ∘ₗ
        Lens.duoidalLens (p₁ ⊗ q₁) (p₂ ⊗ q₂) r₁ r₂ ∘ₗ
        (Lens.duoidalLens p₁ p₂ q₁ q₂ ⊗ₗ
          Lens.id (r₁ ◃ r₂)) :=
  Lens.duoidalLens_tensor_assoc p₁ p₂ q₁ q₂ r₁ r₂

/-- The external tensor-unit laws preserve independent universe pairs. -/
example (p : PFunctor.{pA₁, pB₁}) (q : PFunctor.{qA₁, qB₁}) :
    (Lens.Equiv.yTensor.toLens ◃ₗ Lens.Equiv.yTensor.toLens) ∘ₗ
        Lens.duoidalLens y y p q ∘ₗ
        (Lens.compUnitMap ⊗ₗ Lens.id (p ◃ q)) =
      Lens.Equiv.yTensor.toLens :=
  Lens.duoidalLens_tensor_unit_left p q

example (p : PFunctor.{pA₁, pB₁}) (q : PFunctor.{qA₁, qB₁}) :
    (Lens.Equiv.tensorY.toLens ◃ₗ Lens.Equiv.tensorY.toLens) ∘ₗ
        Lens.duoidalLens p q y y ∘ₗ
        (Lens.id (p ◃ q) ⊗ₗ Lens.compUnitMap) =
      Lens.Equiv.tensorY.toLens :=
  Lens.duoidalLens_tensor_unit_right p q

/-! ## Computation through an ordinary import

This check fails if `PFunctor.Lens.duoidalLens` stops computing for a module that imports it. -/

/-- The backward map computes on concrete directions through an ordinary import.
The four direction types are distinct, so they fix its value. -/
example :
    (Lens.duoidalLens
      (purePower.{0, 0} Bool) (purePower.{0, 0} (Fin 3))
      (purePower.{0, 0} String) (purePower.{0, 0} Nat)).toFunB
        (⟨PUnit.unit, fun _ => PUnit.unit⟩,
          ⟨PUnit.unit, fun _ => PUnit.unit⟩)
        ⟨(true, "right"), ((2 : Fin 3), (7 : Nat))⟩ =
      (⟨true, (2 : Fin 3)⟩, ⟨"right", (7 : Nat)⟩) :=
  rfl

end PFunctor

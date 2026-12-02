/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Cartesian

/-!
# Interchange maps relating tensor and composition

The category `Poly` carries two monoidal products that are both relevant to
interaction: the tensor (Dirichlet) product `⊗`, whose positions are pairs and
whose directions are pairs, and the substitution product `◃`, whose positions
package a first move together with a continuation. Niu–Spivak, *Polynomial
Functors: A Mathematical Theory of Interaction* §6.3.4–6.3.5 show that these two
products are **duoidal**: they share the unit `y` and there is a canonical
family of interchange lenses that make `(Poly, ⊗, ◃)` a duoidal category.

This file records the concrete ordering and interchange lenses underlying the
duoidal structure, together with their naturality, cartesianness, and the
concrete middle-four and unit coherence laws.

* `orderingLens` (Example 6.85) is the canonical lens `p ⊗ q → p ◃ q` that
  *orders* a pair of simultaneous moves into a sequence: it keeps the position
  of `p` first and makes the `q`-position constant. Its backward map is a
  bijection on every fiber (`orderingLens_isCartesian`). At a constant continuation,
  the backward map converts a dependent pair to the corresponding pair of directions.

* The `Equiv`s in `PFunctor.Lens.Equiv` (Exercise 6.84) collect the special
  cases where `orderingLens` is invertible. A linear left factor has one direction per
  position. A pure-power right factor has one position. In either case, a continuation
  is determined by the position of the right factor.

  - `linearTensorLinear` : `Ay ⊗ By ≅ Ay ◃ By`;
  - `purePowerTensorPurePower` : `y^A ⊗ y^B ≅ y^A ◃ y^B`;
  - `linearTensor` : `By ⊗ p ≅ By ◃ p` (linear factor on the left);
  - `tensorPurePower` : `p ⊗ y^A ≅ p ◃ y^A` (pure-power factor on the right).

  The book's `Ay ⊗ By ≅ Ay ◃ By` uses `Ay = linear A`. For a constant left
  factor, `C B ⊗ p` has positions `B × p.A` and `C B ◃ p` has positions `B`.
  Both are constant polynomials because every direction would require a direction of `C B`.
  The ordering lens then projects onto `B`. If `B` is inhabited, this projection is
  bijective exactly when `p.A` is a singleton.

* `duoidalLens` (Equation 6.86) is the interchange lens
  `(p ◃ p') ⊗ (q ◃ q') → (p ⊗ q) ◃ (p' ⊗ q')`. Read operationally, it runs the
  two-phase protocols `p ◃ p'` and `q ◃ q'` side by side and reshuffles them so
  that the two first phases `p` and `q` run in parallel, followed by the two
  second phases `p'` and `q'` in parallel.

## Main definitions

* `PFunctor.Lens.orderingLens`: the ordering lens `p ⊗ q ⇆ p ◃ q`.
* `PFunctor.Lens.duoidalLens`: the interchange lens
  `(p ◃ p') ⊗ (q ◃ q') ⇆ (p ⊗ q) ◃ (p' ⊗ q')`.
* `PFunctor.Lens.tensorUnitMap`, `PFunctor.Lens.compUnitMap`: the comparisons between the
  units `y` at different universes.
* `PFunctor.Lens.Equiv.tensorTensorTensorComm`: the middle-four permutation of `⊗`.
* `PFunctor.Lens.Equiv.linearTensorLinear`, `PFunctor.Lens.Equiv.purePowerTensorPurePower`,
  `PFunctor.Lens.Equiv.linearTensor`, `PFunctor.Lens.Equiv.tensorPurePower`: the cases of
  Exercise 6.84 in which `⊗` and `◃` coincide.

## Main statements

* `PFunctor.Lens.orderingLens_natural`, `PFunctor.Lens.duoidalLens_natural`: naturality of the
  two lenses.
* `PFunctor.Lens.orderingLens_duoidal`: the ordering lens preserves the binary multiplication,
  up to the middle-four permutation.
* `PFunctor.Lens.duoidalLens_comp_assoc`, `PFunctor.Lens.duoidalLens_tensor_assoc`: the two
  interchange-associativity laws.

The internal and external interchange-unit laws and the unit-object laws are also proved here.

## Implementation notes

The file defines no abstract duoidal-category class. It states the canonical lenses and their
equations directly.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u v uA uB uA₁ uB₁ uA₂ uB₂ uA₃ uB₃ uA₄ uB₄
  uA₅ uB₅ uA₆ uB₆ uA₇ uB₇ uA₈ uB₈

namespace PFunctor
namespace Lens

/-! ## The ordering lens `p ⊗ q → p ◃ q` -/

/-- The **ordering lens** `p ⊗ q → p ◃ q` (Niu–Spivak Example 6.85).

On positions it turns a pair of simultaneous moves `(a, b) : p.A × q.A` into a
sequential position `⟨a, fun _ => b⟩ : p ◃ q`, where the continuation is the
constant map returning `b`. On directions, a `p ◃ q`-direction over
`⟨a, fun _ => b⟩` is a dependent pair `⟨u, v⟩` with `u : p.B a` and `v : q.B b`,
which maps back to the tensor-direction `(u, v) : p.B a × q.B b`. -/
def orderingLens (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) :
    Lens (p ⊗ q) (p ◃ q) :=
  (fun (a, b) => ⟨a, fun _ => b⟩) ⇆ fun _ ⟨u, v⟩ => (u, v)

/-- The ordering lens is cartesian: on every fiber the backward map
`⟨u, v⟩ ↦ (u, v)` is the bijection between the (constant-family) dependent pair
`Σ _ : p.B a, q.B b` and the plain product `p.B a × q.B b`. In duoidal terms,
`⊗` and `◃` carry the *same* directions; they differ only in how positions are
packaged. -/
instance orderingLens_isCartesian (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) :
    (orderingLens p q).IsCartesian where
  bijective _ := Function.bijective_iff_has_inverse.mpr
      ⟨fun uv => ⟨uv.1, uv.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Naturality of the ordering lens in both polynomial arguments. -/
@[simp]
theorem orderingLens_natural {p : PFunctor.{uA₁, uB₁}} {p' : PFunctor.{uA₂, uB₂}}
    {q : PFunctor.{uA₃, uB₃}} {q' : PFunctor.{uA₄, uB₄}} (f : Lens p p') (g : Lens q q') :
    orderingLens p' q' ∘ₗ (f ⊗ₗ g) = (f ◃ₗ g) ∘ₗ orderingLens p q := rfl

/-! ## The duoidal interchange lens

The interchange lens `(p ◃ p') ⊗ (q ◃ q') → (p ⊗ q) ◃ (p' ⊗ q')` runs two
two-phase protocols in parallel and regroups their phases. -/

/-- The **duoidal interchange lens** (Niu–Spivak Equation 6.86)

`(p ◃ p') ⊗ (q ◃ q') → (p ⊗ q) ◃ (p' ⊗ q')`.

A source position is a pair `(⟨a, f⟩, ⟨c, g⟩)`: two first moves `a : p.A`,
`c : q.A` with continuations `f : p.B a → p'.A`, `g : q.B c → q'.A`. It maps to
the sequential position `⟨(a, c), fun (u, w) => (f u, g w)⟩`: the two first
phases run in parallel as a single `p ⊗ q` move `(a, c)`, and the joint
continuation feeds each side's direction to its own continuation, producing a
`p' ⊗ q'` position.

On directions, a target direction over that position is
`⟨(u, w), (x, y)⟩` with `u : p.B a`, `w : q.B c`, `x : p'.B (f u)`,
`y : q'.B (g w)`; it maps back to the tensor of two composite directions
`(⟨u, x⟩, ⟨w, y⟩)`.

Its naturality, cartesianness, middle-four compatibility, unit coherence and both
interchange-associativity laws are proved below. -/
def duoidalLens (p : PFunctor.{uA₁, uB₁}) (p' : PFunctor.{uA₂, uB₂})
    (q : PFunctor.{uA₃, uB₃}) (q' : PFunctor.{uA₄, uB₄}) :
    Lens ((p ◃ p') ⊗ (q ◃ q')) ((p ⊗ q) ◃ (p' ⊗ q')) :=
  (fun pos => ⟨(pos.1.1, pos.2.1), fun uw => (pos.1.2 uw.1, pos.2.2 uw.2)⟩) ⇆
    (fun _pos dir => (⟨dir.1.1, dir.2.1⟩, ⟨dir.1.2, dir.2.2⟩))

/-- The interchange lens is cartesian: its backward map is the middle-four
permutation on direction pairs. -/
instance duoidalLens_isCartesian (p : PFunctor.{uA₁, uB₁}) (p' : PFunctor.{uA₂, uB₂})
    (q : PFunctor.{uA₃, uB₃}) (q' : PFunctor.{uA₄, uB₄}) :
    (duoidalLens p p' q q').IsCartesian where
  bijective _ := Function.bijective_iff_has_inverse.mpr
      ⟨fun dir => ⟨(dir.1.1, dir.2.1), (dir.1.2, dir.2.2)⟩,
        fun _ => rfl, fun _ => rfl⟩

/-- Full four-variable naturality of duoidal interchange. -/
@[simp]
theorem duoidalLens_natural {p₁ : PFunctor.{uA₁, uB₁}} {p₂ : PFunctor.{uA₂, uB₂}}
    {q₁ : PFunctor.{uA₃, uB₃}} {q₂ : PFunctor.{uA₄, uB₄}}
    {r₁ : PFunctor.{uA₅, uB₅}} {r₂ : PFunctor.{uA₆, uB₆}}
    {s₁ : PFunctor.{uA₇, uB₇}} {s₂ : PFunctor.{uA₈, uB₈}}
    (f₁ : Lens p₁ r₁) (f₂ : Lens p₂ r₂) (g₁ : Lens q₁ s₁) (g₂ : Lens q₂ s₂) :
    duoidalLens r₁ r₂ s₁ s₂ ∘ₗ ((f₁ ◃ₗ f₂) ⊗ₗ (g₁ ◃ₗ g₂)) =
      ((f₁ ⊗ₗ g₁) ◃ₗ (f₂ ⊗ₗ g₂)) ∘ₗ duoidalLens p₁ p₂ q₁ q₂ := rfl

/-! ## Unit and associativity coherence -/

/-- The canonical comparison from the tensor of two possibly differently
instantiated composition units to the unit at their componentwise maximum
universes.  Unlike `Equiv.tensorY`, this lens does not require the two copies
of `y` to use the same universe pair. -/
def tensorUnitMap :
    Lens (y.{uA₁, uB₁} ⊗ y.{uA₂, uB₂})
      y.{max uA₁ uA₂, max uB₁ uB₂} :=
  (fun _ => PUnit.unit) ⇆ (fun _ _ => (PUnit.unit, PUnit.unit))

/-- The canonical comparison from the composition unit at the target
universe pair into a composite of two independently instantiated units. -/
def compUnitMap :
    Lens y.{max uA₁ uA₂ uB₁, max uB₁ uB₂}
      (y.{uA₁, uB₁} ◃ y.{uA₂, uB₂}) :=
  (fun _ => ⟨PUnit.unit, fun _ => PUnit.unit⟩) ⇆
    (fun _ _ => PUnit.unit)

/-! ### The shared unit object -/

/-- Left unitality of the tensor-unit multiplication. -/
theorem tensorUnitMap_one_mul :
    (tensorUnitMap :
        Lens (y.{uA, uB} ⊗ y.{uA, uB}) y.{uA, uB}) ∘ₗ
      ((unitComparison : Lens y.{uA, uB} y.{uA, uB}) ⊗ₗ
        Lens.id y.{uA, uB}) =
      Equiv.yTensor.toLens := rfl

/-- Right unitality of the tensor-unit multiplication. -/
theorem tensorUnitMap_mul_one :
    (tensorUnitMap :
        Lens (y.{uA, uB} ⊗ y.{uA, uB}) y.{uA, uB}) ∘ₗ
      (Lens.id y.{uA, uB} ⊗ₗ
        (unitComparison : Lens y.{uA, uB} y.{uA, uB})) =
      Equiv.tensorY.toLens := rfl

/-- Associativity of the tensor-unit multiplication. -/
theorem tensorUnitMap_mul_assoc :
    (tensorUnitMap :
        Lens (y.{uA, uB} ⊗ y.{uA, uB}) y.{uA, uB}) ∘ₗ
        ((tensorUnitMap :
          Lens (y.{uA, uB} ⊗ y.{uA, uB}) y.{uA, uB}) ⊗ₗ
          Lens.id y.{uA, uB}) =
      (tensorUnitMap :
        Lens (y.{uA, uB} ⊗ y.{uA, uB}) y.{uA, uB}) ∘ₗ
        (Lens.id y.{uA, uB} ⊗ₗ (tensorUnitMap :
          Lens (y.{uA, uB} ⊗ y.{uA, uB}) y.{uA, uB})) ∘ₗ
        Equiv.tensorAssoc.toLens := rfl

/-- Left counitality of the composition-unit comultiplication. -/
theorem compUnitMap_counit_comul :
    (Equiv.yComp (P := y.{uA, uB})).toLens ∘ₗ
        ((unitComparison : Lens y.{uA, uB} y.{uA, uB}) ◃ₗ
          Lens.id y.{uA, uB}) ∘ₗ
        (compUnitMap ∘ₗ
          (unitComparison :
            Lens y.{uA, uB} y.{max uA uB, uB})) =
      Lens.id y.{uA, uB} := rfl

/-- Right counitality of the composition-unit comultiplication. -/
theorem compUnitMap_comul_counit :
    (Equiv.compY (P := y.{uA, uB})).toLens ∘ₗ
        (Lens.id y.{uA, uB} ◃ₗ
          (unitComparison : Lens y.{uA, uB} y.{uA, uB})) ∘ₗ
        (compUnitMap ∘ₗ
          (unitComparison :
            Lens y.{uA, uB} y.{max uA uB, uB})) =
      Lens.id y.{uA, uB} := rfl

/-- Coassociativity of the composition-unit comultiplication. -/
theorem compUnitMap_comul_assoc :
    (Equiv.compAssoc (P := y.{uA, uB})
      (Q := y.{uA, uB}) (R := y.{uA, uB})).toLens ∘ₗ
        ((compUnitMap ∘ₗ
          (unitComparison :
            Lens y.{uA, uB} y.{max uA uB, uB})) ◃ₗ
          Lens.id y.{uA, uB}) ∘ₗ
        (compUnitMap ∘ₗ
          (unitComparison :
            Lens y.{uA, uB} y.{max uA uB, uB})) =
      (Lens.id y.{uA, uB} ◃ₗ
        (compUnitMap ∘ₗ
          (unitComparison :
            Lens y.{uA, uB} y.{max uA uB, uB}))) ∘ₗ
        (compUnitMap ∘ₗ
          (unitComparison :
            Lens y.{uA, uB} y.{max uA uB, uB})) := rfl

/-- Left-composition-unit coherence for duoidal interchange. Interchanging a pair of
left-unital composites and then combining their two unit components agrees
with applying the two composition left unitors in parallel. -/
theorem duoidalLens_comp_unit_left (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) :
    Equiv.yComp.toLens ∘ₗ
        (tensorUnitMap ◃ₗ Lens.id (p ⊗ q)) ∘ₗ
        duoidalLens y p y q =
      (Equiv.yComp.toLens ⊗ₗ Equiv.yComp.toLens) := rfl

/-- Right-composition-unit coherence for duoidal interchange. Interchanging a pair of
right-unital composites and then combining their two unit components agrees
with applying the two composition right unitors in parallel. -/
theorem duoidalLens_comp_unit_right (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) :
    Equiv.compY.toLens ∘ₗ
        (Lens.id (p ⊗ q) ◃ₗ tensorUnitMap) ∘ₗ
        duoidalLens p y q y =
      (Equiv.compY.toLens ⊗ₗ Equiv.compY.toLens) := rfl

/-- Composition-associativity coherence for three interchanges. Regrouping each of two
three-phase composites before interchanging gives the same ordered three
parallel phases as interchanging the outer grouping first. -/
theorem duoidalLens_comp_assoc (p₁ : PFunctor.{uA₁, uB₁}) (p₂ : PFunctor.{uA₂, uB₂})
    (p₃ : PFunctor.{uA₃, uB₃}) (q₁ : PFunctor.{uA₄, uB₄}) (q₂ : PFunctor.{uA₅, uB₅})
    (q₃ : PFunctor.{uA₆, uB₆}) :
    (Lens.id (p₁ ⊗ q₁) ◃ₗ duoidalLens p₂ p₃ q₂ q₃) ∘ₗ
        duoidalLens p₁ (p₂ ◃ p₃) q₁ (q₂ ◃ q₃) ∘ₗ
        (Equiv.compAssoc.toLens ⊗ₗ Equiv.compAssoc.toLens) =
      Equiv.compAssoc.toLens ∘ₗ
        (duoidalLens p₁ p₂ q₁ q₂ ◃ₗ
          Lens.id (p₃ ⊗ q₃)) ∘ₗ
        duoidalLens (p₁ ◃ p₂) p₃ (q₁ ◃ q₂) q₃ := rfl

/-- Tensor-associativity coherence for three interchanges. Interchanging the
left pair of three parallel composites first agrees with interchanging the
right pair first, after applying the tensor associators. -/
theorem duoidalLens_tensor_assoc (p₁ : PFunctor.{uA₁, uB₁}) (p₂ : PFunctor.{uA₂, uB₂})
    (q₁ : PFunctor.{uA₃, uB₃}) (q₂ : PFunctor.{uA₄, uB₄}) (r₁ : PFunctor.{uA₅, uB₅})
    (r₂ : PFunctor.{uA₆, uB₆}) :
    duoidalLens p₁ p₂ (q₁ ⊗ r₁) (q₂ ⊗ r₂) ∘ₗ
        (Lens.id (p₁ ◃ p₂) ⊗ₗ duoidalLens q₁ q₂ r₁ r₂) ∘ₗ
        Equiv.tensorAssoc.toLens =
      (Equiv.tensorAssoc.toLens ◃ₗ Equiv.tensorAssoc.toLens) ∘ₗ
        duoidalLens (p₁ ⊗ q₁) (p₂ ⊗ q₂) r₁ r₂ ∘ₗ
        (duoidalLens p₁ p₂ q₁ q₂ ⊗ₗ Lens.id (r₁ ◃ r₂)) := rfl

/-- Left-tensor-unit coherence for duoidal interchange. -/
theorem duoidalLens_tensor_unit_left (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) :
    (Equiv.yTensor.toLens ◃ₗ Equiv.yTensor.toLens) ∘ₗ
        duoidalLens y y p q ∘ₗ
        (compUnitMap ⊗ₗ Lens.id (p ◃ q)) =
      Equiv.yTensor.toLens := rfl

/-- Right-tensor-unit coherence for duoidal interchange. -/
theorem duoidalLens_tensor_unit_right (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) :
    (Equiv.tensorY.toLens ◃ₗ Equiv.tensorY.toLens) ∘ₗ
        duoidalLens p q y y ∘ₗ
        (Lens.id (p ◃ q) ⊗ₗ compUnitMap) =
      Equiv.tensorY.toLens := rfl

/-- The canonical middle-four tensor permutation
`(p ⊗ p') ⊗ (q ⊗ q') ≅ (p ⊗ q) ⊗ (p' ⊗ q')`.

This is the structural reordering required to state the lax-monoidal law for
`orderingLens` without silently identifying differently ordered products. -/
def Equiv.tensorTensorTensorComm (p : PFunctor.{uA₁, uB₁}) (p' : PFunctor.{uA₂, uB₂})
    (q : PFunctor.{uA₃, uB₃}) (q' : PFunctor.{uA₄, uB₄}) :
    ((p ⊗ p') ⊗ (q ⊗ q')) ≃ₗ ((p ⊗ q) ⊗ (p' ⊗ q')) where
  toLens := (fun ((a, b), (c, d)) => ((a, c), (b, d))) ⇆
    (fun _ ((a, b), (c, d)) => ((a, c), (b, d)))
  invLens := (fun ((a, b), (c, d)) => ((a, c), (b, d))) ⇆
    (fun _ ((a, b), (c, d)) => ((a, c), (b, d)))
  left_inv := rfl
  right_inv := rfl

/-- `orderingLens : (⊗) ⇒ (◃)` preserves the binary multiplication:
ordering each pair and then interchanging phases agrees with first applying the
middle-four permutation and then ordering the regrouped tensor products. -/
@[simp]
theorem orderingLens_duoidal
    (p : PFunctor.{uA₁, uB₁}) (p' : PFunctor.{uA₂, uB₂})
    (q : PFunctor.{uA₃, uB₃}) (q' : PFunctor.{uA₄, uB₄}) :
    duoidalLens p p' q q' ∘ₗ (orderingLens p p' ⊗ₗ orderingLens q q') =
      orderingLens (p ⊗ q) (p' ⊗ q') ∘ₗ
        (Equiv.tensorTensorTensorComm p p' q q').toLens := rfl

/-- Right-unit compatibility of `orderingLens`. -/
@[simp] theorem orderingLens_unit_right (p : PFunctor.{uA₁, uB₁}) :
    Equiv.compY.toLens ∘ₗ orderingLens p y = Equiv.tensorY.toLens := rfl

/-- Left-unit compatibility of `orderingLens`. -/
@[simp] theorem orderingLens_unit_left (p : PFunctor.{uA₁, uB₁}) :
    Equiv.yComp.toLens ∘ₗ orderingLens y p = Equiv.yTensor.toLens := rfl

/-! ## Catalogue of `⊗`/`◃` coincidences (Exercise 6.84)

These examples give inverses to `orderingLens` when the left factor has one direction
per position or the right factor has one position. In either case a continuation
is determined by the position of the right factor.

These equivalences formalize Exercise 6.84. `PolyFunTest/PFunctor/Lens/Duoidal.lean` tests
them. The main constructions of this file are `orderingLens` and `duoidalLens` above. -/

namespace Equiv

/-- `Ay ⊗ By ≅ Ay ◃ By` (Niu–Spivak Exercise 6.84).

Both sides are `(A × B) y`: a pair of linear moves is the same data as a linear
move followed by a linear move, since each linear factor has a unique
direction. The forward lens is `orderingLens (linear A) (linear B)`. -/
def linearTensorLinear (A : Type u) (B : Type u) :
    (linear.{u, u} A ⊗ linear.{u, u} B) ≃ₗ (linear.{u, u} A ◃ linear.{u, u} B) where
  toLens := orderingLens (linear A) (linear B)
  invLens := (fun ⟨a, f⟩ => (a, f PUnit.unit)) ⇆ fun _ (u, w) => ⟨u, w⟩
  left_inv := rfl
  right_inv := rfl

/-- `y^A ⊗ y^B ≅ y^A ◃ y^B` (Niu–Spivak Exercise 6.84).

Both sides are `y^(A × B)`: a pair of directions `A × B` is the same as an
`A`-direction followed by a `B`-direction, since each pure-power factor has a
unique position. The forward lens is `orderingLens (y^ A) (y^ B)`. -/
def purePowerTensorPurePower (A : Type u) (B : Type u) :
    (purePower.{u, u} A ⊗ purePower.{u, u} B) ≃ₗ
      (purePower.{u, u} A ◃ purePower.{u, u} B) where
  toLens := orderingLens (y^ A) (y^ B)
  invLens := (fun uf => (uf.1, PUnit.unit)) ⇆ fun _ (x, y) => ⟨x, y⟩
  left_inv := rfl
  right_inv := rfl

/-- `By ⊗ p ≅ By ◃ p` (Niu–Spivak Exercise 6.84), with the *linear* factor `By`
on the left.

The linear factor `By = linear B` has a unique direction, so pairing a
`B`-labelled move with a `p`-move is the same as taking the `B`-labelled move
first and then continuing with `p`. The forward lens is
`orderingLens (linear B) p`. -/
def linearTensor (B : Type u) (p : PFunctor.{u, u}) :
    (linear.{u, u} B ⊗ p) ≃ₗ (linear.{u, u} B ◃ p) where
  toLens := orderingLens (linear B) p
  invLens := (fun ⟨b, f⟩ => (b, f PUnit.unit)) ⇆ fun _ (u, d) => ⟨u, d⟩
  left_inv := rfl
  right_inv := rfl

/-- `p ⊗ y^A ≅ p ◃ y^A` (Niu–Spivak Exercise 6.84), with the *pure-power* factor
`y^A` on the right.

The pure-power factor `y^A = y^ A` has a unique position, so a `p`-move
paired with an `A`-direction is the same as a `p`-move followed by an
`A`-direction. The forward lens is `orderingLens p (y^ A)`. -/
def tensorPurePower (p : PFunctor.{u, u}) (A : Type u) :
    (p ⊗ purePower.{u, u} A) ≃ₗ (p ◃ purePower.{u, u} A) where
  toLens := orderingLens p (y^ A)
  invLens := (fun pf => (pf.1, PUnit.unit)) ⇆ fun _ (x, y) => ⟨x, y⟩
  left_inv := rfl
  right_inv := rfl

end Equiv

end Lens
end PFunctor

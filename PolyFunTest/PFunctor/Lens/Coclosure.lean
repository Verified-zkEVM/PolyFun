/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.PFunctor.Lens.Coclosure

/-!
# The left coclosure of the composition product

Regression tests for `PFunctor.coclosure`, `Lens.fromCoclosureEquiv`, `Lens.coclosureMap`,
`Lens.fromSliceCoclosureEquiv` and `Lens.sigmaFromSliceCoclosureEquiv`: values computed on closed
lenses, the four boundary cases of the coclosure, and the equivalence across universes.
-/

@[expose] public section

namespace PolyFunTest.PFunctor.Lens.Coclosure

open _root_.PFunctor

universe u v w₁ w₂

/-! ## Computed values

`fromCoclosureEquiv`, its inverse and `coclosureMap` evaluate on closed lenses by `decide`, one
check per definition. The library proves its laws by `rfl` on open terms, so these fail where the
library does not. They fail when a definition stops computing for `decide` (it is made irreducible
and its laws are reproved by unfolding it), or when it reads the wrong component of a lens. -/

/-- Two positions, each with Boolean directions. -/
abbrev twoBool : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

/-- A lens `y^Bool ⇆ y^Bool ◃ twoBool`: the `r`-direction `c` picks the `q`-position `c`, and the
pair `⟨c, b⟩` pulls back to `xor c b`. -/
def φ : Lens (purePower Bool) (purePower Bool ◃ twoBool) :=
  (fun _ => ⟨PUnit.unit, fun c => c⟩) ⇆ fun _ d => xor d.1 d.2

example : ((Lens.fromCoclosureEquiv.symm φ).toFunB PUnit.unit true).1 = true ∧
    ((Lens.fromCoclosureEquiv.symm φ).toFunB PUnit.unit true).2 false = true := by
  decide

/-- A lens `coclosure twoBool y^Bool ⇆ y^Bool`: the direction `c` goes to the `q`-position `!c`
with the labelling `b ↦ b && c`. -/
def ψ : Lens (coclosure twoBool (purePower Bool)) (purePower Bool) :=
  (fun _ => PUnit.unit) ⇆ fun _ c => Obj.mk (!c) fun b => b && c

example : ((Lens.fromCoclosureEquiv ψ).toFunA PUnit.unit).2 true = false ∧
    (Lens.fromCoclosureEquiv ψ).toFunB PUnit.unit ⟨false, true⟩ = false := by
  decide

/-- Negation on positions and directions of `twoBool`. -/
def negate : Lens twoBool twoBool := (fun a => !a) ⇆ fun _ b => !b

/-- Negation on the directions of `y^Bool`. -/
def flipDir : Lens (purePower Bool) (purePower Bool) := id ⇆ fun _ b => !b

/-- Exercise 6.62: `ψ` acts on directions through `ψ.mapObj` (part 2), and `φ` relabels them
through `φ.toFunB` (part 1). -/
example :
    ((Lens.coclosureMap negate (Lens.id (purePower Bool))).toFunB PUnit.unit
      (Obj.mk true fun b => b)).1 = false ∧
    ((Lens.coclosureMap negate (Lens.id (purePower Bool))).toFunB PUnit.unit
      (Obj.mk true fun b => b)).2 true = false ∧
    ((Lens.coclosureMap (Lens.id twoBool) flipDir).toFunB PUnit.unit
      (Obj.mk true fun _ => true)).2 false = false := by
  decide

/-! ## Lenses over a fixed lens into `q ◃ 1`

`fromSliceCoclosureEquiv.symm` evaluates by `rfl` on a closed lens, through the transport of
`q`-directions along the equation of `q`-positions that the subtype's equation gives. This fails
when the transport goes along the equation of lenses itself. For `χ` the two sides agree only up to
`funext` on empty directions, so that transport does not reduce. -/

/-- The lens `y^Bool ⇆ twoBool ◃ 1` that picks the `q`-position `true`. -/
def f : Lens (purePower Bool) (twoBool ◃ (1 : PFunctor.{0, 0})) :=
  (fun _ => ⟨true, fun _ => PUnit.unit⟩) ⇆ fun _ d => PEmpty.elim d.2

/-- A lens `y^Bool ⇆ twoBool ◃ y^Bool` over `f`: it picks the `q`-position `true`, and the pair
`⟨b, c⟩` of a `q`-direction and an `r`-direction pulls back to `b && c`. -/
def χ : Lens (purePower Bool) (twoBool ◃ purePower Bool) :=
  (fun _ => ⟨true, fun _ => PUnit.unit⟩) ⇆ fun _ d => d.1 && d.2

theorem χ_over : (Lens.id twoBool ◃ₗ Lens.terminal) ∘ₗ χ = f :=
  Lens.ext _ _ (fun _ => rfl) fun _ => funext fun d => PEmpty.elim d.2

example : ((Lens.fromSliceCoclosureEquiv f).symm ⟨χ, χ_over⟩).toFunB ⟨PUnit.unit, true⟩ true =
      true ∧
    ((Lens.fromSliceCoclosureEquiv f).symm ⟨χ, χ_over⟩).toFunB ⟨PUnit.unit, false⟩ true =
      false :=
  ⟨rfl, rfl⟩

/-! ## The left multiadjoint (Niu–Spivak, (6.78))

`sigmaFromSliceCoclosureEquiv.symm` evaluates by `rfl` on a closed lens. `χ` gives the position map
`fun _ => true`, and the lens out of `sliceCoclosure` that sends the pair of a `q`-direction `b` and
an `r`-direction `c` to `b && c`. This fails when the equivalence stops reducing. -/

example : (Lens.sigmaFromSliceCoclosureEquiv.symm χ).1 PUnit.unit = true ∧
    (Lens.sigmaFromSliceCoclosureEquiv.symm χ).2.toFunB ⟨PUnit.unit, false⟩ true = false :=
  ⟨rfl, rfl⟩

/-! ## Boundary cases (Niu–Spivak, (6.59))

`coclosure y p ≅ p`, `coclosure q y ≅ y^{q(1)}`, `coclosure 0 p ≅ p(1) y^0` and
`coclosure q 0 ≅ 0`, at independent universes. They fail when `coclosure` swaps its arguments
or takes its positions from `q`. -/

variable (p : PFunctor.{u, v}) (q : PFunctor.{w₁, w₂})

example : coclosure y.{w₁, w₂} p ≃ₗ p where
  toLens := id ⇆ fun _ b => Obj.mk PUnit.unit fun _ => b
  invLens := id ⇆ fun _ x => x.2 PUnit.unit
  left_inv := rfl
  right_inv := rfl

example : coclosure q y.{u, v} ≃ₗ purePower.{w₁, u} q.A where
  toLens := id ⇆ fun _ a => Obj.mk a fun _ => PUnit.unit
  invLens := id ⇆ fun _ x => x.1
  left_inv := rfl
  right_inv := rfl

example : coclosure (0 : PFunctor.{w₁, w₂}) p ≃ₗ C.{u, max w₁ w₂ v} p.A where
  toLens := id ⇆ fun _ e => PEmpty.elim e
  invLens := id ⇆ fun _ x => PEmpty.elim x.1
  left_inv := Lens.ext _ _ (fun _ => rfl) fun _ => funext fun x => PEmpty.elim x.1
  right_inv := Lens.ext _ _ (fun _ => rfl) fun _ => funext fun e => PEmpty.elim e

example : coclosure q (0 : PFunctor.{u, v}) ≃ₗ (0 : PFunctor.{u, max w₁ w₂ v}) where
  toLens := PEmpty.elim ⇆ fun a => PEmpty.elim a
  invLens := Lens.initial
  left_inv := Lens.ext _ _ (fun a => PEmpty.elim a) fun a => PEmpty.elim a
  right_inv := Lens.ext _ _ (fun a => PEmpty.elim a) fun a => PEmpty.elim a

/-! ## Universes

A lens from `y^Bool` in `Type` into `y^Bool ◃ univ.{0}`, whose positions are types in `Type 1`,
transposes to a lens out of `coclosure univ y^Bool`, whose directions are in `Type 1`. This fails
when `fromCoclosureEquiv` ties the direction universe of `p` to the universes of `q`. -/

/-- At the `r`-direction `c`, pick the type `Bool` or `PUnit` as `univ`-position, and pull its
elements back to `c`. -/
def ω : Lens (purePower.{0, 0} Bool) (purePower.{0, 0} Bool ◃ univ.{0}) :=
  (fun _ => ⟨PUnit.unit, fun c => if c then Bool else PUnit⟩) ⇆ fun _ d => d.1

example : ((Lens.fromCoclosureEquiv.symm ω).toFunB PUnit.unit true).1 = Bool := rfl
example : ((Lens.fromCoclosureEquiv.symm ω).toFunB PUnit.unit false).1 = PUnit := rfl

end PolyFunTest.PFunctor.Lens.Coclosure

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Basic

/-!
# The internal hom of the tensor product

Following Niu and Spivak [NS24] (§4.5, Exercise 4.78), the tensor (parallel / Dirichlet)
product `⊗` on `PFunctor` is closed: for each `q` the functor `- ⊗ q` has a right adjoint
`ihom q -`, the **internal hom** `[q, r]`. Its positions are exactly the lenses `q ⇆ r`, and a
direction at a lens `f` is a `q`-position together with an `r`-direction over its
image. The categorical form of this adjunction, `PFunctor.TensorCat.instMonoidalClosed`,
needs positions and directions in one universe.

* `(ihom q r).A := Lens q r`;
* `(ihom q r).B f := Σ j : q.A, r.B (f.toFunA j)`.

The counit is the evaluation lens `eval : ihom q r ⊗ q ⇆ r`, and the adjunction
is witnessed by the `curry` / `uncurry` bijection

`Lens (p ⊗ q) r ≃ Lens p (ihom q r)`  (`curryEquiv`).

A system over `ihom q r` commits at each step to a lens `q ⇆ r`, and `eval` runs that lens
against a `q`-position. For example, `PFunctor.DynSystem.game` wires a challenger against an
adversary along `eval`. Two special cases relate the hom to other structure:
`[y, r] ≅ r` (`Lens.Equiv.ihomY`, the tensor-unit law) and `(ihom q y).A = Lens q y`, which
says that the positions of `[q, y]` are the handlers (sections) of `q`.

Note this is a *different* object from `PFunctor.exp` (`P ^ Q`, [NS24], §5.3),
which is the cartesian exponential right-adjoint to the categorical product,
not to `⊗`.

## Main definitions

* `PFunctor.ihom`: the internal hom `[q, r]`.
* `PFunctor.Lens.eval`: the evaluation lens `ihom q r ⊗ q ⇆ r`.
* `PFunctor.Lens.curry`, `PFunctor.Lens.uncurry`: the two transposes of the tensor–hom
  adjunction.
* `PFunctor.Lens.curryEquiv`: the adjunction as `Lens (p ⊗ q) r ≃ Lens p (ihom q r)`.
* `PFunctor.Lens.Equiv.ihomY`: `[y, r] ≅ r`.
* `PFunctor.Equiv.ihomSum`, `PFunctor.Lens.Equiv.ihomSum`: `[q₁ + q₂, r] ≅ [q₁, r] * [q₂, r]`.

## Main statements

* `PFunctor.Lens.uncurry_curry`, `PFunctor.Lens.curry_uncurry`: the transposes are inverse,
  by `rfl`.
* `PFunctor.Lens.eval_comp_curry`: evaluating a curried lens recovers it.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uB pA pB qA qA₁ qA₂ qB rA rB

namespace PFunctor

/-- The **internal hom** `[q, r]` of the tensor product (Niu–Spivak Ex 4.78):
positions are the lenses `q ⇆ r`, and a direction at a lens `f` is a `q`-position
`j` paired with an `r`-direction over `f.toFunA j`. -/
def ihom (q : PFunctor.{qA, qB}) (r : PFunctor.{rA, rB}) :
    PFunctor.{max qA qB rA rB, max qA rB} where
  A := Lens q r
  B f := Σ j : q.A, r.B (f.toFunA j)

@[inherit_doc] scoped[PFunctor] infixr:60 " ⊸ " => ihom

namespace Lens

variable {p : PFunctor.{pA, pB}} {q : PFunctor.{qA, qB}}
  {r : PFunctor.{rA, rB}}

/-- The evaluation (counit) lens `eval : ihom q r ⊗ q ⇆ r`: at a position
`(f, j)` it exposes `f.toFunA j`, and pulls a direction `d : r.B (f.toFunA j)`
back to the pair `(⟨j, d⟩, f.toFunB j d)`. -/
def eval (q : PFunctor.{qA, qB}) (r : PFunctor.{rA, rB}) :
    Lens (ihom q r ⊗ q) r :=
  (fun (f, j) => f.toFunA j) ⇆
    fun (f, j) d => (⟨j, d⟩, f.toFunB j d)

/-- Currying: a lens `p ⊗ q ⇆ r` transposes to a lens `p ⇆ ihom q r`. This is
the forward direction of the tensor–hom adjunction. -/
def curry (φ : Lens (p ⊗ q) r) : Lens p (ihom q r) :=
  (fun i => (fun j => φ.toFunA (i, j)) ⇆ (fun j d => (φ.toFunB (i, j) d).2)) ⇆
    (fun i => fun ⟨j, d⟩ => (φ.toFunB (i, j) d).1)

/-- Uncurrying: a lens `p ⇆ ihom q r` transposes to a lens `p ⊗ q ⇆ r`. Inverse
to `curry`. -/
def uncurry (ψ : Lens p (ihom q r)) : Lens (p ⊗ q) r :=
  (fun (i, j) => (ψ.toFunA i).toFunA j) ⇆
    fun (i, j) d => (ψ.toFunB i ⟨j, d⟩, (ψ.toFunA i).toFunB j d)

/-- The tensor–hom adjunction as an equivalence of hom-sets:
`Lens (p ⊗ q) r ≃ Lens p (ihom q r)`. -/
def curryEquiv : Lens (p ⊗ q) r ≃ Lens p (ihom q r) where
  toFun := curry
  invFun := uncurry
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uncurrying a curried lens recovers it. -/
@[simp] theorem uncurry_curry (φ : Lens (p ⊗ q) r) : uncurry (curry φ) = φ := rfl

/-- Currying an uncurried lens recovers it. -/
@[simp] theorem curry_uncurry (ψ : Lens p (ihom q r)) : curry (uncurry ψ) = ψ := rfl

/-- Naturality of `eval` against a curried lens: evaluating a curried `φ` in
parallel with the identity on `q` recovers `φ`. -/
@[simp] theorem eval_comp_curry (φ : Lens (p ⊗ q) r) :
    eval q r ∘ₗ (curry φ ⊗ₗ Lens.id q) = φ := rfl

end Lens

/-! ## Special cases: the unit and handlers -/

/-- The tensor-unit law `[y, r] ≅ r`: a lens `y ⇆ r` is a position of `r`, and a
direction of `[y, r]` at that lens is a direction of `r`. -/
def Lens.Equiv.ihomY (r : PFunctor.{uA, uB}) : ihom y r ≃ₗ r where
  toLens := (fun f => f.toFunA PUnit.unit) ⇆ (fun _f d => ⟨PUnit.unit, d⟩)
  invLens := Lens.fromY ⇆ fun _ ⟨_, d⟩ => d
  left_inv := rfl
  right_inv := rfl

/-- The positions of `[q, y]` are the sections (handlers) of `q`, i.e. the
lenses `q ⇆ y`. -/
theorem ihom_y_A (q : PFunctor.{uA, uB}) :
    (ihom q y.{uA, uB}).A = Lens q y.{uA, uB} := rfl

/-! ## The internal hom of a coproduct

The internal hom turns a coproduct in its first argument into a categorical
product: `[q₁ + q₂, r] ≅ [q₁, r] × [q₂, r]`. On positions this is the universal
property of the coproduct, `Lens (q₁ + q₂) r ≃ Lens q₁ r × Lens q₂ r`; on
directions the sigma `Σ j : q₁.A ⊕ q₂.A, r.B (f.toFunA j)` splits as the
*coproduct* of the two direction sigmas (`Equiv.sumSigmaDistrib`), which matches
the directions of the categorical product `*` (positions multiply, directions
add). The target is therefore the categorical product `*`, not the tensor `⊗`:
the tensor combines directions multiplicatively and does not match the
coproduct-shaped fibers here. -/

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the coproduct-splitting equations below rewrite lenses stored as `ihom`
positions, so `ihom` must unfold there for the rewrites to type-check. -/
attribute [local implicit_reducible] ihom

/-- The positions of `[q₁ + q₂, r]` split as a product: a lens `q₁ + q₂ ⇆ r` is
exactly a pair of lenses `(q₁ ⇆ r, q₂ ⇆ r)`, by the universal property of the
coproduct. This is the position component of `Equiv.ihomSum`, and equally identifies
the positions of the categorical-product form `ihom q₁ r * ihom q₂ r`. -/
def ihomSumAEquiv (q₁ : PFunctor.{qA₁, qB}) (q₂ : PFunctor.{qA₂, qB})
    (r : PFunctor.{rA, rB}) :
    (ihom (PFunctor.add q₁ q₂) r).A ≃ (ihom q₁ r).A × (ihom q₂ r).A where
  toFun f := (f ∘ₗ Lens.inl, f ∘ₗ Lens.inr)
  invFun p := Lens.sumPair p.1 p.2
  left_inv f := Lens.comp_inl_inr f
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [Lens.sumPair_comp_inl, Lens.sumPair_comp_inr]

/-- The position bijection together with the fiber splitting, packaged as a
`PFunctor.Equiv`: over a lens `f : q₁ + q₂ ⇆ r` the sigma of `r`-directions over
`(q₁ + q₂).A` splits as the coproduct of the sigmas over `q₁.A` and `q₂.A`. -/
def Equiv.ihomSum (q₁ : PFunctor.{qA₁, qB}) (q₂ : PFunctor.{qA₂, qB})
    (r : PFunctor.{rA, rB}) :
    ihom (PFunctor.add q₁ q₂) r ≃ₚ PFunctor.prod (ihom q₁ r) (ihom q₂ r) where
  equivA := ihomSumAEquiv q₁ q₂ r
  equivB f := _root_.Equiv.sumSigmaDistrib (fun j => r.B (f.toFunA j))

/-- The internal hom sends a coproduct in its first argument to a categorical
product: `[q₁ + q₂, r] ≅ [q₁, r] × [q₂, r]`. This is the contravariant image of
the coproduct's universal property under the tensor–hom adjunction. -/
def Lens.Equiv.ihomSum (q₁ : PFunctor.{qA₁, qB}) (q₂ : PFunctor.{qA₂, qB})
    (r : PFunctor.{rA, rB}) :
    ihom (PFunctor.add q₁ q₂) r ≃ₗ PFunctor.prod (ihom q₁ r) (ihom q₂ r) :=
  PFunctor.Equiv.toLensEquiv (PFunctor.Equiv.ihomSum q₁ q₂ r)

end PFunctor

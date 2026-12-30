/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.PFunctor.Lens.Basic

/-!
# The left coclosure of the composition product

The composition product is left coclosed (Niu–Spivak, Prop 6.57 (p. 204)): lenses `p ⇆ r ◃ q`
correspond to lenses `coclosure q p ⇆ r`. The left coclosure `coclosure q p` (the book's `[q/p]`)
has the positions of `p` and, at a position `i`, the elements of `q.Obj (p.B i)` as directions. A
lens into `r ◃ q` picks a `q`-position and pulls its directions back to `p.B i` for every
`r`-direction. That pair is an element of `q.Obj (p.B i)`.

The equivalence `Lens.fromCoclosureEquiv` holds for `p`, `q` and `r` in six independent universes.
`Lens.coclosureMap` is the action of `coclosure` on lenses, contravariant in `q` and covariant in
`p` (Niu–Spivak, Exercise 6.62 (pp. 205-206)). `PFunctor/Category/Coclosure.lean` packages the
equivalence as a Mathlib adjunction on `CompCat.{u, u}`.

Fix a lens `f : p ⇆ q ◃ 1` with position map `f₁`. The lenses `sliceCoclosure p q f₁ ⇆ r` correspond
to the lenses `φ : p ⇆ q ◃ r` over `f` (Niu–Spivak, Prop 6.73 (p. 208)). The positions of
`sliceCoclosure p q f₁` are the pairs of a position `i` of `p` and a direction of `q` at `f₁ i`.
Pairs of a position map `f₁ : p.A → q.A` and a lens `sliceCoclosure p q f₁ ⇆ r` correspond to lenses
`p ⇆ q ◃ r`, so `q ◃ −` has a left multiadjoint (Niu–Spivak, (6.78), Exercise 6.77 (p. 209)).

These laws hold by `rfl`: both round trips of `fromCoclosureEquiv`, its naturality in all three
variables, `coclosureMap_id` and `coclosureMap_comp`. So do the round trip of
`fromSliceCoclosureEquiv` from its source, both round trips of `sigmaFromSliceCoclosureEquiv`, and
the naturality of both in `r`.
The round trip of `fromSliceCoclosureEquiv` from its target holds by `rfl` once the subtype's
equation is substituted. Evaluation of `coclosure`, `sliceCoclosure`, `coclosureMap` and the
three equivalences on concrete polynomials and lenses is part of their contract.

## Main definitions

* `PFunctor.coclosure`: the left coclosure `[q/p]`.
* `PFunctor.Lens.fromCoclosureEquiv`: `Lens (coclosure q p) r ≃ Lens p (r ◃ q)`.
* `PFunctor.Lens.coclosureMap`: the action of `coclosure` on a pair of lenses.
* `PFunctor.sliceCoclosure`: the book's `p ⌢^f q`.
* `PFunctor.Lens.fromSliceCoclosureEquiv`: lenses `sliceCoclosure p q f₁ ⇆ r` are the lenses
  into `q ◃ r` over `f : p ⇆ q ◃ 1`.
* `PFunctor.Lens.sigmaFromSliceCoclosureEquiv`: a position map `f₁ : p.A → q.A` with a lens
  `sliceCoclosure p q f₁ ⇆ r` is a lens `p ⇆ q ◃ r`.

## Main statements

* `PFunctor.Lens.fromCoclosureEquiv_naturality`,
  `PFunctor.Lens.fromCoclosureEquiv_symm_naturality`: the equivalence is natural in `p`, `q` and
  `r`.
* `PFunctor.Lens.coclosureMap_id`, `PFunctor.Lens.coclosureMap_comp`: `coclosure` is a functor.
* `PFunctor.Lens.fromSliceCoclosureEquiv_naturality`,
  `PFunctor.Lens.sigmaFromSliceCoclosureEquiv_naturality`: both are natural in `r`.

## Implementation notes

`fromSliceCoclosureEquiv` transports `q`-directions. A lens `φ` over `f` agrees with `f` on
`q`-positions only up to the equation of lenses `(Lens.id q ◃ₗ Lens.terminal) ∘ₗ φ = f`. The form
(6.78), `sigmaFromSliceCoclosureEquiv`, takes the position map as data and needs no transport.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA₁ uB₁ uA₂ uB₂ uA₃ uB₃ uA₄ uB₄ uA₅ uB₅ uA₆ uB₆ uA₇ uB₇ w₁ w₂

namespace PFunctor

/-- The left coclosure `[q/p]` of the composition product (Niu–Spivak, Prop 6.57 (p. 204),
(6.59)): the positions of `p`, with `q.Obj (p.B i)` as the directions at `i`. -/
def coclosure (q : PFunctor.{uA₁, uB₁}) (p : PFunctor.{uA₂, uB₂}) :
    PFunctor.{uA₂, max uA₁ uB₁ uB₂} :=
  ⟨p.A, fun i => q.Obj (p.B i)⟩

/-- The polynomial `p ⌢^f q` of Niu–Spivak, Prop 6.73 (p. 208), (6.75), for a map `f : p.A → q.A` of
positions (Remark 6.76). A position is a position `i` of `p` with a direction of `q` at `f i`, and
its directions are those of `p` at `i`. For fixed `f` it is the value at `f` of the left adjoint of
`q ◃ −` into the slice over `q ◃ 1` (Prop 6.73). Over all `f` these form the left multiadjoint of
`q ◃ −` ((6.78)). -/
def sliceCoclosure (p : PFunctor.{uA₁, uB₁}) (q : PFunctor.{uA₂, uB₂}) (f : p.A → q.A) :
    PFunctor.{max uA₁ uB₂, uB₁} :=
  ⟨Σ i, q.B (f i), fun x => p.B x.1⟩

namespace Lens

section Coclosure

variable {p : PFunctor.{uA₁, uB₁}} {q : PFunctor.{uA₂, uB₂}} {r : PFunctor.{uA₃, uB₃}}

/-- The left coclosure of the composition product (Niu–Spivak, Prop 6.57 (p. 204), (6.58)):
a lens `coclosure q p ⇆ r` is a lens `p ⇆ r ◃ q`. A direction of `coclosure q p` is a
`q`-position together with the pullback of its directions, which a lens `p ⇆ r ◃ q` picks at
each `r`-direction. -/
def fromCoclosureEquiv : Lens (coclosure q p) r ≃ Lens p (r ◃ q) where
  toFun ψ := (fun i => ⟨ψ.toFunA i, fun c => (ψ.toFunB i c).1⟩) ⇆ fun i d =>
    (ψ.toFunB i d.1).2 d.2
  invFun φ := (fun i => (φ.toFunA i).1) ⇆ fun i c =>
    Obj.mk ((φ.toFunA i).2 c) fun b => φ.toFunB i ⟨c, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action of the left coclosure on lenses (Niu–Spivak, Exercise 6.62 (pp. 205-206)): a
lens `ψ : q' ⇆ q` and a lens `φ : p ⇆ p'` give `coclosure q p ⇆ coclosure q' p'`. It sends
positions along `φ`, and a direction `x : q'.Obj (p'.B (φ.toFunA i))` to `ψ.mapObj x` with its
labels pulled back along `φ.toFunB i`. With `ψ` the identity this is the covariant functor
`[q/−]` of part 1. With `φ` the identity it is the contravariant functor `[−/p]` of part 2, the
identity on positions and `ψ.mapObj` on directions. -/
def coclosureMap {p' : PFunctor.{uA₄, uB₄}} {q' : PFunctor.{uA₅, uB₅}} (ψ : Lens q' q)
    (φ : Lens p p') : Lens (coclosure q p) (coclosure q' p') :=
  φ.toFunA ⇆ fun i x => q.map (φ.toFunB i) (ψ.mapObj x)

/-- `coclosureMap` preserves identities. -/
@[simp]
theorem coclosureMap_id : coclosureMap (Lens.id q) (Lens.id p) = Lens.id (coclosure q p) := rfl

/-- `coclosureMap` preserves composition, contravariantly in its first argument. -/
theorem coclosureMap_comp {p' : PFunctor.{uA₄, uB₄}} {q' : PFunctor.{uA₅, uB₅}}
    {p'' : PFunctor.{uA₆, uB₆}} {q'' : PFunctor.{uA₇, uB₇}} (ψ : Lens q' q) (ψ' : Lens q'' q')
    (φ : Lens p p') (φ' : Lens p' p'') :
    coclosureMap (ψ ∘ₗ ψ') (φ' ∘ₗ φ) = coclosureMap ψ' φ' ∘ₗ coclosureMap ψ φ := rfl

/-- `fromCoclosureEquiv` is natural in `p`, `q` and `r` (Niu–Spivak, Prop 6.57 (p. 204)):
precomposing with `coclosureMap ψ h` and postcomposing with `g` corresponds to precomposing
with `h : p' ⇆ p` and postcomposing with `g ◃ₗ ψ`. -/
theorem fromCoclosureEquiv_naturality {p' : PFunctor.{uA₄, uB₄}} {q' : PFunctor.{uA₅, uB₅}}
    {r' : PFunctor.{uA₆, uB₆}} (h : Lens p' p) (g : Lens r r') (ψ : Lens q q')
    (φ : Lens (coclosure q p) r) :
    fromCoclosureEquiv (g ∘ₗ φ ∘ₗ coclosureMap ψ h) = (g ◃ₗ ψ) ∘ₗ fromCoclosureEquiv φ ∘ₗ h :=
  rfl

/-- The naturality of `fromCoclosureEquiv.symm` in `p`, `q` and `r`. -/
theorem fromCoclosureEquiv_symm_naturality {p' : PFunctor.{uA₄, uB₄}}
    {q' : PFunctor.{uA₅, uB₅}} {r' : PFunctor.{uA₆, uB₆}} (h : Lens p' p) (g : Lens r r')
    (ψ : Lens q q') (φ : Lens p (r ◃ q)) :
    fromCoclosureEquiv.symm ((g ◃ₗ ψ) ∘ₗ φ ∘ₗ h) =
      g ∘ₗ fromCoclosureEquiv.symm φ ∘ₗ coclosureMap ψ h :=
  rfl

end Coclosure

section SliceCoclosure

variable {p : PFunctor.{uA₁, uB₁}} {q : PFunctor.{uA₂, uB₂}} {r : PFunctor.{uA₃, uB₃}}

/-- Lenses over a fixed lens into `q ◃ 1` (Niu–Spivak, Prop 6.73 (p. 208), (6.74)). Let `f₁ i` be
the `q`-position of `f.toFunA i`. The lenses `sliceCoclosure p q f₁ ⇆ r` are the lenses
`φ : p ⇆ q ◃ r` with `(Lens.id q ◃ₗ Lens.terminal) ∘ₗ φ = f` (the book's `φ # (q ⊳ !) = f`). These
are the morphisms from `f` to `q ◃ !` in the slice over `q ◃ 1`. -/
def fromSliceCoclosureEquiv (f : Lens p (q ◃ (1 : PFunctor.{w₁, w₂}))) :
    Lens (sliceCoclosure p q fun i => (f.toFunA i).1) r ≃
      {φ : Lens p (q ◃ r) // (Lens.id q ◃ₗ Lens.terminal) ∘ₗ φ = f} where
  toFun ψ := ⟨(fun i => ⟨(f.toFunA i).1, fun b => ψ.toFunA ⟨i, b⟩⟩) ⇆ fun i d =>
      ψ.toFunB ⟨i, d.1⟩ d.2,
    Lens.ext _ _ (fun _ => rfl) fun _ => funext fun d => PEmpty.elim d.2⟩
  invFun φ :=
    have h i : q.B (f.toFunA i).1 = q.B (φ.val.toFunA i).1 :=
      congrArg (fun l => q.B (l.toFunA i).1) φ.property.symm
    (fun x => (φ.val.toFunA x.1).2 (cast (h x.1) x.2)) ⇆ fun x c =>
      φ.val.toFunB x.1 ⟨cast (h x.1) x.2, c⟩
  left_inv _ := rfl
  right_inv φ := by
    obtain ⟨φ, rfl⟩ := φ
    rfl

/-- `fromSliceCoclosureEquiv` is natural in `r`: postcomposing with `g` corresponds to
postcomposing with `Lens.id q ◃ₗ g`. -/
theorem fromSliceCoclosureEquiv_naturality {r' : PFunctor.{uA₄, uB₄}}
    (f : Lens p (q ◃ (1 : PFunctor.{w₁, w₂}))) (g : Lens r r')
    (ψ : Lens (sliceCoclosure p q fun i => (f.toFunA i).1) r) :
    (fromSliceCoclosureEquiv f (g ∘ₗ ψ)).val =
      (Lens.id q ◃ₗ g) ∘ₗ (fromSliceCoclosureEquiv f ψ).val :=
  rfl

/-- `q ◃ −` has a left multiadjoint (Niu–Spivak, (6.78), Exercise 6.77 (p. 209)): a position map
`f : p.A → q.A` together with a lens `sliceCoclosure p q f ⇆ r` is a lens `p ⇆ q ◃ r`, whose
`q`-positions are given by `f`. -/
def sigmaFromSliceCoclosureEquiv :
    (Σ f : p.A → q.A, Lens (sliceCoclosure p q f) r) ≃ Lens p (q ◃ r) where
  toFun ψ := (fun i => ⟨ψ.1 i, fun b => ψ.2.toFunA ⟨i, b⟩⟩) ⇆ fun i d => ψ.2.toFunB ⟨i, d.1⟩ d.2
  invFun φ := ⟨fun i => (φ.toFunA i).1,
    (fun x => (φ.toFunA x.1).2 x.2) ⇆ fun x c => φ.toFunB x.1 ⟨x.2, c⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `sigmaFromSliceCoclosureEquiv` is natural in `r`: postcomposing the lens with `g` corresponds
to postcomposing with `Lens.id q ◃ₗ g`. -/
theorem sigmaFromSliceCoclosureEquiv_naturality {r' : PFunctor.{uA₄, uB₄}} (g : Lens r r')
    (f : p.A → q.A) (ψ : Lens (sliceCoclosure p q f) r) :
    sigmaFromSliceCoclosureEquiv ⟨f, g ∘ₗ ψ⟩ =
      (Lens.id q ◃ₗ g) ∘ₗ sigmaFromSliceCoclosureEquiv ⟨f, ψ⟩ :=
  rfl

end SliceCoclosure

end Lens

end PFunctor

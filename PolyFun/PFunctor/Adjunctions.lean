/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Basic

/-!
# Hom-set equivalences for the trivial polynomial functors

This file computes the lenses out of, or into, the distinguished polynomial functors `0`, `1`,
`y`, a constant `C A` and a linear `linear A`. Each hom-set is equivalent to a concrete type: a
singleton, the positions of `p`, a map of positions, or a map of positions with a section. These
equivalences are cases of the hom-set isomorphisms of Niu and Spivak [NS24], §5.1, for the adjoint
quadruple `linear ⊣ (−)(1) ⊣ C ⊣ (−)(0)` and its refinement by sections and principal monomials.
The file gives the `(−)(1) ⊣ C` isomorphism in full and the other two only at special cases.
Use them to replace a lens by the data that determines it.

The last section proves the tensor-gluing universal property ([NS24], Proposition 5.49). A lens
out of `p ⊗ q` is the same as two lenses in which one factor keeps only its positions, provided
that the two position maps agree.

## Main definitions

* `PFunctor.Lens.fromZeroEquiv`: `Lens 0 p ≃ PUnit`, which says that the lens out of `0` is
  unique. This is the case `I = 0` of `Poly(I, q) ≅ Set(I, q(0))` ([NS24], Theorem 5.4).
* `PFunctor.Lens.toOneEquiv`: `Lens p 1 ≃ PUnit`, which says that the lens into `1` is unique.
  This is the case `I = PUnit` of `Poly(q, I) ≅ Set(q(1), I)` (Theorem 5.4).
* `PFunctor.Lens.fromYEquiv`: `Lens y p ≃ p.A`, which says that a lens out of `y` is a position
  of `p`. This is the case `I = 1` of the `linear ⊣ (−)(1)` hom-set isomorphism
  `Poly(Iy, q) ≅ Set(I, q(1))` (Theorem 5.4).
* `PFunctor.Lens.toConstEquiv`: `Lens p (C A) ≃ (p.A → A)`, the `(−)(1) ⊣ C` hom-set isomorphism
  `Poly(q, I) ≅ Set(q(1), I)` (Theorem 5.4).
* `PFunctor.homToLinear`: `Lens p (linear A) ≃ (p.A → A) × ((a : p.A) → p.B a)`, a map of
  positions with a section. This is the principal-monomial hom-set isomorphism
  `Poly(p, Iy^A) ≅ Set(p(1), I) × Set(A, Γ(p))` of [NS24], Corollary 5.15, at exponent `PUnit`.
  The second factor is the set of sections `Γ(p) = Poly(p, y)` (Proposition 5.12).
* `PFunctor.Lens.positionCounit`: the lens `linear p.A ⇆ p` that keeps positions.
* `PFunctor.Lens.tensorLeftView`, `PFunctor.Lens.tensorRightView`: restrict a lens out of
  `p ⊗ q` to the view in which `q`, or `p`, keeps only its positions.
* `PFunctor.Lens.tensorGlue`: glue two views whose position maps agree into a lens out of
  `p ⊗ q`.
* `PFunctor.Lens.tensorGlueEquiv`: tensor gluing as an equivalence between lenses out of `p ⊗ q`
  and compatible pairs of views.

## Implementation notes

The equivalences are plain `Equiv`s between `Lens` types and concrete types. None of these
hom-set isomorphisms needs category-theory packaging to be useful.

Both directions of `Lens.fromYEquiv` and `homToLinear` hold definitionally
(`PUnit`/`Prod` eta). Their inverse laws are therefore `rfl`. `Lens.toOneEquiv`
and `Lens.toConstEquiv` need a `funext` into the empty direction type for one inverse
law. `Lens.fromZeroEquiv` needs no `funext`: its left inverse law eliminates a
position of `0`, which has none.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u v uA uB uA₁ uB₁ uA₂ uB₂

namespace PFunctor

variable {p : PFunctor.{uA, uB}}

/-- **`0` is initial** (Niu–Spivak Thm 5.4, special case). The only lens out of
the zero polynomial functor is `Lens.initial`, so the hom-set is a singleton. -/
def Lens.fromZeroEquiv : Lens (0 : PFunctor.{uA₁, uB₁}) p ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := Lens.initial
  left_inv _ := Lens.ext _ _ (fun a => a.elim) (fun a => a.elim)
  right_inv _ := rfl

/-- **`1` is terminal** (Niu–Spivak Thm 5.4, `I = PUnit` case of
`Poly(q, I) ≅ Set(q(1), I)`). The only lens into the unit polynomial functor is
`Lens.terminal`, so the hom-set is a singleton. -/
def Lens.toOneEquiv : Lens p (1 : PFunctor.{uA₁, uB₁}) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := Lens.terminal
  left_inv _ := Lens.ext _ _ (fun _ => rfl) fun _ => funext fun d => d.elim
  right_inv _ := rfl

/-- **Representability of `y`** (Niu–Spivak Thm 5.4, `Poly(y, q) ≅ q(1)`). A
lens `y ⇆ p` picks a single position of `p` via `toFunA PUnit.unit`, and its
`toFunB` is forced (every direction of `y` is `PUnit.unit`). -/
def Lens.fromYEquiv : Lens y.{uA₁, uB₁} p ≃ p.A where
  toFun l := l.toFunA PUnit.unit
  invFun := Lens.fromY
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Constants are right adjoint on positions** (Niu–Spivak Thm 5.4,
`Poly(q, I) ≅ Set(q(1), I)`). A lens `p ⇆ C A` is exactly a function on
positions `p.A → A`; its backward map is forced since `C A` has no directions. -/
def Lens.toConstEquiv {A : Type uA₂} : Lens p (C A : PFunctor.{uA₂, uB₁}) ≃ (p.A → A) where
  toFun l := l.toFunA
  invFun := Lens.toConst
  left_inv _ := Lens.ext _ _ (fun _ => rfl) fun _ => funext fun d => d.elim
  right_inv _ := rfl

/-- **Principal monomial hom-iso** (Niu–Spivak Cor 5.15, at exponent `PUnit`).
A lens `p ⇆ A·y` is a function on positions `p.A → A` together with a section
`(a : p.A) → p.B a` of `p` (an element `Γ(p) = Poly(p, y)`), because the single
direction of `linear A` at each position is pulled back to a chosen direction
of `p`. -/
def homToLinear {A : Type uA₂} :
    Lens p (linear A : PFunctor.{uA₂, uB₁}) ≃ ((p.A → A) × ((a : p.A) → p.B a)) where
  toFun l := (l.toFunA, fun a => l.toFunB a PUnit.unit)
  invFun fg := Lens.toLinear fg.1 fg.2
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Tensor gluing (Niu–Spivak Proposition 5.49) -/

namespace Lens

variable {q : PFunctor.{uA₁, uB₁}} {r : PFunctor.{uA₂, uB₂}}

/-- The canonical lens `p(1)y ⇆ p` from the linear, position-only shadow of a
polynomial into the polynomial itself. It preserves positions and forgets the
chosen direction. -/
def positionCounit (p : PFunctor.{uA, uB}) : Lens (linear p.A) p :=
  id ⇆ (fun _ _ => PUnit.unit)

@[simp] theorem positionCounit_toFunA (p : PFunctor.{uA, uB}) (a : p.A) :
    (positionCounit p).toFunA a = a := rfl

@[simp] theorem positionCounit_toFunB (p : PFunctor.{uA, uB}) (a : p.A)
    (d : p.B a) :
    (positionCounit p).toFunB a d = PUnit.unit := rfl

/-- Restrict a lens out of `p ⊗ q` to the view where the `q` factor retains
only its positions. -/
def tensorLeftView (l : Lens (p ⊗ q) r) : Lens (p ⊗ linear q.A) r :=
  l ∘ₗ (Lens.id p ⊗ₗ positionCounit q)

@[simp] theorem tensorLeftView_toFunA (l : Lens (p ⊗ q) r) (pq : p.A × q.A) :
    (tensorLeftView l).toFunA pq = l.toFunA pq := rfl

@[simp] theorem tensorLeftView_toFunB (l : Lens (p ⊗ q) r) (pq : p.A × q.A)
    (d : r.B (l.toFunA pq)) :
    (tensorLeftView l).toFunB pq d = ((l.toFunB pq d).1, PUnit.unit) := rfl

/-- Restrict a lens out of `p ⊗ q` to the view where the `p` factor retains
only its positions. -/
def tensorRightView (l : Lens (p ⊗ q) r) : Lens (linear p.A ⊗ q) r :=
  l ∘ₗ (positionCounit p ⊗ₗ Lens.id q)

@[simp] theorem tensorRightView_toFunA (l : Lens (p ⊗ q) r) (pq : p.A × q.A) :
    (tensorRightView l).toFunA pq = l.toFunA pq := rfl

@[simp] theorem tensorRightView_toFunB (l : Lens (p ⊗ q) r) (pq : p.A × q.A)
    (d : r.B (l.toFunA pq)) :
    (tensorRightView l).toFunB pq d = (PUnit.unit, (l.toFunB pq d).2) := rfl

/-- Glue two one-sided lenses whose position maps agree into a lens
`p ⊗ q ⇆ r` (Niu–Spivak Proposition 5.49). At each position, `left` gives the `p` component of
the backward direction and `right` gives the `q` component. The result is an ordinary `Lens`. -/
def tensorGlue (left : Lens (p ⊗ linear q.A) r) (right : Lens (linear p.A ⊗ q) r)
    (positions : left.toFunA = right.toFunA) : Lens (p ⊗ q) r := by
  rcases left with ⟨leftA, leftB⟩
  rcases right with ⟨rightA, rightB⟩
  dsimp at positions
  subst rightA
  exact leftA ⇆ fun pq d => ((leftB pq d).1, (rightB pq d).2)

@[simp] theorem tensorGlue_toFunA (left : Lens (p ⊗ linear q.A) r)
    (right : Lens (linear p.A ⊗ q) r) (positions : left.toFunA = right.toFunA)
    (pq : p.A × q.A) :
    (tensorGlue left right positions).toFunA pq = left.toFunA pq := by
  rcases left with ⟨leftA, leftB⟩
  rcases right with ⟨rightA, rightB⟩
  dsimp at positions
  subst rightA
  rfl

@[simp] theorem tensorGlue_toFunB_fst (left : Lens (p ⊗ linear q.A) r)
    (right : Lens (linear p.A ⊗ q) r) (positions : left.toFunA = right.toFunA)
    (pq : p.A × q.A) (d : r.B ((tensorGlue left right positions).toFunA pq)) :
    ((tensorGlue left right positions).toFunB pq d).1 =
      (left.toFunB pq (tensorGlue_toFunA left right positions pq ▸ d)).1 := by
  rcases left with ⟨leftA, leftB⟩
  rcases right with ⟨rightA, rightB⟩
  dsimp at positions
  subst rightA
  rfl

@[simp] theorem tensorGlue_toFunB_snd (left : Lens (p ⊗ linear q.A) r)
    (right : Lens (linear p.A ⊗ q) r) (positions : left.toFunA = right.toFunA)
    (pq : p.A × q.A) (d : r.B ((tensorGlue left right positions).toFunA pq)) :
    ((tensorGlue left right positions).toFunB pq d).2 =
      (right.toFunB pq (positions ▸ tensorGlue_toFunA left right positions pq ▸ d)).2 := by
  rcases left with ⟨leftA, leftB⟩
  rcases right with ⟨rightA, rightB⟩
  dsimp at positions
  subst rightA
  rfl

/-- The left view of a glued lens is the supplied left lens. -/
@[simp] theorem tensorLeftView_tensorGlue (left : Lens (p ⊗ linear q.A) r)
    (right : Lens (linear p.A ⊗ q) r) (positions : left.toFunA = right.toFunA) :
    tensorLeftView (tensorGlue left right positions) = left := by
  rcases left with ⟨leftA, leftB⟩
  rcases right with ⟨rightA, rightB⟩
  dsimp at positions
  subst rightA
  refine Lens.ext _ _ (fun _ => rfl) (fun pq => ?_)
  funext d
  apply Prod.ext
  · rfl
  · exact PUnit.ext _ _

/-- The right view of a glued lens is the supplied right lens. -/
@[simp] theorem tensorRightView_tensorGlue (left : Lens (p ⊗ linear q.A) r)
    (right : Lens (linear p.A ⊗ q) r) (positions : left.toFunA = right.toFunA) :
    tensorRightView (tensorGlue left right positions) = right := by
  rcases left with ⟨leftA, leftB⟩
  rcases right with ⟨rightA, rightB⟩
  dsimp at positions
  subst rightA
  refine Lens.ext _ _ (fun _ => rfl) (fun pq => ?_)
  funext d
  apply Prod.ext
  · exact PUnit.ext _ _
  · rfl

/-- Gluing the two canonical one-sided views of a lens recovers that lens. -/
@[simp] theorem tensorGlue_tensorLeftView_tensorRightView (l : Lens (p ⊗ q) r) :
    tensorGlue (tensorLeftView l) (tensorRightView l) rfl = l := by
  refine Lens.ext _ _ (fun _ => rfl) (fun pq => ?_)
  funext d
  exact Prod.eta (l.toFunB pq d)

/-- The tensor-gluing universal property as an equivalence: lenses out of a
tensor are exactly pairs of ordinary one-sided lenses whose position maps
agree. The target is a subtype of pairs of lenses, with the agreement of position maps as its
condition. -/
def tensorGlueEquiv : Lens (p ⊗ q) r ≃
      { views : Lens (p ⊗ linear q.A) r × Lens (linear p.A ⊗ q) r //
        views.1.toFunA = views.2.toFunA } where
  toFun l := ⟨(tensorLeftView l, tensorRightView l), rfl⟩
  invFun views := tensorGlue views.val.1 views.val.2 views.property
  left_inv := tensorGlue_tensorLeftView_tensorRightView
  right_inv views := by
    apply Subtype.ext
    apply Prod.ext
    · exact tensorLeftView_tensorGlue views.val.1 views.val.2 views.property
    · exact tensorRightView_tensorGlue views.val.1 views.val.2 views.property

end Lens

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.IPFunctor.Basic

/-!
# Lenses between indexed polynomial functors

A `Lens P Q` between two indexed polynomial functors `P Q : IPFunctor I J` is a
morphism over the same input/output indices: a forward map on positions and a *backward* map
on responses, together with the *source-index preservation law* `src_eq` that says the two
child sources (computed via `P.src` after pulling back, or via `Q.src` directly) agree in `I`.

The `src_eq` law is equality of index *values* in `I`, not of types, so most concrete lenses
discharge it by `rfl`. In general it induces transports in object maps because children live
in fibers over `src ...`.

This file provides identity, composition, extensionality, the coproduct injections
`Lens.inl` / `Lens.inr` (with their lifted forms `Lens.inlULift` / `Lens.inrULift`) and the
copairing `Lens.sumPair`, and the structural-equivalence companion `Lens.Equiv`. See
[`PFunctor.Lens`](../../PFunctor/Lens/Basic.lean) for lenses between unindexed polynomial
functors.

## Main definitions

* `IPFunctor.Lens`: a forward map on positions and a backward map on responses that preserve
  source indices.
* `IPFunctor.Lens.id`, `IPFunctor.Lens.comp`: identity and composition (`∘ₗ`).
* `IPFunctor.Lens.inl`, `IPFunctor.Lens.inr`: the injections into `IPFunctor.sum`.
* `IPFunctor.Lens.inlULift`, `IPFunctor.Lens.inrULift`: the injections into
  `IPFunctor.sumULift`.
* `IPFunctor.Lens.sumPair`: the copairing of two lenses out of a sum.
* `IPFunctor.Lens.Equiv`: an isomorphism in the lens category (`≃ₗ`).

## Main statements

* `IPFunctor.Lens.ext`: two lenses are equal when their position maps agree and their response
  maps agree after transport along that equality.
-/

@[expose] public section

universe uI uJ uA uA₁ uA₂ uA₃ uA₄ uB uB₁ uB₂ uB₃ uB₄

namespace IPFunctor

variable {I : Type uI} {J : Type uJ}

/-- A **lens** between indexed polynomial functors `P Q : IPFunctor I J`: a forward map on
positions, a backward map on responses, and the source-index preservation law `src_eq`. -/
structure Lens (P : IPFunctor.{uI, uJ, uA₁, uB₁} I J) (Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J) where
  /-- Forward map on positions, indexed by the output index `j : J`. -/
  toFunA : ∀ j, P.A j → Q.A j
  /-- Backward map on responses: a `Q`-response at `toFunA j a` pulls back to a `P`-response
  at the original shape `a`. -/
  toFunB : ∀ j a, Q.B j (toFunA j a) → P.B j a
  /-- Source-index preservation: the pulled-back child source agrees with the original. -/
  src_eq : ∀ j a d, P.src j a (toFunB j a d) = Q.src j (toFunA j a) d

namespace Lens

/-- Two indexed lenses are equal when their position maps agree pointwise and
their response maps agree after transport along that position equality. -/
@[ext (iff := false)]
theorem ext {P : IPFunctor.{uI, uJ, uA₁, uB₁} I J}
    {Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J} (l₁ l₂ : Lens P Q)
    (hA : ∀ j a, l₁.toFunA j a = l₂.toFunA j a)
    (hB : ∀ j a, l₁.toFunB j a = (hA j a) ▸ l₂.toFunB j a) : l₁ = l₂ := by
  rcases l₁ with ⟨toFunA₁, toFunB₁, src_eq₁⟩
  rcases l₂ with ⟨toFunA₂, toFunB₂, src_eq₂⟩
  have h : toFunA₁ = toFunA₂ := funext fun j => funext (hA j)
  subst h
  have h' : toFunB₁ = toFunB₂ := funext₂ hB
  subst h'
  rfl

/-- The identity lens. -/
protected def id (P : IPFunctor.{uI, uJ, uA, uB} I J) : Lens P P where
  toFunA _ := id
  toFunB _ _ := id
  src_eq _ _ _ := rfl

/-- Composition of lenses in function-composition order: `l ∘ₗ l'` applies `l'` first,
then `l`. -/
def comp {P : IPFunctor.{uI, uJ, uA₁, uB₁} I J} {Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J}
    {R : IPFunctor.{uI, uJ, uA₃, uB₃} I J} (l : Lens Q R) (l' : Lens P Q) : Lens P R where
  toFunA j := l.toFunA j ∘ l'.toFunA j
  toFunB j a := l'.toFunB j a ∘ l.toFunB j (l'.toFunA j a)
  src_eq j a d := by
    simp [l'.src_eq, l.src_eq]

@[inherit_doc] scoped infixl:75 " ∘ₗ " => IPFunctor.Lens.comp

variable {P : IPFunctor.{uI, uJ, uA₁, uB₁} I J}
  {Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J}
  {R : IPFunctor.{uI, uJ, uA₃, uB₃} I J}
  {S : IPFunctor.{uI, uJ, uA₄, uB₄} I J}

@[simp]
theorem id_comp (f : Lens P Q) : (Lens.id Q) ∘ₗ f = f := rfl

@[simp]
theorem comp_id (f : Lens P Q) : f ∘ₗ (Lens.id P) = f := rfl

theorem comp_assoc (l : Lens R S) (l' : Lens Q R) (l'' : Lens P Q) :
    (l ∘ₗ l') ∘ₗ l'' = l ∘ₗ (l' ∘ₗ l'') := rfl

/-! ## Coproduct injections and copairing

The injections into `IPFunctor.sum` keep each response, and those into `IPFunctor.sumULift`
read it through `ULift.down`; all of them satisfy the source-index law by `rfl`. -/

/-- Left injection lens `P → P.sum Q`. -/
def inl {P : IPFunctor.{uI, uJ, uA₁, uB} I J} {Q : IPFunctor.{uI, uJ, uA₂, uB} I J} :
    Lens P (P.sum Q) where
  toFunA _ := Sum.inl
  toFunB _ _ := id
  src_eq _ _ _ := rfl

/-- Right injection lens `Q → P.sum Q`. -/
def inr {P : IPFunctor.{uI, uJ, uA₁, uB} I J} {Q : IPFunctor.{uI, uJ, uA₂, uB} I J} :
    Lens Q (P.sum Q) where
  toFunA _ := Sum.inr
  toFunB _ _ := id
  src_eq _ _ _ := rfl

/-- Copairing `P.sum Q → R` of two lenses into the same target. -/
def sumPair {P : IPFunctor.{uI, uJ, uA₁, uB} I J} {Q : IPFunctor.{uI, uJ, uA₂, uB} I J}
    (l₁ : Lens P R) (l₂ : Lens Q R) : Lens (P.sum Q) R where
  toFunA j := Sum.elim (l₁.toFunA j) (l₂.toFunA j)
  toFunB j
    | .inl a => l₁.toFunB j a
    | .inr a => l₂.toFunB j a
  src_eq j
    | .inl a => l₁.src_eq j a
    | .inr a => l₂.src_eq j a

@[simp]
theorem sumPair_comp_inl {P : IPFunctor.{uI, uJ, uA₁, uB} I J}
    {Q : IPFunctor.{uI, uJ, uA₂, uB} I J} (l₁ : Lens P R) (l₂ : Lens Q R) :
    sumPair l₁ l₂ ∘ₗ inl = l₁ := rfl

@[simp]
theorem sumPair_comp_inr {P : IPFunctor.{uI, uJ, uA₁, uB} I J}
    {Q : IPFunctor.{uI, uJ, uA₂, uB} I J} (l₁ : Lens P R) (l₂ : Lens Q R) :
    sumPair l₁ l₂ ∘ₗ inr = l₂ := rfl

/-- Left injection lens `P → P.sumULift Q`, lowering the lifted response. -/
def inlULift : Lens P (P.sumULift Q) where
  toFunA _ := Sum.inl
  toFunB _ _ := ULift.down
  src_eq _ _ _ := rfl

/-- Right injection lens `Q → P.sumULift Q`, lowering the lifted response. -/
def inrULift : Lens Q (P.sumULift Q) where
  toFunA _ := Sum.inr
  toFunB _ _ := ULift.down
  src_eq _ _ _ := rfl

/-! ## Equivalence (isomorphism in the lens category) -/

/-- A structural equivalence in the lens category: a pair of lenses that compose to identity
in both directions. -/
@[ext]
structure Equiv (P : IPFunctor.{uI, uJ, uA₁, uB₁} I J) (Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J) where
  /-- The forward lens. -/
  toLens : Lens P Q
  /-- The inverse lens. -/
  invLens : Lens Q P
  /-- Round-trip on `P`. -/
  left_inv : invLens ∘ₗ toLens = Lens.id P
  /-- Round-trip on `Q`. -/
  right_inv : toLens ∘ₗ invLens = Lens.id Q

@[inherit_doc] scoped infix:50 " ≃ₗ " => IPFunctor.Lens.Equiv

namespace Equiv

/-- The identity equivalence on `P`, built from the identity lens in both directions. -/
@[refl]
def refl (P : IPFunctor.{uI, uJ, uA, uB} I J) : P ≃ₗ P where
  toLens := Lens.id P
  invLens := Lens.id P
  left_inv := rfl
  right_inv := rfl

/-- The inverse of an equivalence, swapping the forward and inverse lenses. -/
@[symm]
def symm (e : P ≃ₗ Q) : Q ≃ₗ P where
  toLens := e.invLens
  invLens := e.toLens
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of equivalences, composing the forward and inverse lenses respectively. -/
@[trans]
def trans (e₁ : P ≃ₗ Q) (e₂ : Q ≃ₗ R) : P ≃ₗ R where
  toLens := e₂.toLens ∘ₗ e₁.toLens
  invLens := e₁.invLens ∘ₗ e₂.invLens
  left_inv := by
    rw [comp_assoc]
    rw (occs := [2]) [← comp_assoc]
    simp [e₁.left_inv, e₂.left_inv]
  right_inv := by
    rw [comp_assoc]
    rw (occs := [2]) [← comp_assoc]
    simp [e₁.right_inv, e₂.right_inv]

end Equiv

end Lens

end IPFunctor

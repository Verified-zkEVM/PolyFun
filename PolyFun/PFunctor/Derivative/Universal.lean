/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative
public import PolyFun.PFunctor.Lens.Factorization

/-!
# The universal property of the derivative

A cartesian lens `l : Q * y ⇆ P` identifies, at each position `q` of `Q`, the directions of `P`
at `l q` with the directions of `Q` at `q` and one more, the direction of `y`. The direction of
`P` sent to the direction of `y` is a hole, so `l` gives a lens `Q ⇆ derivative P`, which is
cartesian. Conversely, a cartesian lens `g : Q ⇆ derivative P` gives the cartesian lens that
applies `g` and then plugs the hole, `derivativePlug P ∘ₗ (g ×ₗ Lens.id y)`. The two
constructions are inverse (`PFunctor.Lens.cartesianDerivativeEquiv`): the derivative is the
interface with one hole, up to a unique cartesian lens, and the plug lens is the universal
cartesian lens into `P` from an interface with one more direction.

## Main definitions

* `PFunctor.Lens.holeOf`: the direction that a cartesian lens out of `Q * y` sends to the
  direction of `y`.
* `PFunctor.Lens.factorOf`: the lens to the derivative that a cartesian lens out of `Q * y` gives.
* `PFunctor.Lens.plugOf`: the lens out of `Q * y` that a lens to the derivative gives.
* `PFunctor.Lens.cartesianDerivativeEquiv`: cartesian lenses `Q * y ⇆ P` correspond to
  cartesian lenses `Q ⇆ derivative P`.

## Main statements

* `PFunctor.Lens.plugOf_factorOf`: a cartesian lens out of `Q * y` factors through the plug lens.
* `PFunctor.Lens.factorOf_plugOf`: the factor is unique.
-/

public section

universe uA uB uA₂ uB₂

namespace PFunctor.Lens

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}

/-! ## From a cartesian lens out of `Q * y` to the derivative -/

section Factor

variable (l : Lens (Q * y.{uA₂, uB₂}) P) (hl : l.IsCartesian)

/-- The hole of a cartesian lens out of `Q * y` at `q`: the direction of `P` that it sends to the
direction of `y`. -/
noncomputable def holeOf (q : Q.A) : P.B (l.toFunA (q, PUnit.unit)) :=
  (_root_.Equiv.ofBijective _ (hl.bijective (q, PUnit.unit))).symm (Sum.inr PUnit.unit)

theorem toFunB_holeOf (q : Q.A) :
    l.toFunB (q, PUnit.unit) (holeOf l hl q) = Sum.inr PUnit.unit :=
  _root_.Equiv.ofBijective_apply_symm_apply _ _ _

/-- The hole is the only direction sent to the direction of `y`. -/
theorem eq_holeOf_of_toFunB_eq_inr (q : Q.A) {b : P.B (l.toFunA (q, PUnit.unit))}
    {u : PUnit.{uB₂ + 1}} (h : l.toFunB (q, PUnit.unit) b = Sum.inr u) : b = holeOf l hl q :=
  (hl.bijective _).1 (h.trans (toFunB_holeOf l hl q).symm)

/-- The direction of `Q` that a cartesian lens out of `Q * y` sends a direction other than the
hole to. -/
noncomputable def restOf (q : Q.A) (b : {b : P.B (l.toFunA (q, PUnit.unit)) // b ≠ holeOf l hl q}) :
    Q.B q :=
  (l.toFunB (q, PUnit.unit) b.val).getLeft (by
    cases h : l.toFunB (q, PUnit.unit) b.val with
    | inl => rfl
    | inr u => exact absurd (eq_holeOf_of_toFunB_eq_inr l hl q h) b.property)

theorem inl_restOf (q : Q.A) (b : {b : P.B (l.toFunA (q, PUnit.unit)) // b ≠ holeOf l hl q}) :
    Sum.inl (restOf l hl q b) = l.toFunB (q, PUnit.unit) b.val :=
  Sum.inl_getLeft _ _

/-- The lens to the derivative that a cartesian lens out of `Q * y` gives: the position of `P`
with its hole, and the other directions sent as `l` sends them. -/
@[expose] noncomputable def factorOf : Lens Q (derivative P) where
  toFunA q := ⟨l.toFunA (q, PUnit.unit), holeOf l hl q⟩
  toFunB q := restOf l hl q

theorem factorOf_isCartesian : (factorOf l hl).IsCartesian where
  bijective q := by
    refine ⟨fun b b' h => Subtype.ext ((hl.bijective _).1 ?_), fun x => ?_⟩
    · exact (inl_restOf l hl q b).symm.trans ((congrArg Sum.inl h).trans (inl_restOf l hl q b'))
    · let e := _root_.Equiv.ofBijective _ (hl.bijective (q, PUnit.unit))
      refine ⟨⟨e.symm (Sum.inl x), fun h => Sum.inl_ne_inr (e.symm.injective h)⟩, ?_⟩
      exact Sum.inl_injective ((inl_restOf l hl q _).trans (e.apply_symm_apply _))

end Factor

/-! ## From a lens to the derivative to a lens out of `Q * y` -/

section Plug

variable [∀ a, DecidableEq (P.B a)]

variable (P) in
/-- The lens out of `Q * y` that a lens to the derivative gives: apply it, then plug the hole. -/
@[expose] def plugOf (g : Lens Q (derivative P)) : Lens (Q * y.{uA₂, uB₂}) P :=
  derivativePlug P ∘ₗ (g ×ₗ Lens.id y.{uA₂, uB₂})

theorem plugOf_isCartesian {g : Lens Q (derivative P)} (hg : g.IsCartesian) :
    (plugOf P g).IsCartesian :=
  IsCartesian.comp inferInstance (hg.prodMap (IsCartesian.id _))

/-- The plug of a lens to the derivative sends the hole to the direction of `y`, and each other
direction as the lens sends it. -/
theorem toFunB_plugOf (g : Lens Q (derivative P)) (q : Q.A) (u : PUnit.{uA₂ + 1})
    (b : P.B (g.toFunA q).1) :
    (plugOf P g).toFunB (q, u) b =
      if h : b = (g.toFunA q).2 then Sum.inr PUnit.unit else Sum.inl (g.toFunB q ⟨b, h⟩) := by
  by_cases h : b = (g.toFunA q).2
  · rw [dite_eq_left h]
    change Sum.elim _ _ (dite (b = (g.toFunA q).2) _ _) = _
    simp only [h, ↓reduceDIte]
    rfl
  · rw [dite_eq_right h]
    change Sum.elim _ _ (dite (b = (g.toFunA q).2) _ _) = _
    simp only [h, ↓reduceDIte]
    rfl

/-- **A cartesian lens out of `Q * y` factors through the plug lens.** -/
theorem plugOf_factorOf (l : Lens (Q * y.{uA₂, uB₂}) P) (hl : l.IsCartesian) :
    plugOf P (factorOf l hl) = l := by
  refine Lens.ext _ _ (fun _ => rfl) fun qu => funext fun b => ?_
  obtain ⟨q, u⟩ := qu
  refine (toFunB_plugOf (factorOf l hl) q u b).trans ?_
  change _ = l.toFunB (q, u) b
  by_cases h : b = holeOf l hl q
  · have h' : b = ((factorOf l hl).toFunA q).2 := h
    simp only [h', ↓reduceDIte]
    exact (toFunB_holeOf l hl q).symm
  · have h' : ¬ b = ((factorOf l hl).toFunA q).2 := h
    exact (dite_eq_right h').trans (inl_restOf l hl q ⟨b, h⟩)

theorem holeOf_plugOf (g : Lens Q (derivative P)) (hpl : (plugOf P g).IsCartesian) (q : Q.A) :
    holeOf (plugOf P g) hpl q = (g.toFunA q).2 :=
  (eq_holeOf_of_toFunB_eq_inr (plugOf P g) hpl q (u := PUnit.unit)
    ((toFunB_plugOf g q _ _).trans (dite_eq_left rfl))).symm

/-- **The factor is unique**: the lens to the derivative that `plugOf P g` gives is `g`. -/
theorem factorOf_plugOf (g : Lens Q (derivative P)) (hpl : (plugOf P g).IsCartesian) :
    factorOf (plugOf P g) hpl = g := by
  have key : ∀ q (x : {b : P.B (g.toFunA q).1 // b ≠ holeOf (plugOf P g) hpl q})
      (hx : x.val ≠ (g.toFunA q).2),
      restOf (plugOf P g) hpl q x = g.toFunB q ⟨x.val, hx⟩ := fun q x hx =>
    Sum.inl_injective ((inl_restOf _ hpl q x).trans
      ((toFunB_plugOf g q _ x.val).trans (dite_eq_right hx)))
  obtain ⟨gA, gB⟩ := g
  have hA : (fun q => (⟨(gA q).1, holeOf (plugOf P ⟨gA, gB⟩) hpl q⟩ : P.Idx)) = gA :=
    funext fun q => Sigma.ext rfl (heq_of_eq (holeOf_plugOf _ hpl q))
  refine Lens.ext_heq _ _ hA (Function.hfunext rfl fun q q' hq => ?_)
  cases hq
  refine Function.hfunext (congrArg (fun x : P.Idx => {b : P.B x.1 // b ≠ x.2}) (congrFun hA q))
    fun x x' hx => heq_of_eq ?_
  have hval : x.val = x'.val := by
    have h := congrFun hA q
    revert x x'
    change ∀ (x : {b : P.B (gA q).1 // b ≠ holeOf (plugOf P ⟨gA, gB⟩) hpl q})
      (x' : {b : P.B (gA q).1 // b ≠ (gA q).2}), x ≍ x' → x.val = x'.val
    rw [holeOf_plugOf _ hpl q]
    intro x x' hx
    exact congrArg Subtype.val (eq_of_heq hx)
  refine (key q x (hval ▸ x'.property)).trans (congrArg (gB q) (Subtype.ext hval))

end Plug

/-! ## The correspondence -/

variable [∀ a, DecidableEq (P.B a)]

variable (P Q) in
/-- **The universal property of the derivative.** Cartesian lenses `Q * y ⇆ P` correspond to
cartesian lenses `Q ⇆ derivative P`: a lens of the first kind marks a hole at each position, and
plugging the hole inverts it. -/
noncomputable def cartesianDerivativeEquiv :
    {l : Lens (Q * y.{uA₂, uB₂}) P // l.IsCartesian} ≃
      {g : Lens Q (derivative P) // g.IsCartesian} where
  toFun l := ⟨factorOf l.val l.property, factorOf_isCartesian l.val l.property⟩
  invFun g := ⟨plugOf P g.val, plugOf_isCartesian g.property⟩
  left_inv l := Subtype.ext (plugOf_factorOf l.val l.property)
  right_inv g := Subtype.ext (factorOf_plugOf g.val _)

end PFunctor.Lens

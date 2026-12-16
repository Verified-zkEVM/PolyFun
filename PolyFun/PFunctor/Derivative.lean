/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Cartesian
import PolyFun.PFunctor.Obj
public import ToCslib.Logic.Equiv.SubtypeNe
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Derivatives of polynomial functors

The derivative of a polynomial functor `P` is the polynomial functor of its one-hole contexts. A
position of `PFunctor.derivative P` is a position of `P` together with one of its directions,
the hole. Its directions are the other directions of that position. An element of
`(derivative P).Obj α` is therefore a layer of `P` with the value at one direction missing.

`PFunctor.Obj.unplug` takes the value at a direction out of a layer, and returns the context and
the value. `PFunctor.Obj.plug` puts a value at the hole of a context. Taking a value out takes no
hypothesis. Putting one back compares each direction with the hole, so it takes decidable
equality on directions. Putting a value back is also a lens, `PFunctor.Lens.derivativePlug`, from
`derivative P * y` to `P`.

The derivative satisfies the rules of calculus, each as an equivalence of polynomial functors.
They are the sum rule, the product rule, the rules for a constant, for `y` and for a finite
power, and the chain rule for composition.

## Main definitions

* `PFunctor.derivative`: the derivative of a polynomial functor.
* `PFunctor.Obj.unplug`, `PFunctor.Obj.plug`: take the value at a direction out of a layer, and
  put a value at the hole of a context.
* `PFunctor.Obj.unplugEquiv`: a layer with a marked direction is a one-hole context together
  with the value at the hole.
* `PFunctor.Lens.derivativePlug`: the plug lens from `derivative P * y` to `P`.
* `PFunctor.Equiv.derivativeCongr`: the derivatives of equivalent polynomial functors are
  equivalent.
* `PFunctor.Equiv.derivativeSumEquiv`, `PFunctor.Equiv.derivativeProdEquiv`: the sum rule and
  the product rule.
* `PFunctor.Equiv.derivativeCEquiv`, `PFunctor.Equiv.derivativeYEquiv`,
  `PFunctor.Equiv.derivativeMonomialFinEquiv`: the derivative of a constant is `0`, the
  derivative of `y` is `1`, and the derivative of `A y^(n+1)` is `(A × (n+1)) y^n`.
* `PFunctor.Lens.derivativeComp`: the chain rule as a lens, from a hole in `P ◃ Q` to a hole in
  the outer layer together with a hole in the inner layer at that direction.
* `PFunctor.Equiv.derivativeCompEquiv`: the chain rule as an equivalence.

## Main statements

* `PFunctor.Obj.plug_unplug`, `PFunctor.Obj.unplug_plug`: taking a value out and putting it back
  are inverse.
* `PFunctor.Obj.map_unplug`, `PFunctor.Obj.map_plug`: both commute with mapping a function over
  the layer.
* `PFunctor.Obj.plug_snd_eq_funSplitAt_symm`: at a fixed position and hole, putting a value back
  is the inverse of Mathlib's `Equiv.funSplitAt`.
* `PFunctor.Lens.mapObj_derivativePlug` and the instance
  `PFunctor.Lens.derivativePlug.instIsCartesian`: the plug lens acts on objects as
  `PFunctor.Obj.plug`, and it is cartesian.
* `PFunctor.Lens.derivativeComp_toFunA_bijective` and the instance
  `PFunctor.Lens.derivativeComp.instIsCartesian`: the chain rule lens is a bijection on
  positions and on the directions of each position, with no decidability hypothesis.

## Implementation notes

The directions of the derivative are the subtype `{b // b ≠ hole}`. The definition and the
rules for sums, products, constants, `y` and finite powers therefore take no decidability
hypothesis, and `PFunctor.Obj.unplug` is the restriction of a function to that subtype.
`PFunctor.Obj.plug`, `PFunctor.Lens.derivativePlug` and `PFunctor.Equiv.derivativeCompEquiv`
build a function on all directions from one on the subtype, by comparing each direction with the
hole.

`PFunctor.derivative` carries no reducibility attribute. Instance search does not unfold it, so
`PFunctor.instDecidableEqDerivativeB` states decidable equality of its directions.

The bodies of `PFunctor.derivative`, `PFunctor.Obj.unplug` and `PFunctor.Obj.plug`, and of the
lenses and the equivalences of polynomial functors in this file, are public. Types depend on
what they compute: the type of a direction, and of the value at a direction, mentions a
position. `rfl` and `decide` evaluate them on closed terms. The body of
`PFunctor.Obj.unplugEquiv` is not public. `PFunctor.Obj.unplugEquiv_apply` and
`PFunctor.Obj.unplugEquiv_symm_apply` evaluate it.

The rules are equivalences `≃ₚ` and not equalities: the two sides have different types of
positions. The product rule and the chain rule take their maps on directions from the
complement of a point in a sum type and in a sigma type, in
`ToCslib/Logic/Equiv/SubtypeNe.lean`.

## References

McBride [McB01] and Abbott, Altenkirch, Ghani and McBride [AAGM03]. The derivative and the plug
lens are Example 3.22 of Niu and Spivak [NS24]. See `REFERENCES.md`.
-/

public section

universe u v w uA uB uA₁ uB₁ uA₂ uB₂

namespace PFunctor

/-! ## The derivative -/

/-- The derivative of a polynomial functor: a position is a position of `P` with one of its
directions, the hole, and its directions are the other directions of that position. An element
of `(derivative P).Obj α` is a layer of `P` with the value at the hole missing
(Niu–Spivak Example 3.22). -/
@[expose] def derivative (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => {b : P.B i.1 // b ≠ i.2}⟩

/-- The positions of the derivative are the directions of `P`, each with its position
(Niu–Spivak Exercise 3.25). -/
theorem derivative_A (P : PFunctor.{uA, uB}) : (derivative P).A = P.Idx :=
  rfl

theorem derivative_B (P : PFunctor.{uA, uB}) (i : P.Idx) :
    (derivative P).B i = {b : P.B i.1 // b ≠ i.2} :=
  rfl

/-! ## Taking a value out of a layer and putting it back -/

/-- Equality of the directions of a derivative is decidable when equality of the directions of
`P` is. Putting a value at a hole of `derivative (derivative P)` uses this instance. -/
instance instDecidableEqDerivativeB (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)]
    (i : (derivative P).A) : DecidableEq ((derivative P).B i) :=
  inferInstanceAs (DecidableEq {b : P.B i.1 // b ≠ i.2})

namespace Obj

variable {P : PFunctor.{uA, uB}} {α : Type v} {β : Type w}

/-- Take the value at direction `b` out of a layer: the one-hole context with its hole at `b`,
and the value that was there. -/
@[expose] def unplug (x : P.Obj α) (b : P.B x.fst) : (derivative P).Obj α × α :=
  (.mk ⟨x.fst, b⟩ fun b' => x.snd b'.val, x.snd b)

@[simp]
theorem unplug_snd (x : P.Obj α) (b : P.B x.fst) : (x.unplug b).2 = x.snd b :=
  rfl

@[simp]
theorem unplug_fst_fst (x : P.Obj α) (b : P.B x.fst) : (x.unplug b).1.fst = ⟨x.fst, b⟩ :=
  rfl

@[simp]
theorem unplug_fst_snd (x : P.Obj α) (b : P.B x.fst) (b' : {b' : P.B x.fst // b' ≠ b}) :
    (x.unplug b).1.snd b' = x.snd b'.val :=
  rfl

/-- Taking a value out commutes with mapping a function over the layer. -/
theorem map_unplug (f : α → β) (x : P.Obj α) (b : P.B x.fst) :
    (P.map f x).unplug b = ((derivative P).map f (x.unplug b).1, f (x.unplug b).2) :=
  rfl

variable [∀ a, DecidableEq (P.B a)]

/-- Put the value `v` at the hole of a one-hole context. The result is a layer of `P` that has
`v` at the hole and the context's values at the other directions. Deciding which case a
direction is in compares it with the hole. -/
@[expose] def plug (d : (derivative P).Obj α) (v : α) : P.Obj α :=
  .mk d.fst.1 fun b => if h : b = d.fst.2 then v else d.snd ⟨b, h⟩

@[simp]
theorem plug_fst (d : (derivative P).Obj α) (v : α) : (d.plug v).fst = d.fst.1 :=
  rfl

theorem plug_snd (d : (derivative P).Obj α) (v : α) (b : P.B d.fst.1) :
    (d.plug v).snd b = if h : b = d.fst.2 then v else d.snd ⟨b, h⟩ :=
  rfl

@[simp]
theorem plug_snd_hole (d : (derivative P).Obj α) (v : α) : (d.plug v).snd d.fst.2 = v := by
  simp [plug_snd]

theorem plug_snd_of_ne (d : (derivative P).Obj α) (v : α) {b : P.B d.fst.1} (h : b ≠ d.fst.2) :
    (d.plug v).snd b = d.snd ⟨b, h⟩ := by
  simp [plug_snd, h]

/-- At a fixed position and hole, putting a value back is the inverse of Mathlib's
`Equiv.funSplitAt`, which splits a function into its value at one point and its restriction to
the other points. -/
theorem plug_snd_eq_funSplitAt_symm (d : (derivative P).Obj α) (v : α) :
    (d.plug v).snd = (Equiv.funSplitAt d.fst.2 α).symm (v, d.snd) :=
  funext fun (b : P.B d.fst.1) =>
    (plug_snd d v b).trans (Equiv.funSplitAt_symm_apply d.fst.2 α (v, d.snd) b).symm

/-- Putting back the value that was taken out gives the layer back. -/
@[simp]
theorem plug_unplug (x : P.Obj α) (b : P.B x.fst) : (x.unplug b).1.plug (x.snd b) = x := by
  refine Obj.ext rfl (heq_of_eq (funext fun b' => ?_))
  by_cases h : b' = b
  · rw [h]
    exact plug_snd_hole (x.unplug b).1 (x.snd b)
  · exact plug_snd_of_ne (x.unplug b).1 (x.snd b) h

/-- Taking out the value that was put at the hole gives the context and the value back. -/
@[simp]
theorem unplug_plug (d : (derivative P).Obj α) (v : α) :
    (d.plug v).unplug d.fst.2 = (d, v) :=
  Prod.ext (Obj.ext rfl (heq_of_eq (funext fun b' => plug_snd_of_ne d v b'.property)))
    (plug_snd_hole d v)

/-- Putting a value back commutes with mapping a function over the layer. -/
theorem map_plug (f : α → β) (d : (derivative P).Obj α) (v : α) :
    P.map f (d.plug v) = ((derivative P).map f d).plug (f v) :=
  Obj.ext rfl (heq_of_eq (funext fun (b : P.B d.fst.1) =>
    apply_dite f (b = d.fst.2) (fun _ => v) fun h => d.snd ⟨b, h⟩))

/-- A layer with a marked direction is a one-hole context together with the value at the
hole. The forward map is `PFunctor.Obj.unplug` and the inverse is `PFunctor.Obj.plug`. -/
def unplugEquiv : (Σ x : P.Obj α, P.B x.fst) ≃ (derivative P).Obj α × α where
  toFun x := x.1.unplug x.2
  invFun y := ⟨y.1.plug y.2, y.1.fst.2⟩
  left_inv x := Sigma.ext (plug_unplug x.1 x.2) HEq.rfl
  right_inv y := unplug_plug y.1 y.2

@[simp]
theorem unplugEquiv_apply (x : Σ x : P.Obj α, P.B x.fst) :
    unplugEquiv x = x.1.unplug x.2 := by
  rfl

@[simp]
theorem unplugEquiv_symm_apply (y : (derivative P).Obj α × α) :
    unplugEquiv.symm y = ⟨y.1.plug y.2, y.1.fst.2⟩ := by
  rfl

end Obj

/-! ## The plug lens -/

namespace Lens

/-- The plug lens from `derivative P * y` to `P` (Niu–Spivak Example 3.22 and Exercise 3.23).
On positions it forgets the hole. On directions it sends the hole to the direction of `y`, and
each other direction to itself. Its action on objects is `PFunctor.Obj.plug`
(`PFunctor.Lens.mapObj_derivativePlug`). -/
@[expose] def derivativePlug (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] :
    Lens (derivative P * y.{uA₁, uB₁} : PFunctor.{max uA uB uA₁, max uB uB₁}) P where
  toFunA := fun x => x.1.1
  toFunB := fun x b => if h : b = x.1.2 then .inr PUnit.unit else .inl ⟨b, h⟩

/-- The plug lens is cartesian: the directions of a position of `P` are the directions other
than the hole, together with the hole. -/
instance derivativePlug.instIsCartesian (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] :
    (derivativePlug.{uA, uB, uA₁, uB₁} P).IsCartesian where
  bijective x := by
    refine ⟨fun (b b' : P.B x.1.1) h => ?_, ?_⟩
    · replace h : (if h : b = x.1.2 then Sum.inr PUnit.unit else Sum.inl ⟨b, h⟩ :
          {b : P.B x.1.1 // b ≠ x.1.2} ⊕ PUnit.{uB₁ + 1}) =
        if h : b' = x.1.2 then Sum.inr PUnit.unit else Sum.inl ⟨b', h⟩ := h
      by_cases hb : b = x.1.2 <;> by_cases hb' : b' = x.1.2
      · rw [hb, hb']
      · rw [dite_eq_left hb, dite_eq_right hb'] at h
        exact absurd h Sum.inr_ne_inl
      · rw [dite_eq_right hb, dite_eq_left hb'] at h
        exact absurd h Sum.inl_ne_inr
      · rw [dite_eq_right hb, dite_eq_right hb'] at h
        exact congrArg Subtype.val (Sum.inl.inj h)
    · rintro (b | u)
      · exact ⟨b.val, dite_eq_right b.property⟩
      · exact ⟨x.1.2, dite_eq_left rfl⟩

/-- The plug lens acts on objects as `PFunctor.Obj.plug`: it sends a one-hole context paired
with a value to the layer with the value at the hole. -/
theorem mapObj_derivativePlug {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)] {α : Type v}
    (d : (derivative P).Obj α) (v : α) :
    (derivativePlug.{uA, uB, uA₁, uB₁} P).mapObj
        (Obj.mk (P := (derivative P * y.{uA₁, uB₁} : PFunctor.{max uA uB uA₁, max uB uB₁}))
          (d.fst, PUnit.unit) (Sum.elim d.snd fun _ => v)) =
      d.plug v :=
  Obj.ext rfl (heq_of_eq (funext fun (b : P.B d.fst.1) =>
    apply_dite (Sum.elim d.snd fun _ => v) (b = d.fst.2) (fun _ => Sum.inr PUnit.unit)
      fun h => Sum.inl ⟨b, h⟩))

end Lens

/-! ## The rules of calculus -/

namespace Equiv

/-- The derivatives of equivalent polynomial functors are equivalent. -/
@[expose]
def derivativeCongr {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (e : P ≃ₚ Q) :
    derivative P ≃ₚ derivative Q where
  equivA := _root_.Equiv.sigmaCongr e.equivA e.equivB
  equivB i := (e.equivB i.1).subtypeEquiv fun _ => (e.equivB i.1).injective.ne_iff.symm

theorem derivativeCongr_equivA {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (e : P ≃ₚ Q)
    (i : P.Idx) : (derivativeCongr e).equivA i = ⟨e.equivA i.1, e.equivB i.1 i.2⟩ :=
  rfl

theorem coe_derivativeCongr_equivB {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}}
    (e : P ≃ₚ Q) (i : P.Idx) (b : (derivative P).B i) :
    ((derivativeCongr e).equivB i b).val = e.equivB i.1 b.val :=
  rfl

/-- **The sum rule.** A hole in a layer of `P + Q` is a hole in a layer of `P` or a hole in a
layer of `Q`. -/
@[expose] def derivativeSumEquiv (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) :
    derivative (P + Q : PFunctor.{max uA₁ uA₂, uB}) ≃ₚ
      (derivative P + derivative Q : PFunctor.{max uA₁ uA₂ uB, uB}) where
  equivA := _root_.Equiv.sumSigmaDistrib _
  equivB := fun ⟨x, _⟩ => match x with
    | .inl _ => _root_.Equiv.refl _
    | .inr _ => _root_.Equiv.refl _

theorem derivativeSumEquiv_equivA_inl (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) (a : P.A)
    (b : P.B a) : (derivativeSumEquiv P Q).equivA ⟨.inl a, b⟩ = .inl ⟨a, b⟩ :=
  rfl

theorem derivativeSumEquiv_equivA_inr (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) (a : Q.A)
    (b : Q.B a) : (derivativeSumEquiv P Q).equivA ⟨.inr a, b⟩ = .inr ⟨a, b⟩ :=
  rfl

/-- **The product rule.** A hole in a layer of `P * Q` is a hole in the `P` part with the `Q`
part whole, or a hole in the `Q` part with the `P` part whole. -/
@[expose] def derivativeProdEquiv (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    derivative (P * Q : PFunctor.{max uA₁ uA₂, max uB₁ uB₂}) ≃ₚ
      (derivative P * Q + P * derivative Q :
        PFunctor.{max uA₁ uA₂ uB₁ uB₂, max uB₁ uB₂}) where
  equivA :=
    { toFun := fun x => match x with
        | ⟨(a, a'), .inl b⟩ => .inl (⟨a, b⟩, a')
        | ⟨(a, a'), .inr b'⟩ => .inr (a, ⟨a', b'⟩)
      invFun := fun s => match s with
        | .inl (⟨a, b⟩, a') => ⟨(a, a'), .inl b⟩
        | .inr (a, ⟨a', b'⟩) => ⟨(a, a'), .inr b'⟩
      left_inv := by rintro ⟨⟨a, a'⟩, b | b'⟩ <;> rfl
      right_inv := by rintro (⟨⟨a, b⟩, a'⟩ | ⟨a, ⟨a', b'⟩⟩) <;> rfl }
  equivB := fun x => match x with
    | ⟨(_, _), .inl b⟩ => _root_.Equiv.subtypeNeInl b
    | ⟨(_, _), .inr b'⟩ => _root_.Equiv.subtypeNeInr b'

theorem derivativeProdEquiv_equivA_inl (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂})
    (a : P.A) (a' : Q.A) (b : P.B a) :
    (derivativeProdEquiv P Q).equivA ⟨(a, a'), .inl b⟩ = .inl (⟨a, b⟩, a') :=
  rfl

theorem derivativeProdEquiv_equivA_inr (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂})
    (a : P.A) (a' : Q.A) (b' : Q.B a') :
    (derivativeProdEquiv P Q).equivA ⟨(a, a'), .inr b'⟩ = .inr (a, ⟨a', b'⟩) :=
  rfl

/-- The derivative of a constant is `0`: a constant has no directions, so no holes. -/
@[expose] def derivativeCEquiv (A : Type uA) :
    derivative (C.{uA, uB} A) ≃ₚ (0 : PFunctor.{u, v}) where
  equivA := ⟨fun i => i.2.elim, fun e => e.elim, fun i => i.2.elim, fun e => e.elim⟩
  equivB := fun i => i.2.elim

/-- The derivative of `y` is `1`: the one direction is the hole, and no direction is left. -/
@[expose] def derivativeYEquiv : derivative y.{uA, uB} ≃ₚ (1 : PFunctor.{u, v}) where
  equivA := ⟨fun _ => PUnit.unit, fun _ => ⟨PUnit.unit, PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩
  equivB := fun _ => ⟨fun b => (b.property rfl).elim, fun e => e.elim,
    fun b => (b.property rfl).elim, fun e => e.elim⟩

/-- **The power rule** at a finite arity: the derivative of `A y^(n+1)` is `(A × (n+1)) y^n`.
The hole is one of the `n + 1` directions, and `n` directions are left. -/
@[expose] def derivativeMonomialFinEquiv (A : Type uA) (n : ℕ) :
    derivative (monomial A (Fin (n + 1))) ≃ₚ monomial (A × Fin (n + 1)) (Fin n) where
  equivA := ⟨fun i => (i.1, i.2), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  equivB := fun i => (finSuccAboveEquiv i.2).symm

end Equiv

/-! ## The chain rule -/

namespace Lens

/-- **The chain rule, as a lens.** Take a hole in a layer of `P ◃ Q`, at the inner direction `c`
under the outer direction `u`. It gives a hole at `u` in the outer layer, which keeps the inner
positions at the other outer directions, and a hole at `c` in the inner layer at `u`. The lens
takes no decidability hypothesis. `PFunctor.Equiv.derivativeCompEquiv` is the equivalence with
the same forward map on positions. -/
@[expose] def derivativeComp (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    Lens (derivative (P ◃ Q))
      ((derivative P ◃ Q) * derivative Q : PFunctor.{max uA₁ uA₂ uB₁ uB₂, max uB₁ uB₂}) where
  toFunA := fun x => (⟨⟨x.1.1, x.2.1⟩, fun b => x.1.2 b.val⟩, ⟨x.1.2 x.2.1, x.2.2⟩)
  toFunB := fun x => Sigma.subtypeNeMkOfSum (β := fun u => Q.B (x.1.2 u)) x.2.1 x.2.2

/-- The chain rule lens is a bijection on the directions of each position. -/
instance derivativeComp.instIsCartesian (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    (derivativeComp P Q).IsCartesian where
  bijective := fun ⟨⟨_, f⟩, ⟨u, c⟩⟩ =>
    Sigma.subtypeNeMkOfSum_bijective (β := fun u => Q.B (f u)) u c

/-- The chain rule lens is injective on positions: the outer hole, the inner positions at the
other outer directions and the inner hole determine the position of `P ◃ Q` and its hole. -/
theorem derivativeComp_toFunA_injective (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    Function.Injective (derivativeComp P Q).toFunA := by
  rintro ⟨⟨a, f⟩, ⟨u, c⟩⟩ ⟨⟨a', f'⟩, ⟨u', c'⟩⟩ h
  dsimp only [derivativeComp] at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨h₁₁, h₁₂⟩ := Sigma.mk.inj_iff.mp h₁
  obtain ⟨rfl, hu⟩ := Sigma.mk.inj_iff.mp h₁₁
  obtain rfl := eq_of_heq hu
  have hrest : ∀ b : {b // b ≠ u}, f b.val = f' b.val := fun b => congrFun (eq_of_heq h₁₂) b
  obtain ⟨hfu, hc⟩ := Sigma.mk.inj_iff.mp h₂
  have hf : f = f' := by
    funext b
    by_cases hb : b = u
    · rw [hb]
      exact hfu
    · exact hrest ⟨b, hb⟩
  subst hf
  obtain rfl := eq_of_heq hc
  rfl

end Lens

namespace Equiv

/-- **The chain rule.** A hole in a layer of `P ◃ Q` is a hole in the outer layer together with
a hole in the inner layer at that direction. The outer context keeps the inner positions at the
other outer directions. The forward map on positions is that of `PFunctor.Lens.derivativeComp`.
The inverse rebuilds the inner positions at all outer directions, by comparing each outer
direction with the hole. -/
@[expose] def derivativeCompEquiv (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂})
    [∀ a, DecidableEq (P.B a)] :
    derivative (P ◃ Q) ≃ₚ
      ((derivative P ◃ Q) * derivative Q : PFunctor.{max uA₁ uA₂ uB₁ uB₂, max uB₁ uB₂}) where
  equivA :=
    { toFun := (Lens.derivativeComp P Q).toFunA
      invFun := fun y =>
        ⟨⟨y.1.1.1, fun b => if h : b = y.1.1.2 then y.2.1 else y.1.2 ⟨b, h⟩⟩,
          ⟨y.1.1.2, _root_.cast (congrArg Q.B (dite_eq_left rfl).symm) y.2.2⟩⟩
      left_inv := fun _ => Lens.derivativeComp_toFunA_injective P Q <|
        Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun b => dite_eq_right b.property)))
          (Sigma.ext (dite_eq_left rfl) (cast_heq _ _))
      right_inv := fun _ =>
        Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun b => dite_eq_right b.property)))
          (Sigma.ext (dite_eq_left rfl) (cast_heq _ _)) }
  equivB := fun x =>
    _root_.Equiv.subtypeNeSigmaMk (β := fun u => Q.B (x.1.2 u)) x.2.1 x.2.2

theorem derivativeCompEquiv_equivA (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂})
    [∀ a, DecidableEq (P.B a)] (x : (derivative (P ◃ Q)).A) :
    (derivativeCompEquiv P Q).equivA x = (Lens.derivativeComp P Q).toFunA x :=
  rfl

theorem derivativeCompEquiv_equivB_symm (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂})
    [∀ a, DecidableEq (P.B a)] (x : (derivative (P ◃ Q)).A) :
    ⇑((derivativeCompEquiv P Q).equivB x).symm = (Lens.derivativeComp P Q).toFunB x :=
  rfl

end Equiv

/-- The chain rule lens is a bijection on positions. With
`PFunctor.Lens.derivativeComp.instIsCartesian` this says that the lens is an isomorphism, with
no decidability hypothesis. -/
theorem Lens.derivativeComp_toFunA_bijective (P : PFunctor.{uA₁, uB₁})
    (Q : PFunctor.{uA₂, uB₂}) : Function.Bijective (Lens.derivativeComp P Q).toFunA := by
  classical exact (Equiv.derivativeCompEquiv P Q).equivA.bijective

end PFunctor

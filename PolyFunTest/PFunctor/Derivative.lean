/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative

/-!
# Derivatives of polynomial functors: regression tests

These examples evaluate the derivative, its plugging maps and its rules on small polynomial
functors, by `rfl` and `decide`. The fixtures `P` and `Q` have positions in different universes,
and their direction types have three and two elements.

Examples here fail under each of these changes to `PolyFun.PFunctor.Derivative`:

* a power rule that renumbers the remaining directions in decreasing order;
* no instance `PFunctor.instDecidableEqDerivativeB`;
* an inverse of the chain rule on positions taken from bijectivity;
* decidable equality of directions supplied classically for every polynomial functor;
* a plug lens that does not reduce on closed terms, that has no `IsCartesian` instance, or whose
  `y` shares the universes of the polynomial functor;
* no equation `PFunctor.Obj.unplugEquiv_apply` or `PFunctor.Obj.unplugEquiv_symm_apply`.
-/

@[expose] public section

namespace PFunctor.DerivativeCanary

universe u v

/-- Two positions, three directions at each. -/
abbrev P : PFunctor.{0, 0} := monomial Bool (Fin 3)

/-- Positions in a higher universe, two directions at each. -/
abbrev Q : PFunctor.{1, 0} := ⟨Type, fun _ => Fin 2⟩

/-- Positions `ℕ`, two directions at each. -/
abbrev S : PFunctor.{0, 0} := monomial ℕ (Fin 2)

/-- A layer of `P` with the values `10`, `20`, `30` at its three directions. -/
abbrev layer : P.Obj ℕ := .mk true fun i : Fin 3 => 10 * (i.val + 1)

/-- The one-hole context of `layer` with its hole at direction `1`. -/
abbrev ctx : (derivative P).Obj ℕ := (layer.unplug (1 : Fin 3)).1

/-! ## Taking a value out and putting it back -/

/-! Taking a value out returns the value at the chosen direction, records that direction as the
hole, and keeps the other values. -/

example : (layer.unplug (1 : Fin 3)).2 = 20 := rfl

example : ctx.fst = ⟨true, (1 : Fin 3)⟩ := rfl

example : ctx.snd ⟨(0 : Fin 3), by decide⟩ = 10 := rfl

example : ctx.snd ⟨(2 : Fin 3), by decide⟩ = 30 := rfl

/-! Putting a value back changes the hole and no other direction. -/

example : (ctx.plug 99).snd (1 : Fin 3) = 99 := by decide

example : (ctx.plug 99).snd (0 : Fin 3) = 10 := by decide

example : (ctx.plug 99).snd (2 : Fin 3) = 30 := by decide

/-! Putting back the value that was taken out returns the layer. Putting back another value
does not. -/

example : ctx.plug 20 = layer := Obj.plug_unplug layer (1 : Fin 3)

example : ctx.plug 99 ≠ layer := fun h =>
  absurd (congrArg (fun x : P.Obj ℕ => x.snd (1 : Fin 3)) h) (by decide)

/-! The equivalence returns the hole as the marked direction. Its two equations evaluate it. -/

example : Obj.unplugEquiv ⟨layer, (1 : Fin 3)⟩ = (ctx, 20) := by
  rw [Obj.unplugEquiv_apply]
  rfl

example : (Obj.unplugEquiv.symm (ctx, 99)).2 = (1 : Fin 3) := by
  rw [Obj.unplugEquiv_symm_apply]
  rfl

/-! Taking a value out takes no hypothesis on the polynomial functor. Putting one back takes
decidable equality of directions: without it `Obj.plug` does not elaborate. The second example
fails if an instance supplies that equality for every polynomial functor. -/

example (R : PFunctor.{u, v}) (x : R.Obj ℕ) (b : R.B x.fst) : (x.unplug b).2 = x.snd b := rfl

example (R : PFunctor.{u, v}) (d : (derivative R).Obj ℕ) : d = d := by
  fail_if_success exact (fun _ => rfl) (d.plug 0)
  rfl

example (R : PFunctor.{u, v}) [∀ a, DecidableEq (R.B a)] (d : (derivative R).Obj ℕ) :
    (d.plug 0).snd d.fst.2 = 0 := by
  simp

/-! ## The second derivative

The directions of `derivative P` have decidable equality, so a value goes back into a context
with two holes. This rejects removing `PFunctor.instDecidableEqDerivativeB`. -/

/-- The context of `layer` with holes at directions `1` and `0`. -/
abbrev ctx₂ : (derivative (derivative P)).Obj ℕ := (ctx.unplug ⟨(0 : Fin 3), by decide⟩).1

example : (ctx₂.plug 7).snd ⟨(0 : Fin 3), by decide⟩ = 7 := by decide

example : (ctx₂.plug 7).snd ⟨(2 : Fin 3), by decide⟩ = 30 := by decide

example : ctx₂.plug 10 = ctx := Obj.plug_unplug ctx ⟨(0 : Fin 3), by decide⟩

/-! ## The sum rule

A hole stays in the summand of its layer. `P` and `Q` have positions in different universes. -/

example :
    (Equiv.derivativeSumEquiv P Q).equivA ⟨Sum.inl true, (2 : Fin 3)⟩ =
      Sum.inl ⟨true, (2 : Fin 3)⟩ := by
  rw [Equiv.derivativeSumEquiv_equivA_inl]

example :
    (Equiv.derivativeSumEquiv P Q).equivA ⟨Sum.inr ℕ, (1 : Fin 2)⟩ =
      Sum.inr ⟨ℕ, (1 : Fin 2)⟩ := by
  rw [Equiv.derivativeSumEquiv_equivA_inr]

example :
    (Equiv.derivativeSumEquiv P Q).equivA.symm (Sum.inr ⟨ℕ, (1 : Fin 2)⟩) =
      ⟨Sum.inr ℕ, (1 : Fin 2)⟩ := rfl

/-! The remaining directions are unchanged. -/

example :
    ((Equiv.derivativeSumEquiv P Q).equivB ⟨Sum.inl true, (2 : Fin 3)⟩
      ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ≠ 2)⟩).val = (0 : Fin 3) := rfl

/-! ## The product rule

A hole in the `P` part goes to the first summand, and a hole in the `Q` part to the second. -/

example :
    (Equiv.derivativeProdEquiv P Q).equivA ⟨(true, ℕ), Sum.inl (2 : Fin 3)⟩ =
      Sum.inl (⟨true, (2 : Fin 3)⟩, ℕ) := by
  rw [Equiv.derivativeProdEquiv_equivA_inl]

example :
    (Equiv.derivativeProdEquiv P Q).equivA ⟨(true, ℕ), Sum.inr (1 : Fin 2)⟩ =
      Sum.inr (true, ⟨ℕ, (1 : Fin 2)⟩) := by
  rw [Equiv.derivativeProdEquiv_equivA_inr]

/-! With the hole in the `P` part, a remaining `P` direction stays a `P` direction other than
the hole, and every `Q` direction remains. -/

example :
    (Equiv.derivativeProdEquiv P Q).equivB ⟨(true, ℕ), Sum.inl (2 : Fin 3)⟩
      ⟨Sum.inl (0 : Fin 3), (by decide : (Sum.inl 0 : Fin 3 ⊕ Fin 2) ≠ Sum.inl 2)⟩ =
        Sum.inl ⟨(0 : Fin 3), by decide⟩ := rfl

example :
    (Equiv.derivativeProdEquiv P Q).equivB ⟨(true, ℕ), Sum.inl (2 : Fin 3)⟩
      ⟨Sum.inr (1 : Fin 2), (by decide : (Sum.inr 1 : Fin 3 ⊕ Fin 2) ≠ Sum.inl 2)⟩ =
        Sum.inr (1 : Fin 2) := rfl

/-! With the hole in the `Q` part, every `P` direction remains. -/

example :
    (Equiv.derivativeProdEquiv P Q).equivB ⟨(true, ℕ), Sum.inr (1 : Fin 2)⟩
      ⟨Sum.inl (2 : Fin 3), (by decide : (Sum.inl 2 : Fin 3 ⊕ Fin 2) ≠ Sum.inr 1)⟩ =
        Sum.inl (2 : Fin 3) := rfl

/-! ## Constants, `y` and powers -/

/-! A constant has no position with a hole. The position of `y` with a hole has no direction
left. -/

example : IsEmpty (derivative (C.{0, 0} Bool)).A := ⟨fun i => i.2.elim⟩

example (i : (derivative y.{0, 0}).A) : IsEmpty ((derivative y.{0, 0}).B i) :=
  ⟨fun b => b.property rfl⟩

/-! The two rules reach `0` and `1` in any universes, not only those of the polynomial functor
that is differentiated. -/

example : derivative (C.{0, 0} Bool) ≃ₚ (0 : PFunctor.{2, 1}) := Equiv.derivativeCEquiv Bool

example : derivative y.{0, 0} ≃ₚ (1 : PFunctor.{2, 1}) := Equiv.derivativeYEquiv

/-! The power rule numbers the remaining directions in increasing order. With the hole at `1`
among three directions, directions `0` and `2` become `0` and `1`. These reject a renumbering
that is a bijection but not order preserving. -/

example :
    (Equiv.derivativeMonomialFinEquiv Bool 2).equivA ⟨true, (1 : Fin 3)⟩ = (true, 1) := rfl

example :
    (Equiv.derivativeMonomialFinEquiv Bool 2).equivB ⟨true, (1 : Fin 3)⟩
      ⟨(0 : Fin 3), by decide⟩ = (0 : Fin 2) := by
  decide

example :
    (Equiv.derivativeMonomialFinEquiv Bool 2).equivB ⟨true, (1 : Fin 3)⟩
      ⟨(2 : Fin 3), by decide⟩ = (1 : Fin 2) := by
  decide

/-! ## The chain rule -/

/-- A position of `P ◃ S` with inner positions `10`, `20`, `30`, and a hole at inner direction
`0` under outer direction `1`. -/
abbrev compHole : (derivative (P ◃ S)).A :=
  ⟨⟨true, fun i : Fin 3 => 10 * (i.val + 1)⟩, ⟨(1 : Fin 3), (0 : Fin 2)⟩⟩

/-! The outer hole is the outer direction of the hole. The inner hole lies at the inner
position under that direction. The other inner positions are kept. -/

example : ((Lens.derivativeComp P S).toFunA compHole).1.1 = ⟨true, (1 : Fin 3)⟩ := rfl

example : ((Lens.derivativeComp P S).toFunA compHole).2 = ⟨20, (0 : Fin 2)⟩ := rfl

example : ((Lens.derivativeComp P S).toFunA compHole).1.2 ⟨(2 : Fin 3), by decide⟩ = 30 := rfl

/-! A remaining direction under another outer direction belongs to the outer context. A
remaining direction under the outer hole belongs to the inner context. -/

example :
    (Equiv.derivativeCompEquiv P S).equivB compHole
      ⟨⟨(2 : Fin 3), (0 : Fin 2)⟩, (by decide : (⟨2, 0⟩ : (_ : Fin 3) × Fin 2) ≠ ⟨1, 0⟩)⟩ =
        Sum.inl ⟨⟨(2 : Fin 3), by decide⟩, (0 : Fin 2)⟩ := rfl

example :
    (Equiv.derivativeCompEquiv P S).equivB compHole
      ⟨⟨(1 : Fin 3), (1 : Fin 2)⟩, (by decide : (⟨1, 1⟩ : (_ : Fin 3) × Fin 2) ≠ ⟨1, 0⟩)⟩ =
        Sum.inr ⟨(1 : Fin 2), by decide⟩ := rfl

/-! The inverse on positions puts the inner hole's position back at the outer hole, and
`decide` evaluates it. These reject an inverse taken from bijectivity. -/

example :
    ((Equiv.derivativeCompEquiv P S).equivA.symm
      ((Lens.derivativeComp P S).toFunA compHole)).1.2 (1 : Fin 3) = 20 := by
  decide

example :
    ((Equiv.derivativeCompEquiv P S).equivA.symm
      ((Lens.derivativeComp P S).toFunA compHole)).1.2 (2 : Fin 3) = 30 := by
  decide

/-! The lens is an isomorphism for polynomial functors with no decidable equality. `P` and `Q`
have positions and directions in four different universes. -/

example (P : PFunctor.{0, 1}) (Q : PFunctor.{2, 3}) :
    Function.Bijective (Lens.derivativeComp P Q).toFunA ∧ (Lens.derivativeComp P Q).IsCartesian :=
  ⟨Lens.derivativeComp_toFunA_bijective P Q, inferInstance⟩

/-! ## The plug lens -/

/-! The plug lens sends the hole to the direction of `y`, and another direction to itself. Both
hold by `rfl`. -/

example :
    (Lens.derivativePlug.{0, 0, 0, 0} P).toFunB (⟨true, (1 : Fin 3)⟩, PUnit.unit) (1 : Fin 3) =
      .inr PUnit.unit :=
  rfl

example :
    (Lens.derivativePlug.{0, 0, 0, 0} P).toFunB (⟨true, (1 : Fin 3)⟩, PUnit.unit) (2 : Fin 3) =
      .inl ⟨(2 : Fin 3), by decide⟩ :=
  rfl

/-! The plug lens is cartesian, with the positions and directions of `y` in universes of their
own. -/

example : (Lens.derivativePlug.{0, 0, 1, 2} P).IsCartesian := inferInstance

end PFunctor.DerivativeCanary

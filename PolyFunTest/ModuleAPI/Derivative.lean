/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Derivative

/-!
# The derivative through ordinary imports

`PolyFun.PFunctor.Derivative` makes a body public when a type depends on what it computes. The
first examples elaborate only with those bodies: each states a fact about a direction, or about
the value at a direction, whose type mentions a position computed by `PFunctor.derivative`,
`PFunctor.Obj.plug`, a rule or the plug lens.

The body of `PFunctor.Obj.unplugEquiv` is not public. The last examples fail if it becomes
public, and they fail if one of its two equations is not a `simp` lemma.
-/

universe u v uA uB uA₁ uB₁ uA₂

namespace PolyFunTest.ModuleAPI.Derivative

open PFunctor

/-! ## Public bodies -/

example {P : PFunctor.{uA, uB}} (i : (derivative P).A) (b : (derivative P).B i) : b.val ≠ i.2 :=
  b.property

example {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)] {α : Type v}
    (d : (derivative P).Obj α) (v : α) {b : P.B d.fst.1} (h : b ≠ d.fst.2) :
    (d.plug v).snd b = d.snd ⟨b, h⟩ :=
  Obj.plug_snd_of_ne d v h

example {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}} (a : P.A) (b : P.B a)
    (b' : {b' : P.B a // b' ≠ b}) :
    ((Equiv.derivativeSumEquiv P Q).equivB ⟨.inl a, b⟩ b').val = b'.val :=
  rfl

example {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)] (i : (derivative P).A)
    {b : P.B i.1} (h : b ≠ i.2) :
    (Lens.derivativePlug.{uA, uB, uA₁, uB₁} P).toFunB (i, PUnit.unit) b = .inl ⟨b, h⟩ :=
  dite_eq_right h

/-! ## A body that is not public -/

example {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)] {α : Type v}
    (x : Σ x : P.Obj α, P.B x.fst) : Obj.unplugEquiv x = x.1.unplug x.2 := by
  fail_if_success rfl
  simp

example {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)] {α : Type v}
    (y : (derivative P).Obj α × α) : (Obj.unplugEquiv.symm y).1 = y.1.plug y.2 := by
  fail_if_success rfl
  simp

end PolyFunTest.ModuleAPI.Derivative

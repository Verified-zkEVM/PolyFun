/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Free.Lens

/-!
# Indexed free trees through ordinary imports

`IFreeM.bind` may move the leaf payloads to another universe. Its equations and laws are used at
independent leaf universes, including a continuation whose leaves are types.

Roll bounds unfold to their constructor form, compose across leaf universes, and are reached by
dot notation on `IFreeM` and `FreeM₂`.

Coproducts reduce on their injections, and copairing restricts along them.

A tree lies in the universe of its leaves when the index, shapes and responses are no larger, so
trees nest inside the leaves of trees in one universe.
-/

@[expose] public section

universe uI uA uB v w w'

namespace PolyFunTest.ModuleAPI.IndexedFree

open IPFunctor

section generic

variable {I : Type uI} {P : IPFunctor.Endo.{uI, uA, uB} I} {X : I → Type v}

/-- Lifting the leaves to a larger universe and lowering them again is the identity. -/
example {s : I} (x : IFreeM P X s) :
    (x.bind fun _ y => IFreeM.pure (ULift.up.{w} y)).bind (fun _ y => IFreeM.pure y.down) =
      x := by
  rw [IFreeM.bind_assoc]
  simp

example {α : Type v} {β : Type w} {γ : Type w'} {s t u z : I}
    (x : FreeM₂ P s t α) (f : α → FreeM₂ P t u β) (g : β → FreeM₂ P u z γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) :=
  FreeM₂.bind_assoc x f g

/-! ## Roll bounds -/

example {α : Type v} {β : Type w} {s t u : I}
    {x : FreeM₂ P s t α} {g : α → FreeM₂ P t u β}
    (h₁ : x.IsTotalRollBound 1) (h₂ : ∀ y, (g y).IsTotalRollBound 2) :
    (x.bind g).IsTotalRollBound 3 :=
  FreeM₂.isTotalRollBound_bind h₁ h₂

/-! ## Coproducts and copairing -/

example {P Q : IPFunctor.Endo.{uI, uA, uB} I} {s : I} (a : P.A s) (b : P.B s a) :
    (P.sum Q).src s (.inl a) b = P.src s a b := by
  simp

example {P : IPFunctor.Endo.{uI, uA, uB} I} {Q : IPFunctor.Endo.{uI, uA, w} I} {s : I}
    (a : Q.A s) : (P.sumULift Q).B s (.inr a) = ULift.{uB} (Q.B s a) := by
  simp

example {P Q R : IPFunctor.Endo.{uI, uA, uB} I} (l₁ : Lens P R) (l₂ : Lens Q R) :
    Lens.comp (Lens.sumPair l₁ l₂) Lens.inl = l₁ := by
  simp

end generic

/-! ## A continuation whose leaves are types -/

/-- One request at each Boolean state, whose Boolean answer becomes the next state. It is
reducible, so that `liftBind` trees over it are well typed at the transparency of `simp`. -/
abbrev toggle : IPFunctor.Endo Bool where
  A _ := Unit
  B _ _ := Bool
  src _ _ b := b

/-- Ask once and return the answer. -/
def ask (s : Bool) : IFreeM toggle (fun _ => Bool) s :=
  .liftBind () fun b => .pure b

/-- The answer selects a type, so the leaves move from `Type` to `Type 1`. -/
def askType (s : Bool) : IFreeM toggle (fun _ => Type) s :=
  (ask s).bind fun _ b => .pure (if b then Unit else Empty)

example (s : Bool) : (ask s).IsTotalRollBound 1 := by
  simp [ask]

/-- The type-valued continuation makes no request. -/
example (s : Bool) : (askType s).IsTotalRollBound 1 :=
  IFreeM.isTotalRollBound_bind (n₁ := 1) (n₂ := 0) ⟨Nat.one_pos, fun _ => trivial⟩
    fun _ _ => trivial

/-- Trees nested inside the leaves of trees, as a strategy nests its continuations in its effect
slots, close in one universe. -/
def nestedTrees {I : Type v} (P : Endo.{v, v, v} I) (X : I → Type v) : ℕ → I → Type v
  | 0 => IFreeM P X
  | n + 1 => IFreeM P (nestedTrees P X n)

end PolyFunTest.ModuleAPI.IndexedFree

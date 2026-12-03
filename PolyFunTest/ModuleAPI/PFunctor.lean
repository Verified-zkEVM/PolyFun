/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Basic
import PolyFun.PFunctor.Free.Parallel
import PolyFun.PFunctor.Handler.Free
import PolyFun.PFunctor.Handler.Sum
public import PolyFun.IPFunctor.Basic

/-!
# Ordinary-import canaries for the polynomial-functor API

These examples pin generic laws used by VCVio through ordinary imports, so
their availability does not accidentally depend on imported implementation
bodies.
-/

@[expose] public section

universe u v w uA uB uA₂ uα uβ

namespace PolyFunTest.ModuleAPI.PFunctor

open _root_.PFunctor

-- `Handler.mapTarget` commutes with `Handler.sum` when the summands' positions and the two target
-- monads lie in independent universes. Fails if `mapTarget_sum` or the sum section ties them.
example {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}}
    {m : Type uB → Type v} {n : Type uB → Type w}
    (transform : ∀ {α : Type uB}, m α → n α)
    (left : Handler m P) (right : Handler m Q) :
    Handler.mapTarget transform (Handler.sum left right) =
      Handler.sum (Handler.mapTarget transform left) (Handler.mapTarget transform right) :=
  Handler.mapTarget_sum transform left right

-- `Handler.parallelSeq` runs the left handler before the right one on a joint request, with
-- independent position and monad universes. Its one-sided requests simplify by `simp`. Fails if
-- those universes are tied or the simp lemmas stop firing.
example {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}} {m : Type uB → Type v} [Monad m]
    (left : Handler m P) (right : Handler m Q) (first : P.A) (second : Q.A) :
    Handler.parallelSeq left right (.both first second) =
      (do let a ← left first; let b ← right second; pure (a, b)) :=
  Handler.parallelSeq_both left right first second

example {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}} {m : Type uB → Type v} [Monad m]
    (left : Handler m P) (right : Handler m Q) (first : P.A) (second : Q.A) :
    Handler.parallelSeq left right (.left first) = left first ∧
      Handler.parallelSeq left right (.right second) = right second := by
  simp

-- Free-monad laws at independent value universes: `map_bind`, `liftM_natural` with no
-- `LawfulMonad` hypothesis, and `foldFreeM_bind` with `foldFreeM_lift` in the `(lift a).bind`
-- spelling. Each fails if its universes are tied or it gains a hypothesis.
example {P : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}
    {γ : Type w} (f : β → γ) (program : FreeM P α)
    (next : α → FreeM P β) :
    FreeM.map f (FreeM.bind program next) =
      FreeM.bind program (fun value ↦ FreeM.map f (next value)) := by
  rw [FreeM.map_bind]

example {P : PFunctor.{uA, uB}} {m : Type uB → Type v}
    {n : Type uB → Type w} [Monad m] [Monad n]
    (handler : (position : P.A) → m (P.B position))
    (hom : m →ᵐ n) {X : Type uB} (program : FreeM P X) :
    hom (program.liftM handler) =
      program.liftM (fun position => hom (handler position)) :=
  FreeM.liftM_natural handler hom program

example {P : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} (onValue : α → β)
    (onEffect : (a : P.A) → (P.B a → β) → β) (a : P.A) (cont : P.B a → FreeM P α) :
    FreeM.foldFreeM onValue onEffect ((FreeM.lift a).bind cont) =
      onEffect a fun b => FreeM.foldFreeM onValue onEffect (cont b) := by
  rw [FreeM.foldFreeM_bind, FreeM.foldFreeM_lift]

/-- Object equality works through the public projections at independent universes. -/
example {P : PFunctor.{uA, uB}} {α : Type uα} {x y : P α}
    (shapes : x.fst = y.fst) (children : HEq x.snd y.snd) : x = y := by
  ext
  · exact shapes
  · exact children

/-- Indexed mapping retains each child's source fiber, even when the fibers differ. -/
example {I : Type u} {J : Type v} {P : IPFunctor.{u, v, uA, uB} I J}
    {X : I → Type uα} {Y : I → Type uβ}
    (f : (i : I) → X i → Y i) {j : J} (a : P.A j)
    (children : (b : P.B j a) → X (P.src j a b)) (b : P.B j a) :
    (P.map f (.mk a children)).snd b = f (P.src j a b) (children b) := by
  rw [IPFunctor.map_snd]
  rfl

/-! ### Indexed-sum positions

Positions of `PFunctor.sigma F` are built with `sigma.mk` and taken apart with `sigma.fst`,
`sigma.snd` and the eliminator `sigma.rec`. The constructor has type `(sigma F).A` at every
transparency, so a statement about such a position typechecks under the instance checker without a
local reducibility override on `sigma`. -/

set_option linter.tacticCheckInstances true in
example (P : PFunctor.{0, 0}) (f : (PFunctor.sigma fun _ : Unit => P).A → Nat) (a : P.A) :
    f (PFunctor.sigma.mk () a) = f (PFunctor.sigma.mk () a) := by
  rfl

example {I : Type u} {F : I → PFunctor.{uA, uB}} (i : I) (a : (F i).A) :
    PFunctor.sigma.fst (PFunctor.sigma.mk (F := F) i a) = i ∧
      PFunctor.sigma.snd (PFunctor.sigma.mk (F := F) i a) = a := by
  simp

/-- Eliminating a position by its index and member position. -/
example {I : Type u} {F : I → PFunctor.{uA, uB}} (x : (PFunctor.sigma F).A) :
    PFunctor.sigma.mk (PFunctor.sigma.fst x) (PFunctor.sigma.snd x) = x := by
  induction x using PFunctor.sigma.rec with
  | mk i a => rfl

/-- A sigma-indexed handler answers each member's request with that member's handler. -/
example {I : Type u} {F : I → PFunctor.{uA, u}} {m : Type u → Type v}
    (h : (i : I) → Handler m (F i)) (i : I) (a : (F i).A) :
    Handler.sigma h (PFunctor.sigma.mk i a) = h i a := by
  simp

end PolyFunTest.ModuleAPI.PFunctor

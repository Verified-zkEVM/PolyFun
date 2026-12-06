/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Basic
public import PolyFun.PFunctor.Lens.Basic
public meta import PolyFun.Lint.HandlerApply
import PolyFun.Control.Monad.Support

/-!
# Monadic handlers for polynomial functors

A handler `PFunctor.Handler m q` answers each position `a` of the interface `q` with a computation
`h a : m (q.B a)` in the type constructor `m`. It is the interpretation that `FreeM.liftM` folds
over a program: a handler reaches `FreeM.liftM` through its coercion to a function. The interface
does not depend on machines or dynamical systems. With `m := StateT σ n`, a handler threads one
shared runtime state through every handled position. That ambient state is distinct from the
private operational state of a dynamical system.

A handler is contravariant in its interface and covariant in its target. `Handler.comapLens`
pulls a handler back along a lens: the handler answers a request of the source interface at the
translated request, and the lens translates the answer back. `Handler.mapTarget` changes the
target. Interpreting a program relabelled along a lens is interpreting the original program
through the pulled-back handler (`PFunctor.Handler.liftM_mapLens`, in
`PolyFun/PFunctor/Handler/Free.lean`).

## Main definitions

* `PFunctor.Handler`: a handler, one computation in `m` per position of `q`.
* `PFunctor.Handler.equivFun`: a handler is the same data as its answer function.
* `PFunctor.Handler.mapTarget`: postcompose every answer by a map of type constructors.
* `PFunctor.Handler.comapLens`: pull a handler back along a lens.
* `PFunctor.Handler.Stateful`: a handler in `StateT S m`, which threads a state `S`.
* `PFunctor.Handler.sigma`: combine handlers of a family into a handler of its indexed coproduct.
* `PFunctor.Handler.CongrUnder`: a handler that does not distinguish continuations agreeing on the
  allowed answers.

## Main statements

* `PFunctor.Handler.comapLens_comp`: pulling back along a composite lens pulls back along each
  lens in turn.
* `PFunctor.Handler.mapTarget_comapLens`: a change of target that commutes with `Functor.map`
  commutes with pulling back.
* `PFunctor.Handler.congrUnder_of_canReturn`: a handler whose possible answers are all allowed
  satisfies `CongrUnder`.
-/

@[expose] public section

universe u v w uA uA' uI

namespace PFunctor

/-- A **handler** for the interface `q`: a monadic choice of direction at each
position (a Kleisli section of `q`). With `m := Id` this is an ordinary
dependent choice of one direction at every position, while a probabilistic
monad gives a randomized choice. -/
structure Handler (m : Type u → Type v) (q : PFunctor.{uA, u}) : Type (max uA v) where
  /-- The computation answering each position. Write `h a` for `h.toFun a`. -/
  toFun : (a : q.A) → m (q.B a)

namespace Handler

section Coercion

variable {m : Type u → Type v} {q : PFunctor.{uA, u}}

/-- A handler applies like the function of its answers. The coercion is the projection itself, so
`h a` is indexed by the interface `q` alone. A `DFunLike` instance would also index it by the domain
`q.A` and by the answer family, which `simp` does not match at a literal interface. -/
instance instCoeFun : CoeFun (Handler m q) (fun _ => (a : q.A) → m (q.B a)) where
  coe := toFun

run_meta Lean.Meta.registerCoercion ``toFun (some { numArgs := 3, coercee := 2, type := .coeFun })

initialize_simps_projections Handler (toFun → apply)

/-- Handlers with equal answers at every position are equal. -/
@[ext] protected theorem ext {f g : Handler m q} (h : ∀ a, f a = g a) : f = g := by
  cases f
  cases g
  exact congrArg mk (funext h)

@[simp] theorem mk_apply (f : (a : q.A) → m (q.B a)) (a : q.A) :
    (mk f : Handler m q) a = f a := rfl

theorem coe_injective : Function.Injective (toFun : Handler m q → _) :=
  fun _ _ h => Handler.ext (congrFun h)

@[simp] theorem coe_inj {f g : Handler m q} : ⇑f = ⇑g ↔ f = g :=
  coe_injective.eq_iff

protected theorem congr_fun {f g : Handler m q} (h : f = g) (a : q.A) : f a = g a := h ▸ rfl

/-- A handler is the same data as its answer function. -/
def equivFun : Handler m q ≃ ((a : q.A) → m (q.B a)) where
  toFun h := h
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivFun_apply (h : Handler m q) : equivFun h = ⇑h := rfl

@[simp] theorem equivFun_symm_apply (f : (a : q.A) → m (q.B a)) : equivFun.symm f = ⟨f⟩ := rfl

end Coercion

/-- Postcompose every answer computation of a handler by a polymorphic map
between target type constructors. No monad laws are needed for this basic
change-of-target operation. -/
def mapTarget {m : Type u → Type v} {n : Type u → Type w}
    {q : PFunctor.{uA, u}} (transform : ∀ {α : Type u}, m α → n α)
    (handler : PFunctor.Handler m q) : PFunctor.Handler n q where
  toFun position := transform (handler position)

@[simp, grind =] theorem mapTarget_apply {m : Type u → Type v} {n : Type u → Type w}
    {q : PFunctor.{uA, u}} (transform : ∀ {α : Type u}, m α → n α)
    (handler : PFunctor.Handler m q) (position : q.A) :
    mapTarget transform handler position = transform (handler position) :=
  rfl

@[simp, grind =] theorem mapTarget_id {m : Type u → Type v}
    {q : PFunctor.{uA, u}} (handler : PFunctor.Handler m q) :
    mapTarget (fun computation => computation) handler = handler :=
  rfl

theorem mapTarget_mapTarget {m : Type u → Type v} {n : Type u → Type w}
    {o : Type u → Type uI} {q : PFunctor.{uA, u}}
    (second : ∀ {α : Type u}, n α → o α)
    (first : ∀ {α : Type u}, m α → n α)
    (handler : PFunctor.Handler m q) :
    mapTarget second (mapTarget first handler) =
      mapTarget (fun computation => second (first computation)) handler :=
  rfl

/-! ## Pulling a handler back along a lens -/

section comapLens

variable {m : Type u → Type v} [Functor m] {P : PFunctor.{uA, u}} {Q : PFunctor.{uI, u}}

/-- Pull a handler back along a lens. A request `a` of `P` is answered by `handler` at the
request `l.toFunA a` of `Q`, and the answer is translated back by `l.toFunB a`. -/
def comapLens (handler : PFunctor.Handler m Q) (l : Lens P Q) : PFunctor.Handler m P where
  toFun a := l.toFunB a <$> handler (l.toFunA a)

@[simp, grind =] theorem comapLens_apply (handler : PFunctor.Handler m Q) (l : Lens P Q)
    (a : P.A) : comapLens handler l a = l.toFunB a <$> handler (l.toFunA a) :=
  rfl

/-- Pulling a handler back along the identity lens returns the handler. -/
@[simp] theorem comapLens_id [LawfulFunctor m] (handler : PFunctor.Handler m P) :
    comapLens handler (Lens.id P) = handler := by
  ext a
  exact id_map (handler a)

/-- Pulling a handler back along a composite lens pulls it back along each lens in turn. -/
theorem comapLens_comp [LawfulFunctor m] {R : PFunctor.{uA', u}}
    (handler : PFunctor.Handler m R) (l₂ : Lens Q R) (l₁ : Lens P Q) :
    comapLens handler (l₂ ∘ₗ l₁) = comapLens (comapLens handler l₂) l₁ := by
  ext a
  exact comp_map (l₂.toFunB (l₁.toFunA a)) (l₁.toFunB a)
    (handler (l₂.toFunA (l₁.toFunA a)))

/-- Changing the target by a map that commutes with `Functor.map` commutes with pulling back
along a lens. -/
theorem mapTarget_comapLens {n : Type u → Type w} [Functor n]
    (transform : ∀ {α : Type u}, m α → n α)
    (htransform : ∀ {α β : Type u} (f : α → β) (x : m α),
      transform (f <$> x) = f <$> transform x)
    (handler : PFunctor.Handler m Q) (l : Lens P Q) :
    mapTarget transform (comapLens handler l) = comapLens (mapTarget transform handler) l := by
  ext a
  exact htransform _ _

end comapLens

/-- An effectful stateful handler for `q`: on each position it reads a state,
performs effects in `m`, and returns a direction together with the next state.

`Stateful m S q` is an abbreviation for `Handler (StateT S m) q` and adds no data or laws.
At `m := Id` it is a pure Mealy machine that reads a position `a` and outputs a direction in
`q.B a`. `PFunctor.Responder.equivStateful` is an equivalence between these handlers and
responders with states `S`. -/
abbrev Stateful (m : Type u → Type v) (S : Type u)
    (q : PFunctor.{uA, u}) :=
  Handler (StateT S m) q

/-- Combine monadic handlers for an indexed family into a handler for its
indexed coproduct. -/
def sigma {I : Type uI} {P : I → PFunctor.{uA, u}} {m : Type u → Type v}
    (f : (i : I) → PFunctor.Handler m (P i)) : PFunctor.Handler m (PFunctor.sigma P) where
  toFun a := f (PFunctor.sigma.fst a) (PFunctor.sigma.snd a)

@[simp]
theorem sigma_apply {I : Type uI} {P : I → PFunctor.{uA, u}} {m : Type u → Type v}
    (f : (i : I) → PFunctor.Handler m (P i)) (i : I) (a : (P i).A) :
    sigma f (PFunctor.sigma.mk i a) = f i a :=
  rfl

/-! ## Handlers that respect allowed answers -/

section CongrUnder

variable {m : Type u → Type v} {q : PFunctor.{uA, u}}

/-- `handler.CongrUnder allows`: at every position, binding the handler's answer into two
continuations that agree on the answers that `allows` accepts gives the same computation. In a
monad with `WeaklyLawfulMonadAttach`, a handler satisfies it when every answer it can return is
allowed (`Handler.congrUnder_of_canReturn`). -/
def CongrUnder [Bind m] (handler : Handler m q) (allows : ∀ position, q.B position → Prop) :
    Prop :=
  ∀ position {γ : Type u} (f g : q.B position → m γ),
    (∀ direction, allows position direction → f direction = g direction) →
      handler position >>= f = handler position >>= g

/-- A handler whose possible answers are all allowed does not distinguish continuations that agree
on the allowed answers. -/
theorem congrUnder_of_canReturn [Monad m] [LawfulMonad m] [MonadAttach m]
    [WeaklyLawfulMonadAttach m] (handler : Handler m q) {allows : ∀ position, q.B position → Prop}
    (h : ∀ position direction, MonadAttach.CanReturn (handler position) direction →
      allows position direction) :
    handler.CongrUnder allows :=
  fun position _ _ _ hfg => MonadAttach.bind_congr_of_canReturn _ fun direction hdirection =>
    hfg direction (h position direction hdirection)

/-- Every handler satisfies `CongrUnder` when every answer is allowed: continuations that agree on
all answers are equal. -/
theorem congrUnder_true [Bind m] (handler : Handler m q) : handler.CongrUnder fun _ _ => True :=
  fun _ _ _ _ hfg => congrArg _ (funext fun direction => hfg direction trivial)

end CongrUnder

end Handler

end PFunctor

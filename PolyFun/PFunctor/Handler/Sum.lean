/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler
public import PolyFun.PFunctor.Free.Basic

/-!
# Handlers for binary sums of interfaces

`Handler.sum f g` answers the positions of `P + Q` by routing left positions to `f` and right
positions to `g`. `Handler.sumLift` first lifts each handler into a shared target monad.
Interpreting a free program through a sum handler routes each request by its summand: a
program over `P`, relabelled into `P + Q` along `Lens.inl`, is interpreted by the left handler
alone (`liftM_sum_mapLens_inl`), and symmetrically on the right. The general fact behind these
laws is `Handler.liftM_mapLens` for lawful monads, with `sum_comapLens_inl`: pulling a sum handler
back along an injection gives that component. Coproduct injections return the response
unchanged, so their specialized laws need only `Monad`. Changing the target monad acts on
each component handler (`mapTarget_sum`).

## Main definitions

* `PFunctor.Handler.sum`: route the positions of `P + Q` to a handler for `P` or for `Q`.
* `PFunctor.Handler.sumLift`: the sum after lifting both handlers into a shared target monad.

## Main statements

* `PFunctor.Handler.sum_comapLens_inl`: pulling a sum handler back along the left injection gives
  the left handler.
* `PFunctor.Handler.liftM_sum_mapLens_inl`, `PFunctor.Handler.liftM_sum_mapLens_inr`: a program
  relabelled into one summand is interpreted by that summand's handler alone.
* `PFunctor.Handler.mapTarget_sum`: changing the target acts on each component handler.

## Implementation notes

`f + g` is notation for `Handler.sum f g` through the instance `Handler.instHAdd`, and `simp`
rewrites it to `sum` (`add_def`). Because `Handler` is a structure, the instance is keyed on it
and leaves the pointwise addition of plain functions alone. When `P = Q` and the answer computations
`m (P.B a)` have an addition, `f + g` at an expected function type `(a : P.A) → m (P.B a)` is
the pointwise sum of the answers: the elaborator coerces the summands first.
-/

@[expose] public section

universe u v w uA uA₁ uA₂

namespace PFunctor

namespace Handler

variable {P : PFunctor.{uA₁, u}} {Q : PFunctor.{uA₂, u}} {m : Type u → Type v}

/-- Route the positions of `P + Q` to a handler for `P` or a handler for `Q`. -/
def sum (f : Handler m P) (g : Handler m Q) : Handler m (P + Q : PFunctor.{max uA₁ uA₂, u}) where
  toFun
  | .inl a => f a
  | .inr b => g b

/-- `f + g` is the sum handler `Handler.sum f g` of `f : Handler m P` and `g : Handler m Q`. -/
instance instHAdd :
    HAdd (Handler m P) (Handler m Q) (Handler m (P + Q : PFunctor.{max uA₁ uA₂, u})) where
  hAdd := sum

/-- `f + g` is the sum handler. `simp` rewrites it to `sum f g`, whose lemmas then apply. -/
@[simp] theorem add_def (f : Handler m P) (g : Handler m Q) : f + g = sum f g := rfl

/-- The sum handler `f + g` answers a left position with `f`. -/
@[grind =] theorem add_inl (f : Handler m P) (g : Handler m Q) (a : P.A) :
    (f + g) (.inl a) = f a := rfl

/-- The sum handler `f + g` answers a right position with `g`. -/
@[grind =] theorem add_inr (f : Handler m P) (g : Handler m Q) (b : Q.A) :
    (f + g) (.inr b) = g b := rfl

/-- The sum handler answers a left position with the left handler. -/
@[simp] theorem sum_inl (f : Handler m P) (g : Handler m Q) (a : P.A) :
    sum f g (.inl a) = f a := rfl

/-- The sum handler answers a right position with the right handler. -/
@[simp] theorem sum_inr (f : Handler m P) (g : Handler m Q) (b : Q.A) :
    sum f g (.inr b) = g b := rfl

/-- Pulling a sum handler back along the left injection gives the left handler. -/
@[simp] theorem sum_comapLens_inl [Functor m] [LawfulFunctor m] (f : Handler m P)
    (g : Handler m Q) : (sum f g).comapLens Lens.inl = f := by
  ext a
  exact id_map (f a)

/-- Pulling a sum handler back along the right injection gives the right handler. -/
@[simp] theorem sum_comapLens_inr [Functor m] [LawfulFunctor m] (f : Handler m P)
    (g : Handler m Q) : (sum f g).comapLens Lens.inr = g := by
  ext b
  exact id_map (g b)

/-- Changing the target monad acts independently on both component handlers. -/
theorem mapTarget_sum {n : Type u → Type w} (transform : ∀ {α : Type u}, m α → n α)
    (f : Handler m P) (g : Handler m Q) :
    mapTarget transform (sum f g) = sum (mapTarget transform f) (mapTarget transform g) := by
  ext operation
  cases operation <;> rfl

section SumLift

variable {n : Type u → Type w} {r : Type u → Type uA} [MonadLiftT m r] [MonadLiftT n r]

/-- `Handler.sum` after lifting both handlers into a shared target monad. -/
def sumLift (f : Handler m P) (g : Handler n Q) : Handler r (P + Q : PFunctor.{max uA₁ uA₂, u}) :=
  sum (mapTarget (fun {α} (x : m α) => (monadLift x : r α)) f)
    (mapTarget (fun {α} (x : n α) => (monadLift x : r α)) g)

/-- The lifted sum handler is the sum of the two handlers, each mapped into the shared target
monad by `monadLift`. -/
theorem sumLift_def (f : Handler m P) (g : Handler n Q) :
    sumLift (r := r) f g =
      sum (mapTarget (fun {α} (x : m α) => (monadLift x : r α)) f)
        (mapTarget (fun {α} (x : n α) => (monadLift x : r α)) g) :=
  rfl

/-- The lifted sum handler answers a left position with the left handler's answer, lifted into
the shared target monad. -/
@[simp] theorem sumLift_inl (f : Handler m P) (g : Handler n Q) (a : P.A) :
    sumLift (r := r) f g (.inl a) = (monadLift (f a) : r _) := rfl

/-- The lifted sum handler answers a right position with the right handler's answer, lifted into
the shared target monad. -/
@[simp] theorem sumLift_inr (f : Handler m P) (g : Handler n Q) (b : Q.A) :
    sumLift (r := r) f g (.inr b) = (monadLift (g b) : r _) := rfl

/-- Pulling the lifted sum handler back along the left injection gives the left handler, lifted
into the shared target monad. -/
@[simp] theorem sumLift_comapLens_inl [Functor r] [LawfulFunctor r] (f : Handler m P)
    (g : Handler n Q) :
    (sumLift (r := r) f g).comapLens Lens.inl =
      mapTarget (fun {α} (x : m α) => (monadLift x : r α)) f :=
  sum_comapLens_inl _ _

/-- Pulling the lifted sum handler back along the right injection gives the right handler,
lifted into the shared target monad. -/
@[simp] theorem sumLift_comapLens_inr [Functor r] [LawfulFunctor r] (f : Handler m P)
    (g : Handler n Q) :
    (sumLift (r := r) f g).comapLens Lens.inr =
      mapTarget (fun {α} (x : n α) => (monadLift x : r α)) g :=
  sum_comapLens_inr _ _

end SumLift

/-! ### Requests against the sum

The constructor-form routing equations hold by definition; the `lift` forms need the monad's
right unit law and are not `simp` lemmas, since `simp` derives them from `FreeM.liftM_lift`
and `sum_inl` / `sum_inr`. -/

section Monad

variable [Monad m] {α : Type u}

/-- Interpreting a node at a left position through a sum handler runs the left handler and then
interprets the continuation at its answer. -/
theorem liftM_sum_liftBind_inl (f : Handler m P) (g : Handler m Q) (a : P.A)
    (k : (P + Q : PFunctor.{max uA₁ uA₂, u}).B (.inl a) →
      FreeM (P + Q : PFunctor.{max uA₁ uA₂, u}) α) :
    (FreeM.liftBind (P := (P + Q : PFunctor.{max uA₁ uA₂, u})) (.inl a) k).liftM
        (sum f g) =
      f a >>= fun d => (k d).liftM (sum f g) :=
  rfl

/-- Interpreting a node at a right position through a sum handler runs the right handler and
then interprets the continuation at its answer. -/
theorem liftM_sum_liftBind_inr (f : Handler m P) (g : Handler m Q) (b : Q.A)
    (k : (P + Q : PFunctor.{max uA₁ uA₂, u}).B (.inr b) →
      FreeM (P + Q : PFunctor.{max uA₁ uA₂, u}) α) :
    (FreeM.liftBind (P := (P + Q : PFunctor.{max uA₁ uA₂, u})) (.inr b) k).liftM
        (sum f g) =
      g b >>= fun d => (k d).liftM (sum f g) :=
  rfl

/-- Interpreting a single request at a left position through a sum handler gives the left
handler's answer to it. -/
theorem liftM_sum_lift_inl [LawfulMonad m] (f : Handler m P) (g : Handler m Q) (a : P.A) :
    (FreeM.lift (P := (P + Q : PFunctor.{max uA₁ uA₂, u})) (.inl a)).liftM (sum f g) = f a := by
  simp

/-- Interpreting a single request at a right position through a sum handler gives the right
handler's answer to it. -/
theorem liftM_sum_lift_inr [LawfulMonad m] (f : Handler m P) (g : Handler m Q) (b : Q.A) :
    (FreeM.lift (P := (P + Q : PFunctor.{max uA₁ uA₂, u})) (.inr b)).liftM (sum f g) = g b := by
  simp

/-! ### Relabelled programs

A program over one summand, relabelled into the sum along `Lens.inl` or `Lens.inr`, is
interpreted by the handler of that summand. The `_eq_of_apply` forms need only the handler's
values on the relevant injection, not its shape as a `sum`. -/

/-- Interpreting a program relabelled along `Lens.inl` through a handler that agrees with `f` on
left positions is interpreting the original program through `f`. -/
theorem liftM_mapLens_inl_eq_of_apply (h : Handler m (P + Q : PFunctor.{max uA₁ uA₂, u}))
    (f : Handler m P) (hf : ∀ a, h (.inl a) = f a) (x : FreeM P α) :
    (x.mapLens Lens.inl).liftM h = x.liftM f := by
  induction x with
  | pure _ => rfl
  | lift_bind a next ih =>
      change (h (.inl a) >>= fun answer => ((next answer).mapLens Lens.inl).liftM h) =
        (f a >>= fun answer => (next answer).liftM f)
      rw [hf a]
      exact congrArg (fun k => f a >>= k) (funext ih)

/-- Interpreting a program relabelled along `Lens.inr` through a handler that agrees with `g` on
right positions is interpreting the original program through `g`. -/
theorem liftM_mapLens_inr_eq_of_apply (h : Handler m (P + Q : PFunctor.{max uA₁ uA₂, u}))
    (g : Handler m Q) (hg : ∀ b, h (.inr b) = g b) (x : FreeM Q α) :
    (x.mapLens Lens.inr).liftM h = x.liftM g := by
  induction x with
  | pure _ => rfl
  | lift_bind a next ih =>
      change (h (.inr a) >>= fun answer => ((next answer).mapLens Lens.inr).liftM h) =
        (g a >>= fun answer => (next answer).liftM g)
      rw [hg a]
      exact congrArg (fun k => g a >>= k) (funext ih)

/-- Interpreting a program relabelled along `Lens.inl` through `sum f g` is interpreting the
original program through `f`. -/
theorem liftM_sum_mapLens_inl (f : Handler m P) (g : Handler m Q) (x : FreeM P α) :
    (x.mapLens Lens.inl).liftM (sum f g) = x.liftM f :=
  liftM_mapLens_inl_eq_of_apply _ _ (fun _ => rfl) x

/-- Interpreting a program relabelled along `Lens.inr` through `sum f g` is interpreting the
original program through `g`. -/
theorem liftM_sum_mapLens_inr (f : Handler m P) (g : Handler m Q) (x : FreeM Q α) :
    (x.mapLens Lens.inr).liftM (sum f g) = x.liftM g :=
  liftM_mapLens_inr_eq_of_apply _ _ (fun _ => rfl) x

end Monad

section SumLiftLaws

variable {n : Type u → Type w} {r : Type u → Type uA} [Monad r] [MonadLiftT m r]
  [MonadLiftT n r] {α : Type u}

/-- Interpreting a program relabelled along `Lens.inl` through `sumLift f g` is interpreting the
original program through `f`, with its answers lifted into the shared target monad. -/
theorem liftM_sumLift_mapLens_inl (f : Handler m P) (g : Handler n Q) (x : FreeM P α) :
    (x.mapLens Lens.inl).liftM (sumLift (r := r) f g) =
      x.liftM (mapTarget (fun {α} (y : m α) => (monadLift y : r α)) f) :=
  liftM_mapLens_inl_eq_of_apply _ _ (fun _ => rfl) x

/-- Interpreting a program relabelled along `Lens.inr` through `sumLift f g` is interpreting the
original program through `g`, with its answers lifted into the shared target monad. -/
theorem liftM_sumLift_mapLens_inr (f : Handler m P) (g : Handler n Q) (x : FreeM Q α) :
    (x.mapLens Lens.inr).liftM (sumLift (r := r) f g) =
      x.liftM (mapTarget (fun {α} (y : n α) => (monadLift y : r α)) g) :=
  liftM_mapLens_inr_eq_of_apply _ _ (fun _ => rfl) x

end SumLiftLaws

end Handler

end PFunctor

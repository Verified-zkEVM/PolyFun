/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Stateful
public import PolyFun.PFunctor.Handler.Sum

/-!
# Combinators for stateful handlers

A product state can arise in several ways. The choice determines which components a request
can read or update.

* With `sum f g`, the request tag chooses one handler and its state component. With
  `sigma f`, the request index chooses an entry in a dependent family of states. Other
  components retain their current values until a request selects them.
* With `flatten h`, a single request can use both components. Its outer `StateT` action sees
  the first, its base `StateT` action the second. `run_flatten` turns the nested result
  `((value, outer), inner)` into `(value, (outer, inner))`.
* With `extend h aux`, the original handler sees only its own state. The auxiliary component
  may record the answer and state change of each request. Forgetting that component after
  a run recovers the original computation (`run_extend_map_fst`). `extendLeft` places it first.

`fixSnd h t₀` supplies `t₀` anew at each request. If a request reads a value written there
by an earlier request, resetting it can change the answer. For a passive component added by
`extend`, resetting recovers the base handler (`fixSnd_extend`).

`mapBase outer inner` interprets the free requests made by `inner` using `outer` and retains
the state of `inner`. The run equation `run_mapBase` also lets the caller perform that
interpretation on the free program produced by the entire inner run.

For a user-defined change of state, `run_map_eq_of_apply_map_eq` lifts a one-request equation
to all programs. When the equation holds on an invariant, use `Stateful.IsProjection` from
`PolyFun.PFunctor.Handler.Stateful.Projection`.

## Main definitions

* `PFunctor.Handler.Stateful.mapBase`: interpret the base free monad through an outer handler.
* `PFunctor.Handler.Stateful.sum`: two stateful handlers on `P + Q` with a product state.
* `PFunctor.Handler.Stateful.sigma`: a family of stateful handlers on `PFunctor.sigma P` with a
  dependent product state.
* `PFunctor.Handler.Stateful.flatten`: a handler over a stateful base as one product state.
* `PFunctor.Handler.Stateful.extend`, `PFunctor.Handler.Stateful.extendLeft`: add a passive
  auxiliary state component.
* `PFunctor.Handler.Stateful.fixSnd`: supply a fixed second state component before every
  request.

## Main statements

* `PFunctor.Handler.Stateful.run_map_eq_of_apply_map_eq`: a state projection that commutes with
  every request commutes with every run.
* `PFunctor.Handler.Stateful.run_mapBase`: running through `mapBase` runs the inner handler, then
  interprets the result through the outer one.
* `PFunctor.Handler.Stateful.run_flatten`: running through a flattened handler is running the
  nested handler.
* `PFunctor.Handler.Stateful.run_extend_map_fst`: the auxiliary component is passive.
* `PFunctor.Handler.Stateful.fixSnd_extend`: resetting a passive auxiliary component before every
  request recovers the base handler.
-/

@[expose] public section

universe u v uA uA'

namespace PFunctor

namespace Handler

namespace Stateful

variable {m : Type u → Type v} {S S₁ S₂ T : Type u}
variable {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u}}

/-! ### State projections -/

/-- A state projection that commutes with every request commutes with every run: if answering
`a` from `s` under `h₁` and then projecting the state equals answering under `h₂` from
`proj s`, the same holds for whole programs. -/
theorem run_map_eq_of_apply_map_eq [Monad m] [LawfulMonad m]
    (h₁ : Stateful m S₁ P) (h₂ : Stateful m S₂ P) (proj : S₁ → S₂)
    (hproj : ∀ a s, Prod.map _root_.id proj <$> (h₁ a).run s = (h₂ a).run (proj s)) {α : Type u} :
    ∀ (x : FreeM P α) (s : S₁), Prod.map _root_.id proj <$> h₁.run x s = h₂.run x (proj s)
  | .pure a, s => by simp
  | .liftBind a k, s => by
    rw [run_liftBind, run_liftBind, map_bind, ← hproj a s, bind_map_left]
    exact bind_congr fun r => run_map_eq_of_apply_map_eq h₁ h₂ proj hproj (k r.1) r.2

/-- Discarding the final states gives equal value computations in `m`. The one-step hypothesis
still compares successor states, since those states determine later answers. -/
theorem fst_map_run_eq_of_apply_map_eq [Monad m] [LawfulMonad m]
    (h₁ : Stateful m S₁ P) (h₂ : Stateful m S₂ P) (proj : S₁ → S₂)
    (hproj : ∀ a s, Prod.map _root_.id proj <$> (h₁ a).run s = (h₂ a).run (proj s)) {α : Type u}
    (x : FreeM P α) (s : S₁) :
    Prod.fst <$> h₁.run x s = Prod.fst <$> h₂.run x (proj s) := by
  rw [← run_map_eq_of_apply_map_eq h₁ h₂ proj hproj x s, Functor.map_map]
  rfl

/-- If erasing the state of each step gives exactly the original free request, erasing the
final state recovers the whole free program, including its requests. -/
theorem fst_map_run_eq_self (h : Stateful (FreeM P) S P)
    (hh : ∀ a s, Prod.fst <$> (h a).run s = FreeM.lift a) {α : Type u} :
    ∀ (x : FreeM P α) (s : S), Prod.fst <$> h.run x s = x
  | .pure a, s => by simp
  | .liftBind a k, s => by
    rw [run_liftBind, map_bind, FreeM.liftBind_eq, FreeM.bind_eq_bind, ← hh a s,
      bind_map_left]
    exact bind_congr fun r => fst_map_run_eq_self h hh (k r.1) r.2

/-! ### Changing the base monad -/

/-- Interpret the base free monad of a stateful handler through an outer handler. -/
def mapBase [Monad m] (outer : Handler m Q) (inner : Stateful (FreeM Q) S P) :
    Stateful m S P where
  toFun a := StateT.mk fun s => ((inner a).run s).liftM outer

/-- Answering a request through `mapBase outer inner` runs the inner handler at the state and
interprets the resulting free program through the outer handler. -/
@[simp] theorem mapBase_apply_run [Monad m] (outer : Handler m Q)
    (inner : Stateful (FreeM Q) S P) (a : P.A) (s : S) :
    (mapBase outer inner a).run s = ((inner a).run s).liftM outer := rfl

/-- Running a program through the inner handler and interpreting the result through the outer
handler is running it through the composite. -/
theorem run_mapBase [Monad m] [LawfulMonad m] (outer : Handler m Q)
    (inner : Stateful (FreeM Q) S P) {α : Type u} :
    ∀ (x : FreeM P α) (s : S), (inner.run x s).liftM outer = (mapBase outer inner).run x s
  | .pure a, s => by simp
  | .liftBind a k, s => by
    rw [run_liftBind, run_liftBind, FreeM.liftM_bind, mapBase_apply_run]
    exact bind_congr fun r => run_mapBase outer inner (k r.1) r.2

/-! ### Product states -/

/-- Run two stateful handlers on the two summands of `P + Q`, each on its own component of a
product state. -/
def sum [Functor m] (f : Stateful m S P) (g : Stateful m T Q) :
    Stateful m (S × T) (P + Q : PFunctor.{max uA uA', u}) where
  toFun
  | .inl a => StateT.mk fun st => Prod.map _root_.id (·, st.2) <$> (f a).run st.1
  | .inr b => StateT.mk fun st => Prod.map _root_.id (st.1, ·) <$> (g b).run st.2

/-- The sum handler answers a left request with the left handler on the first state
component and leaves the second component unchanged. -/
@[simp] theorem sum_inl_run [Functor m] (f : Stateful m S P) (g : Stateful m T Q)
    (a : P.A) (st : S × T) :
    (sum f g (.inl a)).run st = Prod.map _root_.id (·, st.2) <$> (f a).run st.1 := rfl

/-- The sum handler answers a right request with the right handler on the second state
component and leaves the first component unchanged. -/
@[simp] theorem sum_inr_run [Functor m] (f : Stateful m S P) (g : Stateful m T Q)
    (b : Q.A) (st : S × T) :
    (sum f g (.inr b)).run st = Prod.map _root_.id (st.1, ·) <$> (g b).run st.2 := rfl

/-- Run an indexed family of stateful handlers on the indexed sum, each member on its own
component of a dependent product state. -/
def sigma {I : Type u} [DecidableEq I] [Functor m] {P : I → PFunctor.{uA, u}} {S : I → Type u}
    (f : (i : I) → Stateful m (S i) (P i)) :
    Stateful m ((i : I) → S i) (PFunctor.sigma P) where
  toFun x := StateT.mk fun s =>
    Prod.map _root_.id (Function.update s (PFunctor.sigma.fst x)) <$>
      (f (PFunctor.sigma.fst x) (PFunctor.sigma.snd x)).run (s (PFunctor.sigma.fst x))

/-- The product handler answers a request at member `i` with the `i`-th handler on the `i`-th
state component and updates only that component. -/
@[simp] theorem sigma_mk_run {I : Type u} [DecidableEq I] [Functor m] {P : I → PFunctor.{uA, u}}
    {S : I → Type u} (f : (i : I) → Stateful m (S i) (P i)) (i : I) (a : (P i).A)
    (s : (i : I) → S i) :
    (sigma f (PFunctor.sigma.mk i a)).run s =
      Prod.map _root_.id (Function.update s i) <$> (f i a).run (s i) :=
  rfl

/-- Reassociate a stateful handler over a stateful base into one product state; the outer state
is the first component. -/
def flatten [Monad m] (h : Stateful (StateT T m) S P) : Stateful m (S × T) P where
  toFun a := StateT.mk fun st =>
    (fun r : (P.B a × S) × T => (r.1.1, (r.1.2, r.2))) <$> ((h a).run st.1).run st.2

/-- Answering a request through a flattened handler runs the handler at the first state
component and its stateful base at the second, and reassociates the result. -/
@[simp] theorem flatten_apply_run [Monad m] (h : Stateful (StateT T m) S P) (a : P.A)
    (st : S × T) :
    (flatten h a).run st =
      (fun r : (P.B a × S) × T => (r.1.1, (r.1.2, r.2))) <$> ((h a).run st.1).run st.2 := rfl

/-- Flattening a handler that ignores the outer state runs the inner handler and reinserts the
outer state. -/
theorem flatten_lift_apply_run [Monad m] [LawfulMonad m] (h : Stateful m T P) (a : P.A)
    (st : S × T) :
    (flatten (Stateful.lift (S := S) h) a).run st =
      (fun r : P.B a × T => (r.1, (st.1, r.2))) <$> (h a).run st.2 := by
  simp [Stateful.lift, StateT.run_lift, Functor.map_map]

/-- Running a program through a flattened handler is running it through the nested handler
and reassociating the final states. -/
theorem run_flatten [Monad m] [LawfulMonad m] (h : Stateful (StateT T m) S P) {α : Type u} :
    ∀ (x : FreeM P α) (st : S × T),
      (flatten h).run x st =
        (fun r : (α × S) × T => (r.1.1, (r.1.2, r.2))) <$> ((h.run x st.1).run st.2)
  | .pure a, st => by simp
  | .liftBind a k, st => by
    rw [run_liftBind, run_liftBind, flatten_apply_run, StateT.run_bind, map_bind, bind_map_left]
    exact bind_congr fun r => run_flatten h (k r.1.1) (r.1.2, r.2)

/-! ### Auxiliary state components -/

/-- Record auxiliary state on the right. After a step returns, `aux` receives the query, old
base state, answer, new base state and old auxiliary value. Only the recorder sees the auxiliary
value, so even an accumulating log can be dropped from the final result. -/
def extend [Monad m] (h : Stateful m S P) (aux : (a : P.A) → S → P.B a → S → T → T) :
    Stateful m (S × T) P where
  toFun a := StateT.mk fun st => do
    let r ← (h a).run st.1
    pure (r.1, (r.2, aux a st.1 r.1 r.2 st.2))

/-- Answering a request through `extend h aux` answers it with `h` on the first state component
and updates the auxiliary second component with `aux`. -/
@[simp] theorem extend_apply_run [Monad m] (h : Stateful m S P)
    (aux : (a : P.A) → S → P.B a → S → T → T) (a : P.A) (st : S × T) :
    (extend h aux a).run st =
      (h a).run st.1 >>= fun r => pure (r.1, (r.2, aux a st.1 r.1 r.2 st.2)) := rfl

/-- Extend a stateful handler with a passive auxiliary component on the left. -/
def extendLeft [Monad m] (h : Stateful m S P) (aux : (a : P.A) → S → P.B a → S → T → T) :
    Stateful m (T × S) P where
  toFun a := StateT.mk fun ts => do
    let r ← (h a).run ts.2
    pure (r.1, (aux a ts.2 r.1 r.2 ts.1, r.2))

/-- Answering a request through `extendLeft h aux` answers it with `h` on the second state
component and updates the auxiliary first component with `aux`. -/
@[simp] theorem extendLeft_apply_run [Monad m] (h : Stateful m S P)
    (aux : (a : P.A) → S → P.B a → S → T → T) (a : P.A) (ts : T × S) :
    (extendLeft h aux a).run ts =
      (h a).run ts.2 >>= fun r => pure (r.1, (aux a ts.2 r.1 r.2 ts.1, r.2)) := rfl

/-- The auxiliary component is passive: forgetting it after a run gives the base run. -/
theorem run_extend_map_fst [Monad m] [LawfulMonad m] (h : Stateful m S P)
    (aux : (a : P.A) → S → P.B a → S → T → T) {α : Type u} (x : FreeM P α) (s : S) (t : T) :
    Prod.map _root_.id Prod.fst <$> (extend h aux).run x (s, t) = h.run x s :=
  run_map_eq_of_apply_map_eq (extend h aux) h Prod.fst
    (fun a st => by simp [Functor.map_map]) x (s, t)

/-- The left auxiliary component is passive: forgetting it after a run gives the base run. -/
theorem run_extendLeft_map_snd [Monad m] [LawfulMonad m] (h : Stateful m S P)
    (aux : (a : P.A) → S → P.B a → S → T → T) {α : Type u} (x : FreeM P α) (s : S) (t : T) :
    Prod.map _root_.id Prod.snd <$> (extendLeft h aux).run x (t, s) = h.run x s :=
  run_map_eq_of_apply_map_eq (extendLeft h aux) h Prod.snd
    (fun a ts => by simp [Functor.map_map]) x (t, s)

/-- Answer every request from `(s, t₀)` and retain its answer and next `S`. Each later request
receives `t₀` again. To recover the full run when the second component stays fixed, see
`run_fixSnd_of_snd_invariant` in `PolyFun.PFunctor.Handler.Stateful.Projection`. -/
def fixSnd [Functor m] (h : Stateful m (S × T) P) (t₀ : T) : Stateful m S P where
  toFun a := StateT.mk fun s => Prod.map _root_.id Prod.fst <$> (h a).run (s, t₀)

/-- Answering a request through `fixSnd h t₀` runs `h` from the state paired with `t₀` and keeps
the first component of the final state. -/
@[simp] theorem fixSnd_apply_run [Functor m] (h : Stateful m (S × T) P) (t₀ : T) (a : P.A)
    (s : S) :
    (fixSnd h t₀ a).run s = Prod.map _root_.id Prod.fst <$> (h a).run (s, t₀) := rfl

/-- Fixing a passive component recovers the base handler for any choice of its initial value.
The auxiliary update may change that value on every request. -/
@[simp] theorem fixSnd_extend [Monad m] [LawfulMonad m] (h : Stateful m S P)
    (aux : (a : P.A) → S → P.B a → S → T → T) (t₀ : T) :
    fixSnd (extend h aux) t₀ = h := by
  ext a : 1
  refine StateT.ext fun s => ?_
  simp [Functor.map_map]

end Stateful

end Handler

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Sum
public import ToCslib.Control.Monad.Iterate
import ToCslib.Data.PFunctor.Free.Loops

/-!
# Silent calls

A program over `P + y` makes calls of two kinds: calls to `P`, and calls to the silent summand
`PFunctor.y`, whose one position has the unit as its one answer. A silent call carries no
information. A machine can still use it to mark a step of its own, such as one iteration of a
loop. `Handler.silent` answers it with the unit, and `Handler.eraseSilent P` interprets a program
over `P + y` as the program over `P` that keeps the calls to `P` and drops the silent ones.

A handler of `P` beside `Handler.silent` is `handler.sum Handler.silent`, which answers `P` by the
handler and the silent summand with the unit. Handling a program over `P + y` with it is handling
the program's erasure with the handler of `P` (`Handler.liftM_sum_silent`). Erasure undoes the
relabelling along `Lens.inl` (`Handler.liftM_mapLens_inl_eraseSilent`). It also removes the silent
call after each step of the loops `List.foldlM`, `List.findSomeM?` and `Nat.iterateM`: the erased
loop runs the erased steps. `Handler.thenTick` follows each answer of a free handler with a call. A
free handler relabelled into `P + y` and followed by the silent call erases to the handler
(`Handler.eraseSilent_comp_thenTick`). Beside `Handler.silent` on the silent summand of the source,
it erases to the handler after erasure (`Handler.eraseSilent_comp_sum_silent_thenTick`).

## Main definitions

* `PFunctor.Handler.silent`: the handler of `y` that returns the unit.
* `PFunctor.Handler.eraseSilent`: the free handler of `P + y` that keeps the calls to `P` and
  answers the silent calls with the unit.
* `PFunctor.Handler.thenTick`: a free handler followed by a call after each answer.

## Main statements

* `PFunctor.Handler.comp_eraseSilent`: a handler after erasure is the handler beside
  `Handler.silent`.
* `PFunctor.Handler.liftM_sum_silent`: handling with a handler beside `Handler.silent` is handling
  the erased program.
* `PFunctor.Handler.liftM_mapLens_inl_eraseSilent`: erasure undoes the relabelling along
  `Lens.inl`.
* `PFunctor.Handler.eraseSilent_comp_thenTick`: erasure undoes the relabelling along `Lens.inl`
  and the silent call after each answer of a free handler.
* `PFunctor.Handler.eraseSilent_comp_sum_silent_thenTick`: the same for a free handler beside
  `Handler.silent`, which erases to the handler after erasure.
* `PFunctor.Handler.liftM_eraseSilent_foldlM`, `PFunctor.Handler.liftM_eraseSilent_findSomeM?`,
  `PFunctor.Handler.liftM_eraseSilent_iterateM`: erasure removes the silent call after each step of
  a loop.
-/

@[expose] public section

universe u v uA w uA₂ uB₂ uA₃ uB₃

namespace PFunctor

namespace Handler

variable {m : Type u → Type v}

/-- The handler of the silent interface `y`: every call returns the unit. -/
def silent [Pure m] : Handler m y.{uA, u} where
  toFun _ := pure PUnit.unit

@[simp] theorem silent_apply [Pure m] (position : y.{uA, u}.A) :
    (silent : Handler m y.{uA, u}) position = pure PUnit.unit := rfl

variable (P : PFunctor.{uA, u})

/-- The free handler of `P + y` that keeps every call to `P` and answers every silent call with the
unit: it erases the silent calls of a program. -/
def eraseSilent : Handler (FreeM P) (P + y.{uA, u}) :=
  (Handler.id P).sum silent

variable {P}

@[simp] theorem eraseSilent_inl (position : P.A) :
    eraseSilent P (.inl position) = FreeM.lift position := rfl

@[simp] theorem eraseSilent_inr (position : y.{uA, u}.A) :
    eraseSilent P (.inr position) = FreeM.pure PUnit.unit := rfl

/-- A handler of `P` after erasure is the same handler beside `Handler.silent`. -/
theorem comp_eraseSilent [Monad m] [LawfulMonad m] (handler : Handler m P) :
    handler.comp (eraseSilent P) = handler.sum silent := by
  ext (position | position)
  · exact FreeM.liftM_lift handler position
  · rfl

/-- Handling a program over `P + y` with a handler of `P` beside `Handler.silent` is handling its
erasure with the handler of `P`. -/
theorem liftM_sum_silent [Monad m] [LawfulMonad m] (handler : Handler m P) {α : Type u}
    (x : FreeM (P + y.{uA, u}) α) :
    x.liftM (handler.sum silent) = (x.liftM (eraseSilent P)).liftM handler := by
  rw [← comp_eraseSilent, liftM_comp]

/-- Erasure undoes the relabelling of a program over `P` along `Lens.inl`. -/
@[simp] theorem liftM_mapLens_inl_eraseSilent {α : Type u} (x : FreeM P α) :
    (x.mapLens (Lens.inl (Q := y.{uA, u}))).liftM (eraseSilent P) = x :=
  (liftM_sum_mapLens_inl _ _ x).trans (FreeM.liftM_lift_eq_self x)

/-- Erasure removes the silent call after a step. -/
theorem liftM_eraseSilent_bind_tick {α : Type u} (x : FreeM (P + y.{uA, u}) α) :
    (x.bind fun value => (FreeM.lift (P := P + y.{uA, u}) (.inr PUnit.unit)).bind fun _ =>
      FreeM.pure value).liftM (eraseSilent P) = x.liftM (eraseSilent P) := by
  simp only [FreeM.bind_eq_bind, FreeM.liftM_bind, FreeM.liftM_lift]
  exact (congrArg _ (funext fun _ => pure_bind _ _)).trans (bind_pure _)

/-- Answer each request with the program of `impl`, then make the call `tick`, ignore its answer
and return the answer of `impl`. -/
def thenTick {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}} (impl : Handler (FreeM R) Q)
    (tick : R.A) : Handler (FreeM R) Q where
  toFun position := (impl position).bind fun direction =>
    (FreeM.lift tick).bind fun _ => FreeM.pure direction

@[simp] theorem thenTick_apply {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
    (impl : Handler (FreeM R) Q) (tick : R.A) (position : Q.A) :
    impl.thenTick tick position = (impl position).bind fun direction =>
      (FreeM.lift tick).bind fun _ => FreeM.pure direction := rfl

/-- A free handler relabelled into `P + y`, followed by the silent call after each answer, erases
to the handler. -/
theorem eraseSilent_comp_thenTick {Q : PFunctor.{uA₂, u}} (impl : Handler (FreeM P) Q) :
    (eraseSilent P).comp ((impl.mapTarget fun x => x.mapLens (Lens.inl (Q := y.{uA, u}))).thenTick
      (.inr PUnit.unit)) = impl := by
  ext position
  rw [comp_apply, thenTick_apply, liftM_eraseSilent_bind_tick, mapTarget_apply,
    liftM_mapLens_inl_eraseSilent]

/-- Relabel a free handler of `Q` into `P + y`, put `Handler.silent` beside it on the silent summand
of `Q + y`, and follow each answer by the silent call. The result erases to the handler after
erasure: both answer a call to `Q` with the handler, and a silent call with the unit. -/
theorem eraseSilent_comp_sum_silent_thenTick {Q : PFunctor.{uA₂, u}}
    (impl : Handler (FreeM P) Q) :
    (eraseSilent P).comp (((impl.mapTarget fun x => x.mapLens (Lens.inl (Q := y.{uA, u}))).sum
      (silent : Handler (FreeM (P + y.{uA, u})) y.{uA₂, u})).thenTick (.inr PUnit.unit)) =
      impl.comp (eraseSilent Q) := by
  ext (position | position)
  · rw [comp_apply, comp_apply, thenTick_apply, sum_inl, liftM_eraseSilent_bind_tick,
      mapTarget_apply, liftM_mapLens_inl_eraseSilent, eraseSilent_inl, FreeM.liftM_lift]
  · rfl

/-- Erasing a monadic left fold whose steps each end with a silent call runs the erased steps. -/
theorem liftM_eraseSilent_foldlM {σ : Type u} {ε : Type w} (step : σ → ε → FreeM (P + y.{uA, u}) σ)
    (init : σ) (list : List ε) :
    (list.foldlM (fun acc head => (step acc head).bind fun acc' =>
      (FreeM.lift (P := P + y.{uA, u}) (.inr PUnit.unit)).bind fun _ => FreeM.pure acc')
        init).liftM (eraseSilent P) =
      list.foldlM (fun acc head => (step acc head).liftM (eraseSilent P)) init := by
  rw [FreeM.liftM_foldlM]
  exact congrArg (fun f => list.foldlM f init)
    (funext fun acc => funext fun head => liftM_eraseSilent_bind_tick (step acc head))

/-- Erasing a monadic search whose failed steps each end with a silent call runs the erased steps.
-/
theorem liftM_eraseSilent_findSomeM? {β : Type u} {ε : Type u}
    (step : ε → FreeM (P + y.{uA, u}) (Option β)) (list : List ε) :
    (list.findSomeM? fun head => (step head).bind fun found =>
      found.elim ((FreeM.lift (P := P + y.{uA, u}) (.inr PUnit.unit)).bind fun _ =>
        FreeM.pure none) fun value => FreeM.pure (some value)).liftM (eraseSilent P) =
      list.findSomeM? fun head => (step head).liftM (eraseSilent P) := by
  rw [(FreeM.isMonadHom_liftM (eraseSilent P)).map_listFindSomeM?]
  refine congrArg (fun f => list.findSomeM? f) (funext fun head => ?_)
  simp only [Function.comp_apply, FreeM.bind_eq_bind, FreeM.liftM_bind]
  refine (congrArg _ (funext fun found => ?_)).trans (bind_pure _)
  cases found with
  | none =>
      simp only [Option.elim_none, FreeM.liftM_bind, FreeM.liftM_lift]
      exact pure_bind _ _
  | some value => rfl

/-- Erasing a repeated step that ends with a silent call repeats the erased step. -/
theorem liftM_eraseSilent_iterateM {σ : Type u} (step : σ → FreeM (P + y.{uA, u}) σ) (count : ℕ)
    (init : σ) :
    (Nat.iterateM count (fun value => (step value).bind fun value' =>
      (FreeM.lift (P := P + y.{uA, u}) (.inr PUnit.unit)).bind fun _ => FreeM.pure value')
        init).liftM (eraseSilent P) =
      Nat.iterateM count (fun value => (step value).liftM (eraseSilent P)) init := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Nat.iterateM_succ, Nat.iterateM_succ, FreeM.liftM_bind, ih]
      exact congrArg _ (funext fun value => liftM_eraseSilent_bind_tick (step value))

end Handler

end PFunctor

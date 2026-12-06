/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import ToCslib.Control.Monad.Iterate

/-!
# Runs as iterations of one step

A `DynComputation` run against a handler can be read one step at a time. `stutterStep handler`
moves a state that exposes a query to its successor at the handler's answer, and leaves a returned
state where it is. Iterating it `n` times with `Nat.iterateM` and reading off the returned value
with `result?` is the `n`-query run `runWith handler n` (`map_result?_iterateM_stutterStep`), in
every lawful monad. The handled-program theorem for `runWith`
(`runWith_eq_map_some_liftM_of_behavior_eq`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Bounded.lean`) therefore also holds for the iteration.
Suppose the run returns within `n` queries on every branch of allowed answers, and the handler
satisfies `Handler.CongrUnder` for those answers. Then `n` steps give the handled program. Under
the same condition on the handler, every result of the iteration is reachable by allowed answers
(`ReachableUnder`) from its starting state. The iteration has the shape of a bounded loop such as
`Cslib.OracleComp.iterate` in cslib-frontier, which has the same recursion as `Nat.iterateM`.

`result?` is the optional readout of a state. `stutterStep` is the step against a monadic handler,
so the state must live in the universe of the interface's directions. Two pure steps sit beside
it. `DynComputation.stepD`, in `PolyFun/Realizability/Machine.lean`, answers each query with a
fixed direction, for a state in any universe; where the universes agree it is `stutterStep` in `Id`
(`stepD_eq_stutterStep`). `closedStutterStep`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Bounded.lean`, is the case of the closed interface `y`
(`closedStutterStep_eq_stutterStep`).

## Main definitions

* `PFunctor.DynSystem.DynComputation.result?`: the value a state returns, or `none` at a query.
* `PFunctor.DynSystem.DynComputation.stutterStep`: one step against a handler, which leaves a
  returned state unchanged.

## Main statements

* `PFunctor.DynSystem.DynComputation.map_result?_iterateM_stutterStep`: `n` steps read off by
  `result?` are the `n`-query run `runWith handler n`.
* `PFunctor.DynSystem.DynComputation.Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep`:
  for a machine that implements `program` and returns within `n` allowed queries, `n` steps from the
  initial state of `input` give the handled program `program input`, with its result wrapped in
  `some`.
* `PFunctor.DynSystem.DynComputation.exists_iterateM_stutterStep_eq_val_map`: every result of the
  iteration is reachable by allowed answers from the starting state.
-/

@[expose] public section

universe u v uA uB uα uβ

namespace PFunctor

namespace DynSystem.DynComputation

/-! ## The returned value of a state -/

section Result

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-- The value that `state` returns, or `none` when `state` exposes a query. -/
def result? (M : DynComputation.{u} p α β) (state : M.State) : Option β :=
  (M.view state).getLeft?

theorem result?_return (M : DynComputation.{u} p α β) {state : M.State} {value : β}
    (hview : M.view state = Sum.inl value) : M.result? state = some value := by
  simp [result?, hview]

theorem result?_query (M : DynComputation.{u} p α β) {state : M.State} {position : p.A}
    {next : p.B position → M.State} (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.result? state = none := by
  simp [result?, hview]

end Result

/-! ## One step against a handler -/

section Step

variable {q : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} {m : Type uB → Type v}

/-- One step of a run against `handler`. A state that exposes a query moves to its successor at
the handler's answer. A returned state stays where it is, so that a run of a fixed number of steps
keeps its returned state. -/
def stutterStep [Pure m] [Functor m] (M : DynComputation.{uB} q α β) (handler : Handler m q)
    (state : M.State) : m M.State :=
  (M.view state).elim (fun _ => pure state) fun query => query.2 <$> handler query.1

@[simp] theorem stutterStep_return [Pure m] [Functor m] (M : DynComputation.{uB} q α β)
    (handler : Handler m q) {state : M.State} {value : β}
    (hview : M.view state = Sum.inl value) : M.stutterStep handler state = pure state := by
  simp [stutterStep, hview]

theorem stutterStep_query [Pure m] [Functor m] (M : DynComputation.{uB} q α β)
    (handler : Handler m q) {state : M.State} {position : q.A} {next : q.B position → M.State}
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.stutterStep handler state = next <$> handler position := by
  simp [stutterStep, hview]

/-- Over the closed interface `y`, `closedStutterStep` is `stutterStep` in `Id` against the
handler that gives the only answer. -/
theorem closedStutterStep_eq_stutterStep {α : Type uα} {β : Type uβ}
    (M : DynComputation.{uB} y.{uA, uB} α β) (state : M.State) :
    M.closedStutterStep state = M.stutterStep (m := Id) ⟨fun _ => PUnit.unit⟩ state := by
  cases hview : M.view state with
  | inl value =>
      rw [M.closedStutterStep_return state value hview, M.stutterStep_return _ hview]
      rfl
  | inr query =>
      rcases query with ⟨position, next⟩
      rw [M.closedStutterStep_query state position next hview, M.stutterStep_query _ hview]
      rfl

/-! ## Reachability along the iteration -/

variable [Monad m] [LawfulMonad m] {allows : ∀ position, q.B position → Prop}

/-- Let `handler` not distinguish continuations that agree on the allowed answers. Then one step
from a state reachable by allowed answers lands in a state reachable by allowed answers: the step
factors through the subtype of reachable states. -/
theorem exists_stutterStep_eq_val_map (M : DynComputation.{uB} q α β) (handler : Handler m q)
    (hhandler : handler.CongrUnder allows) {source state : M.State}
    (hreach : M.ReachableUnder allows source state) :
    ∃ y : m {target // M.ReachableUnder allows source target},
      M.stutterStep handler state = Subtype.val <$> y := by
  classical
  cases hview : M.view state with
  | inl value => exact ⟨pure ⟨state, hreach⟩, by rw [M.stutterStep_return handler hview, map_pure]⟩
  | inr query =>
      rcases query with ⟨position, next⟩
      refine ⟨(fun direction => if hdirection : allows position direction then
        ⟨next direction, hreach.tail hview direction hdirection⟩ else ⟨state, hreach⟩) <$>
          handler position, ?_⟩
      rw [M.stutterStep_query handler hview, ← comp_map, map_eq_bind_pure_comp,
        map_eq_bind_pure_comp]
      exact hhandler position _ _ fun direction hdirection => by simp [hdirection]

/-- Let `handler` not distinguish continuations that agree on the allowed answers. Then every
result of `n` steps from a state reachable by allowed answers is reachable by allowed answers: the
iteration factors through the subtype of reachable states. -/
theorem exists_iterateM_stutterStep_eq_val_map (M : DynComputation.{uB} q α β)
    (handler : Handler m q) (hhandler : handler.CongrUnder allows) (n : ℕ)
    {source state : M.State} (hreach : M.ReachableUnder allows source state) :
    ∃ y : m {target // M.ReachableUnder allows source target},
      Nat.iterateM n (M.stutterStep handler) state = Subtype.val <$> y :=
  Nat.exists_iterateM_eq_val_map
    (fun _ hstate => M.exists_stutterStep_eq_val_map handler hhandler hstate) n hreach

end Step

/-! ## Iteration as a bounded run -/

section Handled

variable {q : PFunctor.{uA, uB}} {α : Type uα} {β : Type uB} {m : Type uB → Type v}
  [Monad m] [LawfulMonad m] {allows : ∀ position, q.B position → Prop}

/-- `n` steps of `stutterStep`, read off by `result?`, are the `n`-query run through the same
handler. A state that is still exposing a query after `n` steps reads off as `none`, as the run
does when its fuel runs out. -/
theorem map_result?_iterateM_stutterStep (M : DynComputation.{uB} q α β) (handler : Handler m q)
    (n : ℕ) (state : M.State) :
    M.result? <$> Nat.iterateM n (M.stutterStep handler) state = M.runWith handler n state := by
  induction n generalizing state with
  | zero =>
      cases hview : M.view state with
      | inl value => simp [M.result?_return hview, M.runWith_return handler 0 state value hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          simp [M.result?_query hview, M.runWith_query_zero handler state position next hview]
  | succ n ih =>
      cases hview : M.view state with
      | inl value =>
          rw [Nat.iterateM_succ_bind, M.stutterStep_return handler hview, pure_bind, ih,
            M.runWith_return handler n state value hview,
            M.runWith_return handler (n + 1) state value hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [Nat.iterateM_succ_bind, M.stutterStep_query handler hview, bind_map_left, map_bind,
            M.runWith_query_succ handler n state position next hview]
          exact bind_congr fun direction => ih (next direction)

/-- Iterating `stutterStep` gives the handled program. Let `state` be a state whose behavior is
`program` and that returns within `n` visible queries along every branch of allowed answers.
Let `handler` not distinguish continuations that agree on the allowed answers. Then `n` steps
from `state`, read off by `result?`, give `program` handled by `handler` with its result wrapped
in `some`. -/
theorem map_some_liftM_eq_map_result?_iterateM_stutterStep_of_behavior_eq
    (M : DynComputation.{uB} q α β) (handler : Handler m q) (hhandler : handler.CongrUnder allows)
    {n : ℕ} {state : M.State}
    {program : FreeM q β} (hsem : M.toDynSystem.behavior state = FreeM.toResumption program)
    (hres : M.ResolvesInUnder allows n state) :
    some <$> program.liftM handler =
      M.result? <$> Nat.iterateM n (M.stutterStep handler) state := by
  rw [M.map_result?_iterateM_stutterStep,
    M.runWith_eq_map_some_liftM_of_behavior_eq handler hhandler hsem hres]

@[deprecated (since := "2026-12-05")]
alias map_some_liftM_eq_iterateM_of_behavior_eq :=
  map_some_liftM_eq_map_result?_iterateM_stutterStep_of_behavior_eq

/-- Iterating `stutterStep` from an initial state gives the handled program. Let `M` implement
`program` and return within `n` visible queries from the initial state of `input` along every
branch of allowed answers. Let `handler` not distinguish continuations that agree on the allowed
answers. Then `n` steps from that state, read off by `result?`, give `program input` handled by
`handler` with its result wrapped in `some`. -/
theorem Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep
    {M : DynComputation.{uB} q α β} {program : α → FreeM q β} (h : M.Implements program)
    (handler : Handler m q) (hhandler : handler.CongrUnder allows) {n : ℕ} {input : α}
    (hres : M.ResolvesInUnder allows n (M.init input)) :
    some <$> (program input).liftM handler =
      M.result? <$> Nat.iterateM n (M.stutterStep handler) (M.init input) :=
  M.map_some_liftM_eq_map_result?_iterateM_stutterStep_of_behavior_eq handler hhandler (h input)
    hres

@[deprecated (since := "2026-12-05")]
alias Implements.map_some_liftM_eq_iterateM :=
  Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep

end Handled

end DynSystem.DynComputation

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.ITree.Interp.Defs
public import PolyFun.Control.Monad.Iter.Instances
public import PolyFun.ITree.Events.StateFacts
public import PolyFun.ITree.Bisim.Equiv

/-!
# State events through `interp`

This file answers state events with `ITree.interp` in the state transformer, and relates the
result to the direct corecursor `ITree.interpState` of `PolyFun/ITree/Events/State.lean`.
`ITree.StateE.handler` answers `get` and `put` in `StateT σ m`. `ITree.StateE.stateHandler`
answers state events that way and lifts the remaining events of `StateE σ + E` into
`StateT σ (ITree E)` through `ITree.liftHandler` from `PolyFun/ITree/Interp/Defs.lean`.

Interpreting through `ITree.StateE.stateHandler` agrees with `ITree.interpState` up to weak
bisimulation and the order of the returned pair (`ITree.interpState_weakBisimRel_interp`).
`ITree.interpState` returns `σ × α`. Each source silent step and each state operation contributes
one silent step. `ITree.interp` into `StateT` returns `α × σ` and also inserts one silent step
after each external query receives an answer. Use `ITree.interpState` for the direct computation
rules in `PolyFun/ITree/Events/StateFacts.lean`.

## Main definitions

* `ITree.StateE.handler`: answers `get` with the current state and `put s` by setting the state
  to `s`, in `StateT σ m`.
* `ITree.StateE.stateHandler`: answers state events with `ITree.StateE.handler` and every other
  event by lifting it unchanged, in `StateT σ (ITree E)`.

## Main statements

* `ITree.interpState_weakBisimRel_interp`, `ITree.interpState_weakBisim_interp`:
  `ITree.interpState` agrees with interpretation through `ITree.StateE.stateHandler`, with the
  returned pair swapped, up to weak bisimulation.
-/

@[expose] public section

universe u v

namespace ITree

namespace StateE

variable {σ : Type u} {m : Type u → Type v} [Monad m]

/-- Answer state events in the state transformer. -/
def handler : PFunctor.Handler (StateT σ m) (StateE σ) where
  toFun
  | .get => MonadState.get
  | .put s => set s

@[simp] theorem handler_get : handler (m := m) (σ := σ) .get = MonadState.get := rfl

@[simp] theorem handler_put (s : σ) : handler (m := m) (σ := σ) (.put s) = set s := rfl

/-- Answer state events through `handler` and leave the remaining events in place. -/
def stateHandler {E : PFunctor.{u, u}} :
    PFunctor.Handler (StateT σ (ITree E)) (StateE σ + E : PFunctor.{u, u}) where
  toFun
  | .inl e => handler e
  | .inr e => liftHandler e

@[simp] theorem stateHandler_inl {E : PFunctor.{u, u}} (e : (StateE σ).A) :
    stateHandler (E := E) (.inl e) = handler e := rfl

@[simp] theorem stateHandler_inr {E : PFunctor.{u, u}} (e : E.A) :
    stateHandler (σ := σ) (E := E) (.inr e) = StateT.lift (lift e) := rfl

end StateE

section Bridge

variable {σ : Type u} {E : PFunctor.{u, u}} {α : Type u}

/-- The paired loop body of `interp StateE.stateHandler` run at a state. -/
private abbrev stateLoop :
    ITree (StateE σ + E : PFunctor.{u, u}) α × σ →
      ITree E ((ITree (StateE σ + E : PFunctor.{u, u}) α × σ) ⊕ (α × σ)) :=
  StateT.stateBody (interpStep (StateE.stateHandler (σ := σ) (E := E)))

private theorem stateLoop_pure (r : α) (s : σ) :
    stateLoop (E := E) (pure r, s) = pure (.inr (r, s)) := by
  simp [stateLoop, StateT.stateBody, ITree.map, pure_eq_pure, bind_pure_left]

private theorem stateLoop_step (t : ITree (StateE σ + E : PFunctor.{u, u}) α) (s : σ) :
    stateLoop (E := E) (step t, s) = pure (.inl (t, s)) := by
  simp [stateLoop, StateT.stateBody, ITree.map, pure_eq_pure, bind_pure_left]

private theorem stateLoop_get (k : σ → ITree (StateE σ + E : PFunctor.{u, u}) α) (s : σ) :
    stateLoop (E := E) (query (.inl .get) k, s) = pure (.inl (k s, s)) := by
  simp [stateLoop, StateT.stateBody, ITree.map, StateE.stateHandler, StateE.handler,
    bind_pure_left, pure_eq_pure]

private theorem stateLoop_put (k : PUnit → ITree (StateE σ + E : PFunctor.{u, u}) α)
    (s s' : σ) :
    stateLoop (E := E) (query (.inl (.put s')) k, s) = pure (.inl (k PUnit.unit, s')) := by
  simp [stateLoop, StateT.stateBody, ITree.map, StateE.stateHandler, StateE.handler,
    bind_pure_left, pure_eq_pure]

private theorem stateLoop_external (e : E.A) (k : E.B e → ITree (StateE σ + E : PFunctor.{u, u}) α)
    (s : σ) :
    stateLoop (E := E) (query (.inr e) k, s) = query e (fun b => pure (.inl (k b, s))) := by
  simp [stateLoop, StateT.stateBody, ITree.map, StateE.stateHandler, lift, bind_query,
    bind_pure_left]

/-- Interpreting through the state handler agrees with `interpState` up to weak bisimulation
and the order of the returned pair. -/
theorem interpState_weakBisimRel_interp (t : ITree (StateE σ + E : PFunctor.{u, u}) α) (s : σ) :
    WeakBisimRel (fun (p : σ × α) (q : α × σ) => p.1 = q.2 ∧ p.2 = q.1) (interpState t s)
      ((interp (StateE.stateHandler (σ := σ) (E := E)) t).run s) := by
  rw [interp, StateT.run_iterM]
  change WeakBisimRel _ (interpState t s) (iter stateLoop (t, s))
  refine WeakBisimRel.coinduct _
    (fun x y => ∃ t s, x = interpState t s ∧ TauSteps y (iter stateLoop (t, s)))
    ?_ ⟨t, s, rfl, .refl _⟩
  rintro x y ⟨t, s, rfl, hy⟩
  induction t using shape_cases with
  | pure r =>
    rw [iter_unfold, stateLoop_pure, bind_pure_left] at hy
    rw [interpState_pure]
    exact ⟨_, _, .refl _, hy, .pure _ _ ⟨rfl, rfl⟩ (shape'_pure _) (shape'_pure _)⟩
  | step t =>
    rw [iter_unfold, stateLoop_step, bind_pure_left] at hy
    rw [interpState_step]
    exact ⟨_, _, .refl _, hy, .tau _ _ (shape'_step _) (shape'_step _) ⟨t, s, rfl, .refl _⟩⟩
  | query a k =>
    rcases a with (_ | s') | e
    · rw [iter_unfold, stateLoop_get, bind_pure_left] at hy
      rw [interpState_get]
      exact ⟨_, _, .refl _, hy, .tau _ _ (shape'_step _) (shape'_step _) ⟨k s, s, rfl, .refl _⟩⟩
    · rw [iter_unfold, stateLoop_put, bind_pure_left] at hy
      rw [interpState_put]
      exact ⟨_, _, .refl _, hy,
        .tau _ _ (shape'_step _) (shape'_step _) ⟨k PUnit.unit, s', rfl, .refl _⟩⟩
    · rw [iter_unfold, stateLoop_external, bind_query] at hy
      simp only [bind_pure_left] at hy
      rw [interpState_query_external]
      exact ⟨_, _, .refl _, hy, .query e _ _ (shape'_query _ _) (shape'_query _ _)
        fun b => ⟨k b, s, rfl, .one _ (shape'_step _)⟩⟩

/-- `interpState` is interpretation through the state handler with the returned pair swapped,
up to weak bisimulation. -/
theorem interpState_weakBisim_interp (t : ITree (StateE σ + E : PFunctor.{u, u}) α) (s : σ) :
    WeakBisim (interpState t s)
      (ITree.map Prod.swap ((interp (StateE.stateHandler (σ := σ) (E := E)) t).run s)) := by
  have h := map_weakBisimRel (SS := Eq) id Prod.swap (interpState_weakBisimRel_interp t s)
    fun _ _ hpq => Prod.ext hpq.1 hpq.2
  simpa [ITree.map, bind_pure_right] using h

end Bridge

end ITree

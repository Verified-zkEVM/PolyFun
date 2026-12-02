/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Transition
public import PolyFun.ITree.Basic
-- The adapter proof interprets the underlying finite free program.
import all PolyFun.PFunctor.Dynamical.DynComputation.Resumable
public import PolyFun.PFunctor.Dynamical.DynComputation.Resumable

/-!
# Deterministic evaluators as trees and returning machines

A deterministic evaluator `Control.Transition S R` (defined in `PolyFun/Control/Transition.lean`)
maps a state to either a result or a next state. This file presents such an evaluator in two
other forms: as an interaction tree with no events, and as a resumable machine that runs in
bounded chunks of fuel.

The tree exposes one silent step for each continuing transition. The machine exposes one unit
query for every transition, including the terminal observation. Its chunk runner therefore agrees
exactly with `Control.Transition.run`. A completed result occupies a separate state and is
observed without further fuel.

## Main definitions

* `Control.Transition.events`: the empty event signature.
* `Control.Transition.tree`: the evaluator as an interaction tree of silent steps.
* `Control.Transition.toMachine`: the evaluator as a machine that issues one unit query per
  transition.
* `Control.Transition.tickHandler`: the handler that answers each unit query.

## Main statements

* `Control.Transition.runChunk_toMachine`: running the machine for `fuel` steps gives the same
  result or residual state as `Control.Transition.run`.
-/

public section

namespace Control.Transition

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation

universe u

variable {S R : Type u}

/-- The empty event signature of a pure deterministic evaluator. -/
@[expose] def events : PFunctor.{0, 0} := ⟨Empty, Empty.elim⟩

/-- The interaction tree of the evaluator `next` started at a state. The tree has no events:
each continuing transition becomes one silent step, and a result becomes a return. -/
@[expose] def tree (next : Transition S R) : S → ITree events R :=
  ITree.corec fun state => match next state with
    | .inl result => .mk (.pure result) PEmpty.elim
    | .inr state' => .mk .step (fun _ => state')

/-- The evaluator `next` as a resumable machine over the unit interface `PFunctor.y`. Its state
is `R ⊕ S`: `Sum.inr` holds a running state and `Sum.inl` a completed result. Each transition
issues one unit query, including the transition reporting a result. A fuel budget for the machine
therefore counts transitions. -/
@[expose] def toMachine (next : Transition S R) : DynComputation PFunctor.y.{u, u} S R :=
  DynComputation.ofStep (fun state : R ⊕ S => match state with
    | .inl result => .inl result
    | .inr state' => .inr ⟨PUnit.unit, fun _ => next state'⟩) Sum.inr

/-- Convert a transition result to the corresponding machine chunk. -/
@[expose] def toChunk : R ⊕ S → Chunk (R ⊕ S) R
  | .inl result => .done result
  | .inr state => .paused (.inr state)

/-- The handler in the `Id` monad that answers every unit query with `PUnit.unit`. Running
`Control.Transition.toMachine` with it performs no external effect. -/
@[expose, simps] def tickHandler : Handler Id PFunctor.y.{u, u} where
  toFun _ := PUnit.unit

/-- At every fuel budget, running `Control.Transition.toMachine` with
`Control.Transition.tickHandler` gives the same result or residual state as
`Control.Transition.run`. -/
theorem runChunk_toMachine (next : Transition S R) (fuel : Nat) (state : S) :
    (toMachine next).runChunk tickHandler fuel (.inr state) = toChunk (run next fuel state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih =>
      change (toMachine next).runChunk tickHandler n (next state) = _
      cases hs : next state with
      | inl result => simp only [run, hs]; cases n <;> rfl
      | inr state' => simpa only [run, hs] using ih state'

end Control.Transition

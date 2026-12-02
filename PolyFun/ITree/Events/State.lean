/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Sim.Defs

/-! # State events

This file gives the standard event signature for stateful computations, and an interpreter that
answers the state events by threading a state through the tree. A tree over `StateE σ + E` reads
and writes a state of type `σ` and makes the other calls of `E`.

## Main definitions

* `ITree.StateE`: the polynomial functor with two events: `get`, answered by the current state
  of type `σ`, and `put s`, which replaces the state with `s` and is answered by `PUnit`.
* `ITree.StateE.get`, `ITree.StateE.put`: the trees that issue one `get` or one `put` event.
* `ITree.interpState`: eliminates state events from a tree over `StateE σ + E`, starting from an
  initial state. It returns the final state with the result, turns each state operation into
  one silent step, and leaves every external `E`-event visible.
* `ITree.runState`: the conventional runner name for `ITree.interpState`.

## Implementation notes

Because `ITree.interpState` and `ITree.runState` use a direct productive corecursor, their
computation rules are exact equalities rather than weak bisimulations.

## References

The Rocq Interaction Trees library defines `stateE`, `interp_state` and `run_state` in
`Events/State.v`.
-/

@[expose] public section

universe uσ uEA uα

namespace ITree

/-- The two state events. `Shape.get` returns the current state, `Shape.put`
replaces it. -/
inductive StateE.Shape (σ : Type uσ) : Type uσ where
  /-- Read the current state. -/
  | get : StateE.Shape σ
  /-- Overwrite the current state with `s : σ`. -/
  | put (s : σ) : StateE.Shape σ

/-- State events over a state space `σ : Type u`. The answer types are:

* for `get`, `σ` (the value read);
* for `put _`, `PUnit` (the unit return of an assignment).
-/
@[reducible]
def StateE (σ : Type uσ) : PFunctor.{uσ, uσ} where
  A := StateE.Shape σ
  B
    | .get => σ
    | .put _ => PUnit.{uσ + 1}

namespace StateE

variable {σ : Type uσ}

/-- Issue a `get` event, returning the current state. -/
def get : ITree (StateE σ) σ := lift (F := StateE σ) Shape.get

/-- Issue a `put` event, returning `PUnit`. -/
def put (s : σ) : ITree (StateE σ) PUnit.{uσ + 1} :=
  lift (F := StateE σ) (Shape.put s)

end StateE

/-! ## State interpretation -/

/-- One productive layer of state interpretation. The corecursor state stores
the current state together with the source tree. State operations become
silent steps, while external events remain visible. -/
def interpStateStep {σ : Type uσ} {E : PFunctor.{uEA, uσ}} {α : Type uα}
    (st : σ × ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) :
    (ViewPoly E (σ × α)).Obj (σ × ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) :=
  match shape' st.2 with
  | .mk (.pure r) _ => .mk (.pure (st.1, r)) PEmpty.elim
  | .mk .step c => .mk .step (fun _ => (st.1, c PUnit.unit))
  | .mk (.query (.inl .get)) c =>
      .mk .step (fun _ => (st.1, c st.1))
  | .mk (.query (.inl (.put s'))) c =>
      .mk .step (fun _ => (s', c PUnit.unit))
  | .mk (.query (.inr e)) c =>
      .mk (.query e) (fun b => (st.1, c b))

/-- Interpret state operations in `t`, starting from `s`, and return the final
state together with the computation result. External events remain visible.

The direction universe of `E` agrees with that of `σ` only because the summands
of the source signature `StateE σ + E` (`PFunctor.add`) share a direction
universe. The final result universe is independent. -/
def interpState {σ : Type uσ} {E : PFunctor.{uEA, uσ}} {α : Type uα}
    (t : ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) (s : σ) : ITree E (σ × α) :=
  ITree.corec interpStateStep (s, t)

/-- Conventional runner name for `interpState`. -/
def runState {σ : Type uσ} {E : PFunctor.{uEA, uσ}} {α : Type uα}
    (t : ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) (s : σ) : ITree E (σ × α) :=
  interpState t s

end ITree

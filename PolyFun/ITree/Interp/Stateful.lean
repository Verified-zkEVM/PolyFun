/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.ITree.Interp.Defs
public import PolyFun.Control.Monad.Iter.Instances
public import PolyFun.ITree.Bisim.Bind

/-!
# Exact equations for stateful interaction-tree interpretation

This file gives exact equations for `ITree.interp` (in `PolyFun/ITree/Interp/Defs.lean`) through a
handler `h : PFunctor.Handler (StateT S (ITree Q)) P`. Such a handler answers each event of `P`
with a computation over the target events `Q` that reads and updates a state of type `S`. Run
from a state, the interpretation iterates over pairs of the remaining source tree and the current
state. The equations for a leaf, a silent step and a query hold as equalities of interaction
trees, without passing through the lawful-iteration equivalence. The operation and answer
universes of the target `Q` are independent of the universe of the source and the state.

## Main statements

* `ITree.interp_run_eq_iter`: the run of the interpretation from a state is an `ITree.iter` over
  pairs of source tree and state.
* `ITree.interp_run_pure`: a leaf returns its value and the current state without an extra
  silent step.
* `ITree.interp_run_step`: a silent source step becomes one silent step.
* `ITree.interp_run_query` runs the handler for the query. Each answer selects a branch and a
  state, and a silent step precedes the continuation.
-/

public section

namespace ITree

universe u uQA uQB
variable {P : PFunctor.{u, u}} {Q : PFunctor.{uQA, uQB}} {S A : Type u}
  (h : PFunctor.Handler (StateT S (ITree Q)) P)

/-- At a leaf, the stateful loop body signals termination with the value and unchanged state. -/
theorem stateBody_interpStep_pure (a : A) (s : S) :
    StateT.stateBody (interpStep h) (ITree.pure a, s) = ITree.pure (.inr (a, s)) := by
  simp [StateT.stateBody, ITree.map, bind_pure_left, pure_eq_pure]

/-- A silent source step continues with the same private state. -/
theorem stateBody_interpStep_step (tree : ITree P A) (s : S) :
    StateT.stateBody (interpStep h) (ITree.step tree, s) = ITree.pure (.inl (tree, s)) := by
  simp [StateT.stateBody, ITree.map, bind_pure_left, pure_eq_pure]

/-- A query passes its answer and updated state to the next source residual. -/
theorem stateBody_interpStep_query (a : P.A) (next : P.B a → ITree P A) (s : S) :
    StateT.stateBody (interpStep h) (query a next, s) =
      (h a s >>= fun out => ITree.pure (.inl (next out.1, out.2))) := by
  simp [StateT.stateBody, ITree.map, bind_assoc, bind_pure_left]
  rfl

/-- Running stateful interpretation from `s` iterates over pairs of the remaining source tree
and the state, starting at `(tree, s)`. -/
theorem interp_run_eq_iter (tree : ITree P A) (s : S) :
    (interp h tree).run s = iter (StateT.stateBody (interpStep h)) (tree, s) := rfl

/-- A return leaf produces its value and current state without an extra guard. -/
theorem interp_run_pure (a : A) (s : S) :
    (interp h (ITree.pure a)).run s = ITree.pure (a, s) := by
  rw [interp_run_eq_iter, iter_unfold, stateBody_interpStep_pure, bind_pure_left]

/-- A silent source step becomes one silent step of the stateful execution. -/
theorem interp_run_step (tree : ITree P A) (s : S) :
    (interp h (ITree.step tree)).run s = ITree.step ((interp h tree).run s) := by
  rw [interp_run_eq_iter, iter_unfold, stateBody_interpStep_step, bind_pure_left]
  rfl

/-- The handler runs once, then a silent guard precedes the selected continuation. -/
theorem interp_run_query (a : P.A) (next : P.B a → ITree P A) (s : S) :
    (interp h (query a next)).run s =
      (h a s >>= fun out => step ((interp h (next out.1)).run out.2)) := by
  rw [interp_run_eq_iter, iter_unfold, stateBody_interpStep_query, bind_eq_bind, bind_assoc]
  simp only [bind_pure_left]
  rfl

end ITree

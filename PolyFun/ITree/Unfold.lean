/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.ITree.Resumption
public import PolyFun.PFunctor.Dynamical.Trajectory
public import PolyFun.PFunctor.Resumption.Empty

/-!
# Unfolding dynamical systems into interaction trees

A `p`-dynamical system queries its interface forever: at each state it exposes a position (a
visible event) and transitions along the answer. Unfolding this into the interaction tree over
event signature `p` gives a tree with no `pure` leaves and no silent steps. Every node is a
`query` at the exposed position. This file lets a dynamical system, or its behavior tree, be
reasoned about with the interaction-tree API.

## Main definitions

* `PFunctor.M.toITree`: embed a behavior tree `M p` as an interaction tree made only of queries.
* `PFunctor.DynSystem.toITree`: the interaction-tree unfolding of a dynamical system.

## Main statements

* `PFunctor.M.toITree_eq_toITree_toEmptyResumption`: the direct embedding agrees with the route
  through empty-valued resumptions.
* `PFunctor.DynSystem.toITree_eq_toITree_behavior`: the unfolding of a system is the embedding of
  its behavior tree.
-/

@[expose] public section

universe uA uB uR uS

namespace PFunctor

/-- Embed a `p`-behavior tree as an interaction tree over event signature `p`:
every node becomes a visible `query` at its position, with the same children.
The result never returns (`PEmpty` leaves) and takes no silent steps. The empty
return type may live in a universe independent of both universes of `p`. -/
def M.toITree {p : PFunctor.{uA, uB}} : M p → ITree p PEmpty.{uR + 1} :=
  ITree.corec fun t => .mk (.query (M.dest t).fst) (M.dest t).snd

/-- The direct all-query ITree embedding of an M-tree agrees with first
viewing the tree as an empty-valued resumption and then using the canonical
tau-free resumption embedding. -/
theorem M.toITree_eq_toITree_toEmptyResumption
    {p : PFunctor.{uA, uB}} (tree : M p) :
    M.toITree tree =
      PFunctor.Resumption.toITree
        (M.toEmptyResumption tree : Resumption p PEmpty.{uR + 1}) := by
  refine congrFun (ITree.corec_unique _
    (fun tree : M p => Resumption.toITree tree.toEmptyResumption) fun tree => ?_).symm tree
  rw [Resumption.shape'_toITree, M.dest_toEmptyResumption]
  rfl

namespace DynSystem

/-- The ITree unfolding of a dynamical system from a state: query the exposed
position forever, transitioning along each answer. -/
def toITree {S : Type uS} {p : PFunctor.{uA, uB}} (s : DynSystem S p) :
    S → ITree p PEmpty.{uR + 1} :=
  ITree.corec fun st => .mk (.query (s.expose st)) (fun d => s.update st d)

@[simp] theorem shape'_toITree {S : Type uS} {p : PFunctor.{uA, uB}}
    (s : DynSystem S p) (st : S) :
    ITree.shape' (s.toITree st)
      = .mk (.query (s.expose st)) (fun d => s.toITree (s.update st d)) :=
  ITree.shape'_corec_apply _ st

/-- Unfolding a system into an ITree is the query-embedding of its behavior
tree: the two coinductive semantics agree. -/
theorem toITree_eq_toITree_behavior {S : Type uS} {p : PFunctor.{uA, uB}}
    (s : DynSystem S p) (st : S) : s.toITree st = M.toITree (s.behavior st) := by
  refine congrFun (ITree.corec_unique _ (fun st => M.toITree (s.behavior st)) fun st => ?_).symm st
  exact ITree.shape'_corec_apply _ _

end DynSystem

end PFunctor

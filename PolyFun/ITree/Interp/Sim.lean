/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.ITree.Interp.Defs
public import PolyFun.ITree.Sim.Facts
public import PolyFun.ITree.Bisim.Iter

/-!
# Interpretation into interaction trees

When the target monad is an interaction tree, `ITree.interp` (in `PolyFun/ITree/Interp/Defs.lean`)
is `ITree.simulate` (in `PolyFun/ITree/Sim/Defs.lean`) by definition. The exact computation rules
and the weak-bisimulation laws of simulation therefore hold for this interpretation. The generic
computation and bind rules in `PolyFun/ITree/Interp/Laws.lean` use the target monad's iteration
equivalence. The `ITree.instLawfulMonadIter` instance in `PolyFun/ITree/Bisim/Iter.lean` selects
weak bisimulation for an interaction-tree target.

## Main statements

* `ITree.interp_pure_eq`, `ITree.interp_step_eq`, `ITree.interp_query_eq_bind`: the computation
  rules, as equalities.
* `ITree.interp_weakBisimRel` preserves relational weak bisimulation when both trees use the
  same handler.
* `ITree.interp_id_weak`: interpreting through the identity handler gives a weakly bisimilar
  tree.
* `ITree.interp_comp_weak`: interpreting twice is interpreting through the composite handler, up
  to weak bisimulation.
* `ITree.interp_bind_weak`: interpretation distributes over `bind`, up to weak bisimulation.
-/

@[expose] public section

universe u uFA uFB

namespace ITree

variable {E : PFunctor.{u, u}} {F : PFunctor.{uFA, uFB}} {α : Type u}

/-- Interpreting a leaf into another interaction tree yields a leaf with the same value. -/
theorem interp_pure_eq (h : PFunctor.Handler (ITree F) E) (r : α) :
    interp h (pure r) = pure r :=
  simulate_pure h r

/-- Interpreting a silent step adds one silent step before interpreting its continuation. -/
theorem interp_step_eq (h : PFunctor.Handler (ITree F) E) (t : ITree E α) :
    interp h (step t) = step (interp h t) :=
  simulate_step_eq h t

/-- Interpreting a query runs its handler, then takes one silent step for each returned answer
before interpreting the selected continuation. -/
theorem interp_query_eq_bind (h : PFunctor.Handler (ITree F) E) (a : E.A)
    (k : E.B a → ITree E α) :
    interp h (query a k) = bind (h a) (fun b => step (interp h (k b))) :=
  simulate_query_eq_bind h a k

/-- Interpretation respects weak bisimulation of the source tree. -/
theorem interp_weakBisimRel {β : Type u} {RR : α → β → Prop} (h : PFunctor.Handler (ITree F) E)
    {t : ITree E α} {s : ITree E β} (hts : WeakBisimRel RR t s) :
    WeakBisimRel RR (interp h t) (interp h s) :=
  simulate_weakBisimRel h hts

/-- Interpreting through the identity handler changes nothing up to weak bisimulation. -/
theorem interp_id_weak (t : ITree E α) : WeakBisim (interp (Handler.id E) t) t :=
  simulate_id t

/-- Interpreting twice is interpreting through the composite handler. -/
theorem interp_comp_weak {G : PFunctor.{u, u}} (outer : PFunctor.Handler (ITree F) G)
    (inner : PFunctor.Handler (ITree G) E) (t : ITree E α) :
    WeakBisim (interp outer (interp inner t)) (interp (Handler.comp outer inner) t) :=
  simulate_comp outer inner t

/-- Interpretation into a tree distributes over sequencing up to weak bisimulation. -/
theorem interp_bind_weak {β : Type u} (h : PFunctor.Handler (ITree F) E) (t : ITree E α)
    (k : α → ITree E β) :
    WeakBisim (interp h (bind t k)) (bind (interp h t) (fun a => interp h (k a))) :=
  simulate_bind h t k

end ITree

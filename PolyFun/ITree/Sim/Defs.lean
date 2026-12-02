/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Construct
public import PolyFun.ITree.Handler

/-! # Simulation operators on interaction trees

`ITree.simulate h t` runs a tree `t` over the source events `E` as a tree over the target events
`F`, replacing each event by the program that the handler `h` gives for it. `ITree.mapSpec`
specializes this to event renaming along a `PFunctor.Lens`. It relabels the events without
inserting any extra silent steps or queries. Both operators allow the source positions, source
directions, target positions, target directions and return values to live in independent
universes.

## Main definitions

* `ITree.simulate`: runs a tree through a handler (Rocq `interp`).
* `ITree.Handler.comp`: composes two handlers by simulating the output of the first through the
  second.
* `ITree.mapSpec`: renames every event of a tree along a lens (Rocq `translate`).

## Implementation notes

`ITree.simulate` uses `ITree.iter` from `PolyFun/ITree/Basic.lean`. A source leaf returns its
value immediately. A source silent step continues the simulation after one silent step. At a
query `query a c`, the interpreter runs `h a`. When the handler returns an answer `b`, one
silent step guards the simulation of `c b`. These guards keep the simulation productive even
through a long sequence of source queries.

`ITree.mapSpec` is defined directly by `ITree.corec` instead of through `ITree.simulate`, which
avoids the silent steps that `ITree.iter` would add.

## References

The Rocq Interaction Trees library defines `interp` and `translate` in `Interp/Interp.v`.
-/

@[expose] public section

universe uEA uEB uFA uFB uGA uGB uHA uHB uα

namespace ITree

variable {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
  {G : PFunctor.{uGA, uGB}} {α : Type uα}

/-! ### Generic simulation -/

/-- Simulate an interaction tree over events `E` by interpreting every
`E`-event via the handler `h : Handler E F`, producing an interaction tree
over events `F`.

This is the Lean analogue of Rocq's `interp h : itree E ~> itree F`. -/
def simulate (h : Handler E F) (t : ITree E α) : ITree F α :=
  iter
    (fun (t : ITree E α) =>
      match shape' t with
      | .mk (.pure r) _ => pure (.inr r)
      | .mk .step c => pure (.inl (c PUnit.unit))
      | .mk (.query a) c => bind (h a) (fun b => pure (.inl (c b))))
    t

/-! ### Handler composition -/

namespace Handler

/-- Compose event handlers by simulating the output of the first handler with
the second. Thus `second.comp first` interprets `E`-events as `F`-programs and
then interprets those `F`-programs over `G`.

Composition is maximally universe-polymorphic. Its pointwise weak identity and
pure-renaming laws are stated in `PolyFun.ITree.Sim.Facts`.
-/
def comp (second : Handler F G) (first : Handler E F) : Handler E G where
  toFun a := simulate second (first a)

@[simp] theorem comp_apply (second : Handler F G) (first : Handler E F) (a : E.A) :
    second.comp first a = simulate second (first a) := rfl

/-- Handler composition distributes definitionally over coproduct routing. -/
theorem comp_case {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uEB}}
    {G : PFunctor.{uGA, uGB}} {H : PFunctor.{uHA, uHB}}
    (outer : Handler G H) (left : Handler E G) (right : Handler F G) :
    outer.comp (Handler.case_ left right) =
      Handler.case_ (outer.comp left) (outer.comp right) := by
  ext a : 1
  cases a <;> rfl

end Handler

/-! ### Event renaming -/

/-- Step transformer used by `mapSpec`. Given a polynomial-functor lens
`φ : PFunctor.Lens E F` and the current ITree node, produce one node of the
target ITree by relabelling the head event. -/
def mapSpecStep (φ : PFunctor.Lens E F) (t : ITree E α) : (ViewPoly F α).Obj (ITree E α) :=
  match shape' t with
  | .mk (.pure r) _ => .mk (.pure r) PEmpty.elim
  | .mk .step c => .mk .step (fun _ => c PUnit.unit)
  | .mk (.query a) c => .mk (.query (φ.toFunA a)) (fun b => c (φ.toFunB a b))

@[simp] theorem mapSpecStep_pure (φ : PFunctor.Lens E F) (r : α) :
    mapSpecStep (α := α) φ (pure (F := E) r) = .mk (.pure r) PEmpty.elim := rfl

@[simp] theorem mapSpecStep_step (φ : PFunctor.Lens E F) (t : ITree E α) :
    mapSpecStep φ (step t) = .mk .step (fun _ => t) := rfl

@[simp] theorem mapSpecStep_query (φ : PFunctor.Lens E F) (a : E.A)
    (k : E.B a → ITree E α) :
    mapSpecStep (α := α) φ (query a k) =
      .mk (.query (φ.toFunA a)) (fun b => k (φ.toFunB a b)) := rfl

/-- Apply a polynomial-functor lens `φ : PFunctor.Lens E F` to every event
of an interaction tree, leaving the leaves and silent steps untouched.

This is the Lean analogue of Rocq's `translate (h : E ~> F) : itree E ~> itree F`.

It coincides with `simulate (Handler.ofLens φ)` up to (weak) bisimulation;
defining it directly via `ITree.corec` produces a strongly bisimilar but more
efficient implementation that does not insert the silent step that `iter`
would otherwise add. -/
def mapSpec (φ : PFunctor.Lens E F) : ITree E α → ITree F α :=
  ITree.corec (F := F) (mapSpecStep φ)

end ITree

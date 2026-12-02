/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Basic
public import PolyFun.PFunctor.Handler
public import PolyFun.PFunctor.Lens.Basic

/-! # Event handlers

A handler `ITree.Handler E F` answers each event of the source signature `E` with an interaction
tree over the target signature `F`. In other words, it chooses an `F`-program for every
`E`-event. Handlers are the data that the simulation operator `ITree.simulate` (in
`PolyFun/ITree/Sim/Defs.lean`) uses to run a tree over `E` as a tree over `F`.

The position and direction universes of `E` and `F` are all independent: for
`E : PFunctor.{uEA, uEB}` and `F : PFunctor.{uFA, uFB}`, handlers live in
`Type (max uEA uEB uFA uFB)`.

For pure event renaming (no extra silent steps and no extra queries), `ITree.mapSpec` takes a
`PFunctor.Lens`. A `Lens E F` carries a forward map on positions `E.A → F.A` and a backward map
on directions `∀ a, F.B (toFunA a) → E.B a`. These are exactly the data needed to relabel each
`query` node of an interaction tree along a morphism of event signatures.

## Main definitions

* `ITree.Handler`: a handler from events `E` to interaction trees over `F`.
* `ITree.Handler.id`: the handler that answers each event by issuing the same event.
* `ITree.Handler.ofLens`: the handler that renames each event along a lens.
* `ITree.Handler.case_`: routes the events of a sum signature `E + F` to one of two handlers.

## Implementation notes

The names correspond to those of the Rocq library as follows:

| Rocq                | Lean                                               |
| ------------------- | -------------------------------------------------- |
| `E ~> itree F`      | `ITree.Handler E F`                                |
| `E ~> F`            | `PFunctor.Lens E F`                                |
| `Handler.id_`       | `ITree.Handler.id`                                 |
| `Handler.case_`     | `ITree.Handler.case_`                              |
| `Handler.cat`       | `ITree.Handler.comp` (in `PolyFun/ITree/Sim/Defs.lean`) |

Rocq's `Handler.cat` takes the handlers in execution order. `ITree.Handler.comp` takes the
second handler first.

## References

The Rocq library defines these handler combinators in `Interp/Handler.v`.
-/

@[expose] public section

universe uEA uEB uFA uFB uGA uGB

namespace ITree

/-- An event handler `Handler E F` answers each event `a : E.A` with an interaction tree
`h a : ITree F (E.B a)` over the target events `F`, which returns the answer that the source
signature expects. It is the general `PFunctor.Handler` with the monad `ITree F`, and it carries
no state. Run it on a tree over `E` with `ITree.simulate`.

This is the Lean version of Rocq's `Handler E F := E ~> itree F`. -/
abbrev Handler (E : PFunctor.{uEA, uEB}) (F : PFunctor.{uFA, uFB}) :
    Type (max uEA uEB uFA uFB) :=
  PFunctor.Handler (ITree F) E

namespace Handler

variable {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
  {G : PFunctor.{uGA, uGB}}

/-- The trivial handler that interprets each `E`-event as itself, i.e. the
single-step `lift` from `PolyFun.ITree.Basic`. -/
@[implicit_reducible, simps]
def id (E : PFunctor.{uEA, uEB}) : Handler E E where
  toFun a := lift a

/-- Promote a polynomial-functor lens to a handler that performs a pure
renaming. For each source event `a : E.A`, the handler issues the renamed
event `φ.toFunA a` and feeds the answer back through the lens's backward
arity map.

There are no extra silent steps and no extra queries: this is the canonical
"event-renaming" handler. -/
@[simps]
def ofLens (φ : PFunctor.Lens E F) : Handler E F where
  toFun a := query (φ.toFunA a) (fun b => pure (φ.toFunB a b))

@[simp] theorem ofLens_id (E : PFunctor.{uEA, uEB}) :
    ofLens (PFunctor.Lens.id E) = id E := rfl

/-! ### Coproduct routing -/

/-- Route events from a coproduct signature through one of two handlers.

The source signatures share a direction universe because the sum `PFunctor.add`
requires it; their position universes and both universes of the target
signature remain independent. -/
def case_ {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uEB}}
    (left : Handler.{uEA, uEB, uGA, uGB} E G)
    (right : Handler.{uFA, uEB, uGA, uGB} F G) :
    Handler.{max uEA uFA, uEB, uGA, uGB} (E + F) G where
  toFun
  | .inl a => left a
  | .inr a => right a

@[simp] theorem case_inl {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uEB}}
    (left : Handler.{uEA, uEB, uGA, uGB} E G)
    (right : Handler.{uFA, uEB, uGA, uGB} F G) (a : E.A) :
    case_ left right (.inl a) = left a := rfl

@[simp] theorem case_inr {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uEB}}
    (left : Handler.{uEA, uEB, uGA, uGB} E G)
    (right : Handler.{uFA, uEB, uGA, uGB} F G) (a : F.A) :
    case_ left right (.inr a) = right a := rfl

/-- Copairing pure-renaming handlers agrees with copairing their underlying
lenses. -/
theorem case_ofLens {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uEB}}
    (left : PFunctor.Lens E G) (right : PFunctor.Lens F G) :
    case_ (ofLens left) (ofLens right) =
      ofLens (PFunctor.Lens.sumPair left right) := by ext a; cases a <;> rfl

end Handler

end ITree

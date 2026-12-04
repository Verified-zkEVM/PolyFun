/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Sim.Defs

/-! # Recursive procedure helpers

This file defines recursive procedures on interaction trees. A body
`body : ∀ a : D.A, ITree (D + E) (D.B a)` describes one layer of a possibly recursive procedure:
it may make `D`-calls, which are recursive calls, or `E`-calls, which are external.
`ITree.mutualRec body` answers each `D`-request by running the body and answering its recursive
calls the same way, while every external `E`-event stays visible. The implementation is a single
`ITree.corec` over `ITree (D + E)`. It replaces each recursive `D`-event by one silent `step`
followed by `bind (body d) continuation`, and the silent step makes the corecursion productive.

## Main definitions

* `ITree.CallE`: the event signature of one recursive call, with argument type `α` and result
  type `β`. It is the source signature of `ITree.fixRec`.
* `ITree.interpMrec`: interprets a tree over `D + E` by splicing the body into each recursive
  `D`-call.
* `ITree.mutualRec`: answers a `D`-request by unfolding the body, which gives mutual recursion
  (Rocq `mrec`).
* `ITree.fixRec`: a single recursive procedure, the case `D = CallE α β` of `ITree.mutualRec`
  (Rocq `rec`).

## Implementation notes

`D` and `E` may have independent event-position universes, and every final result universe is
independent of the event signatures. Their direction universes must be equal because the sum
`PFunctor.add` requires it. `CallE α β` itself has independent argument and result universes.
`ITree.fixRec` only requires the direction universe of the external signature to agree with that
of `β` at the sum.

## References

The Rocq Interaction Trees library defines `mrec`, `rec`, `interp_mrec` and `calling'` in
`Interp/Recursion.v`. The category operations are in `Basics/CategoryOps.v`, and the Kleisli
category of interaction trees is in `Core/KTree.v`.
-/

@[expose] public section

universe uDA uEA uB uα uCallA uCallB

namespace ITree

/-- `CallE α β` is a polynomial functor with a single event, modelling "make
a recursive call with an `α`-argument and expect a `β`-result".

In Rocq this is `inductive callE (A B : Type) : Type → Type | Call : A →
callE A B B`. Translated to a polynomial functor, the event name carries the
input `α`-value and the answer type is constantly `β`. -/
def CallE (α : Type uCallA) (β : Type uCallB) : PFunctor.{uCallA, uCallB} where
  A := α
  B _ := β

namespace CallE

variable {α : Type uCallA} {β : Type uCallB}

/-- Issue a single recursive call, returning its result. -/
def call (a : α) : ITree (CallE α β) β :=
  lift (F := CallE α β) a

end CallE

/-! ### Mutual recursion -/

/-- Step transformer used by `mutualRec`. Given a handler `body` that may
itself emit `D`-calls, produce one node of the output `ITree E α` from the
current state `u : ITree (D + E) α`.

The four cases mirror the ITree shape constructors:

* At `.pure r`, emit `.pure r`.
* At `.step c`, emit one silent step and use the child as the next state.
* At `.query (.inl d) c`, emit one silent step with `bind (body d) c` as the next state.
* At `.query (.inr e) c`, emit `.query e` and use `c` to choose the next state after the reply.

The `.step` inserted in the `.inl` case is what keeps the enclosing
`ITree.corec` productive even in the presence of unbounded recursive
calls. -/
def mutualRecStep {D : PFunctor.{uDA, uB}} {E : PFunctor.{uEA, uB}} {α : Type uα}
    (body : ∀ a : D.A, ITree (D + E : PFunctor.{max uDA uEA, uB}) (D.B a))
    (u : ITree (D + E : PFunctor.{max uDA uEA, uB}) α) :
    (ViewPoly E α).Obj (ITree (D + E : PFunctor.{max uDA uEA, uB}) α) :=
  match ITree.shape' u with
  | .mk (.pure r) _ => .mk (.pure r) PEmpty.elim
  | .mk .step c => .mk .step (fun _ => c PUnit.unit)
  | .mk (.query (.inl d)) c => .mk .step (fun _ => bind (body d) c)
  | .mk (.query (.inr e)) c => .mk (.query e) c

/-- Interpret a tree over the combined spec `D + E` by splicing recursive
`D`-calls into the body. -/
def interpMrec {D : PFunctor.{uDA, uB}} {E : PFunctor.{uEA, uB}} {α : Type uα}
    (body : ∀ a : D.A, ITree (D + E : PFunctor.{max uDA uEA, uB}) (D.B a))
    (u : ITree (D + E : PFunctor.{max uDA uEA, uB}) α) : ITree E α :=
  ITree.corec (mutualRecStep body) u

/-- `ITree.mutualRec body req` interprets a `D`-request `req` by repeatedly
invoking `body : Handler D (D + E)`. Each recursive `D`-call in the body is
silent-step-guarded so the combined corecursive definition is productive.

This is the Lean version of Rocq's `mrec`. -/
def mutualRec {D : PFunctor.{uDA, uB}} {E : PFunctor.{uEA, uB}}
    (body : ∀ a : D.A, ITree (D + E : PFunctor.{max uDA uEA, uB}) (D.B a))
    (req : D.A) : ITree E (D.B req) :=
  interpMrec body (body req)

/-- `ITree.fixRec body a` defines a single recursive procedure with input
`α`, recursive-call argument feedback, and result `β`, returning the
specialised tree at input `a`.

This is the Lean version of Rocq's `rec`. It is a direct specialisation of
`mutualRec` to the single-call event signature `CallE α β`. -/
def fixRec {E : PFunctor.{uEA, uB}} {α : Type uCallA} {β : Type uB}
    (body : α → ITree (CallE α β + E : PFunctor.{max uCallA uEA, uB}) β) (a : α) : ITree E β :=
  mutualRec (D := CallE α β) (E := E) body a

end ITree

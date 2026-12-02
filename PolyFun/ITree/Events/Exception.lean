/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Sim.Defs

/-! # Exception events

This file gives the standard event signature for computations that may raise exceptions, and an
interpreter that turns raised exceptions into `Except.error` results. A tree over
`ExceptE ε + E` raises exceptions of type `ε` and makes the other calls of `E`.

## Main definitions

* `ITree.ExceptE`: the polynomial functor with one event `throw e` for each `e : ε` and answer
  type `PEmpty`, because a thrown exception never resumes.
* `ITree.ExceptE.throw`: the tree that throws `e`, at any return type.
* `ITree.interpExcept`: eliminates exception events from a tree over `ExceptE ε + E`. The first
  thrown exception terminates the tree as `Except.error`, ordinary returns become `Except.ok`,
  and every external `E`-event remains visible.
* `ITree.runExcept`: the conventional runner name for `ITree.interpExcept`.

## References

The Rocq Interaction Trees library defines `exceptE` and `interp_except` in
`Events/Exception.v`.
-/

@[expose] public section

universe uε uEA uB uα

namespace ITree

/-- Exception events over an error type `ε : Type u`. The single event
family is `throw e` for `e : ε`; the answer type `PEmpty` reflects the fact
that a thrown exception never returns. The error, empty-answer, and eventual
computation-result universes are independent. -/
@[reducible]
def ExceptE (ε : Type uε) : PFunctor.{uε, uB} where
  A := ε
  B _ := PEmpty.{uB + 1}

namespace ExceptE

variable {ε : Type uε} {α : Type uα}

/-- Throw the exception `e`, never returning. The arbitrary return type `α`
is supplied by `PEmpty.elim` on the (empty) answer type of `e`. -/
def throw (e : ε) : ITree (ExceptE.{uε, uB} ε) α :=
  query (F := ExceptE.{uε, uB} ε) e PEmpty.elim

end ExceptE

/-! ## Exception interpretation -/

/-- One productive layer of exception interpretation. A thrown exception has
no continuation and becomes an immediate `Except.error` leaf. -/
def interpExceptStep {ε : Type uε} {E : PFunctor.{uEA, uB}} {α : Type uα}
    (t : ITree (ExceptE.{uε, uB} ε + E : PFunctor.{max uε uEA, uB}) α) :
    (ViewPoly E (Except ε α)).Obj
      (ITree (ExceptE.{uε, uB} ε + E : PFunctor.{max uε uEA, uB}) α) :=
  match shape' t with
  | .mk (.pure r) _ => .mk (.pure (.ok r)) PEmpty.elim
  | .mk .step c => .mk .step (fun _ => c PUnit.unit)
  | .mk (.query (.inl e)) _ => .mk (.pure (.error e)) PEmpty.elim
  | .mk (.query (.inr e)) c => .mk (.query e) c

/-- Eliminate exception events from `t`, returning either the first thrown
exception or the ordinary result. External events remain visible. -/
def interpExcept {ε : Type uε} {E : PFunctor.{uEA, uB}} {α : Type uα}
    (t : ITree (ExceptE.{uε, uB} ε + E : PFunctor.{max uε uEA, uB}) α) :
    ITree E (Except ε α) :=
  ITree.corec interpExceptStep t

/-- Conventional runner name for `interpExcept`. -/
def runExcept {ε : Type uε} {E : PFunctor.{uEA, uB}} {α : Type uα}
    (t : ITree (ExceptE.{uε, uB} ε + E : PFunctor.{max uε uEA, uB}) α) :
    ITree E (Except ε α) :=
  interpExcept t

end ITree

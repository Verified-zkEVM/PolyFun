/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.TypeTree

/-!
# Concurrent interaction specifications

A concurrent specification `Interaction.Concurrent.Spec` describes the shape of a concurrent
interaction as a continuation tree. It extends the sequential `Interaction.TypeTree` with one
constructor, `par left right`, which puts two specifications in parallel. A frontier event can
come from either side that has one. As in the sequential layer, the residual continuation
represents the state without an external mutable store.

This file gives the syntax and its structural liveness test. The enabled events of a
specification and the residual after one of them are defined in
`PolyFun/Interaction/Concurrent/Frontier.lean`, finite traces in
`PolyFun/Interaction/Concurrent/Trace.lean`, and independent events in
`PolyFun/Interaction/Concurrent/Independence.lean`.

## Main definitions

* `Interaction.Concurrent.Spec`: concurrent specifications built from `done`, sequential nodes
  and binary `par`.
* `Interaction.Concurrent.Spec.IsLive`: an atomic node remains at the frontier.
* `Interaction.Concurrent.Spec.ofSequential`: a sequential `Interaction.TypeTree` as a
  specification that uses no `par`.
-/

public section

universe u

namespace Interaction
namespace Concurrent

/--
A `Concurrent.Spec` describes the shape of a concurrent interaction as a
continuation tree with binary structural parallelism.

Constructors:

* `done`: no further behavior.
* `node Moves rest`: one enabled atomic move family, as in the sequential
  `Interaction.TypeTree`.
* `par left right`: either component can supply a frontier event when it has one.

`Spec` is a source syntax only. It fixes no execution semantics and no equivalence laws.
`Interaction.Concurrent.Front` and `Interaction.Concurrent.residual` give its execution by
enabled events.
-/
inductive Spec : Type (u + 1) where
  | /-- Terminal concurrent interaction: no further events are enabled. -/
    done : Spec
  | /-- One atomic interaction node, exactly as in the sequential setting:
    a move `x : Moves` occurs, and the residual concurrent interaction is
    `rest x`. -/
    node (Moves : Type u) (rest : Moves → Spec) : Spec
  | /-- Parallel composition of two concurrently live residual interactions. -/
    par (left right : Spec) : Spec

namespace Spec

/--
`S.IsLive` holds when an atomic node remains at the frontier of `S`, even if
its move type is empty.

This is the structural liveness test for the concurrent source syntax:
* `done` is not live;
* an atomic `node` is live;
* a parallel spec is live iff either side is live.

Unlike syntactic equality with `.done`, this detects quiescent residuals such
as `.par .done .done`, which expose no frontier events even though they are not
literally the terminal constructor. Liveness is decidable
(`Spec.instDecidablePredIsLive`).
-/
@[expose]
def IsLive : Concurrent.Spec → Prop
  | .done => False
  | .node _ _ => True
  | .par left right => left.IsLive ∨ right.IsLive

/-- Liveness is decided by structural recursion on the spec. -/
instance instDecidablePredIsLive : DecidablePred IsLive
  | .done => .isFalse not_false
  | .node _ _ => .isTrue trivial
  | .par left right =>
      haveI := instDecidablePredIsLive left
      haveI := instDecidablePredIsLive right
      inferInstanceAs (Decidable (left.IsLive ∨ right.IsLive))

/-- The liveness test as a Boolean. -/
@[expose, deprecated IsLive +typeChanged (since := "2026-12-01")]
def isLive (S : Concurrent.Spec) : Bool := decide S.IsLive

/--
Embed a sequential `Interaction.TypeTree` into the concurrent syntax as the
one-thread fragment with no use of `par`.

This is the canonical embedding of sequential type trees into the concurrent
source language.
-/
@[expose]
def ofSequential : Interaction.TypeTree → Concurrent.Spec
  | .done => .done
  | .node Moves rest => .node Moves (fun x => ofSequential (rest x))

@[simp, grind =]
theorem ofSequential_done : ofSequential Interaction.TypeTree.done = .done := rfl

@[simp, grind =]
theorem ofSequential_node (Moves : Type u) (rest : Moves → Interaction.TypeTree) :
    ofSequential (@PFunctor.FreeM.lift Interaction.TypeTree.basePFunctor Moves >>= rest) =
      .node Moves (fun x => ofSequential (rest x)) := rfl

@[simp, grind .]
theorem not_isLive_done : ¬ IsLive .done := not_false

@[simp, grind .]
theorem isLive_node (Moves : Type u) (rest : Moves → Concurrent.Spec) :
    IsLive (.node Moves rest) := trivial

@[simp, grind =]
theorem isLive_par (left right : Concurrent.Spec) :
    IsLive (.par left right) ↔ left.IsLive ∨ right.IsLive := Iff.rfl

end Spec
end Concurrent
end Interaction

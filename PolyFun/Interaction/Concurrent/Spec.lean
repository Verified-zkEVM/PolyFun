/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.TypeTree

/-!
# Concurrent interaction specifications

This file introduces the minimal concurrent source syntax for the
`Interaction` library.

The sequential `Interaction.TypeTree` is a continuation tree with one
currently enabled move family at each node. This concurrent syntax keeps that
continuation-first shape and adds exactly one new constructor:

* `par left right` — both `left` and `right` are concurrently live.

The design is intentionally syntax-first and minimal.
This file does **not** yet define:

* the currently enabled frontier of a concurrent spec;
* scheduler or adversary execution;
* independence or true-concurrency refinements;
* dynamic spawning;
* or multiparty local observations of concurrent events.

Those layers live in later modules such as `Concurrent/Frontier` and
`Concurrent/Trace`.

The guiding idea is the same as in the sequential layer:
the "state" of a concurrent interaction is its current residual continuation,
not an external mutable store.
-/

public section

universe u

namespace Interaction
namespace Concurrent

/--
A `Concurrent.Spec` describes the shape of a concurrent interaction as a
continuation tree with binary structural parallelism.

Constructors:

* `done` — no further behavior.
* `node Moves rest` — one currently enabled atomic move family, just as in the
  sequential `Interaction.TypeTree`.
* `par left right` — both `left` and `right` are concurrently live.

This is intentionally only a **source syntax** for concurrency.
It says that residual behavior can be built from sequential nodes and parallel
composition, but it does not yet commit to any particular execution semantics
or equivalence laws.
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
`S.IsLive` holds when the concurrent spec `S` still exposes an enabled frontier
event.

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

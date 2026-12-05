/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Spec

/-!
# Frontiers and residual concurrent interaction

The frontier of a concurrent specification `S : Interaction.Concurrent.Spec` is the set of events
that are enabled immediately: a move of an atomic node, or an event of either side of a `par`.
Choosing one frontier event leaves a residual specification. These two operations are the
execution view of the structural syntax: schedulers, adversaries and traces choose frontier events
and continue with the residual.

## Main definitions

* `Interaction.Concurrent.Front`: the type of enabled frontier events of a specification.
* `Interaction.Concurrent.residual`: the residual specification after one frontier event.

## Main statements

* `Interaction.Concurrent.isEmpty_of_not_live`: a specification that is not live has no frontier
  events.

## Implementation notes

`Front` is an inductive family, not a recursive alias into `PEmpty` and `Sum`. This keeps the
frontier close to the source syntax and lets `residual` compute by direct pattern matching.
-/

public section

universe u

namespace Interaction
namespace Concurrent

/--
`Front S` is the type of currently enabled frontier events of the concurrent
spec `S`.

Reading by cases:

* `Front .done` has no constructors, since no further events are enabled;
* `Front (.node X rest)` is a chosen move `x : X`;
* `Front (.par left right)` is an event from the left or right concurrent
  component.

The inductive-family presentation keeps the scheduler-facing interface
definitionally close to the structural source syntax.
-/
inductive Front : Spec → Type (u + 1) where
  | /-- A frontier event of an atomic node is simply one chosen move. -/
    move {Moves : Type u} {rest : Moves → Spec} (x : Moves) :
      Front (.node Moves rest)
  | /-- Lift a frontier event from the left component of a parallel spec. -/
    left {left right : Spec} (event : Front left) : Front (.par left right)
  | /-- Lift a frontier event from the right component of a parallel spec. -/
    right {left right : Spec} (event : Front right) : Front (.par left right)

/--
`residual event` is the residual concurrent spec after performing one frontier
event `event`.

The equations are definitionally the expected ones:

* a move at an atomic node continues with that node's continuation;
* a left frontier event updates only the left component of a parallel node;
* a right frontier event updates only the right component.

This is the primary execution primitive for schedulers, adversaries, and traces.
-/
@[expose]
def residual : {S : Spec} → Front S → Spec
  | .done, event => nomatch event
  | .node _ rest, .move x => rest x
  | .par _ right, .left event => .par (residual event) right
  | .par left _, .right event => .par left (residual event)

/--
If a concurrent spec is not live, then its frontier type is empty.

This packages the structural fact that `Spec.IsLive` holds exactly when a
concurrent spec still exposes enabled frontier events.
-/
theorem isEmpty_of_not_live : {S : Spec} → ¬ S.IsLive → Front S → False
  | .done, _, event => nomatch event
  | .node _ _, h, _ => (h trivial).elim
  | .par left right, h, event => by
      simp only [Spec.isLive_par, not_or] at h
      exact match event with
        | .left event => isEmpty_of_not_live h.1 event
        | .right event => isEmpty_of_not_live h.2 event

@[simp, grind =]
theorem residual_move {Moves : Type u} {rest : Moves → Spec} (x : Moves) :
    residual (Front.move (rest := rest) x) = rest x := rfl

@[simp, grind =]
theorem residual_left {left right : Spec} (event : Front left) :
    residual (Front.left (right := right) event) = .par (residual event) right := rfl

@[simp, grind =]
theorem residual_right {left right : Spec} (event : Front right) :
    residual (Front.right (left := left) event) = .par left (residual event) := rfl

end Concurrent
end Interaction

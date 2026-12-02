/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Frontier

/-!
# Structural frontier traces

A trace of a concurrent specification `S : Interaction.Concurrent.Spec` is one finite scheduler
linearization of `S`: choose a frontier event, continue with the residual specification, and stop
at a quiescent residual that has no enabled events. It is the concurrent analogue of a sequential
`Interaction.TypeTree` path. A sequential tree has one next move family at each node, while a
concurrent specification can enable several events at once, and the trace records which one the
scheduler chose.

These traces belong to the structural syntax. Traces of dynamic processes are defined over
`Interaction.Concurrent.Process` in `PolyFun/Interaction/Concurrent/Execution.lean`.
`Interaction.Concurrent.Independent`, defined in
`PolyFun/Interaction/Concurrent/Independence.lean`, marks pairs of frontier events that commute.
`Interaction.Concurrent.Trace.Equiv`, defined in
`PolyFun/Interaction/Concurrent/Interleaving.lean`, identifies traces that differ by swapping
adjacent independent events.

## Main definitions

* `Interaction.Concurrent.Trace`: finite linearizations of a concurrent specification.
* `Interaction.Concurrent.Trace.doneOfNotLive`: the finished trace of a specification that is not
  live.
* `Interaction.Concurrent.Trace.length`: the number of frontier events in a trace.
-/

public section

universe u

namespace Interaction
namespace Concurrent

/--
`Trace S` is a finite structural linearization trace of the concurrent spec
`S`.

It records one scheduler-chosen linearization of frontier events, ending when
the residual concurrent spec becomes quiescent, meaning its frontier type is
empty.

This should be read as the concurrent analogue of a sequential path, but
with one crucial difference:
the constructors record **frontier choices** rather than the moves of a
single always-current node.
-/
inductive Trace : Spec → Type (u + 1) where
  | /-- A finished trace of a quiescent concurrent spec with no enabled
    frontier events. This covers not only `.done` itself, but also dead
    residual shapes such as `.par .done .done`. -/
    done {S : Spec} (h : Front S → False) : Trace S
  | /-- Extend a trace by one frontier event and a trace of the residual spec
    that remains after performing that event. -/
    step {S : Spec} (event : Front S) : Trace (residual event) → Trace S

namespace Trace

/--
Construct the finished trace of a concurrent spec that is known to be
quiescent.
-/
def doneOfNotLive {S : Spec} (h : ¬ S.IsLive) : Trace S :=
  .done (isEmpty_of_not_live h)

/-- The number of frontier events in a finite concurrent trace. -/
@[expose]
def length : {S : Spec} → Trace S → Nat
  | _, .done _ => 0
  | _, .step _ tail => tail.length.succ

@[simp, grind =]
theorem length_done {S : Spec} (h : Front S → False) :
    length (Trace.done h) = 0 := rfl

@[simp, grind =]
theorem length_step {S : Spec} (event : Front S) (tail : Trace (residual event)) :
    length (Trace.step event tail) = tail.length.succ := rfl

/-- A `step` contributes exactly one additional frontier event to the trace
length. -/
theorem length_step_eq_add_one {S : Spec} (event : Front S)
    (tail : Trace (residual event)) :
    length (Trace.step event tail) = tail.length + 1 := rfl

end Trace
end Concurrent
end Interaction

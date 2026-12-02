/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Frontier

/-!
# Scheduler and control ownership for concurrent interaction

A control tree records which party makes each decision in a concurrent specification. Two kinds
of decision occur:

* at an atomic `node`, one party chooses the payload move;
* at a parallel `par left right`, one party, the scheduler, chooses which live side fires next.

One frontier event can therefore pass through several controllers in sequence: a scheduler first
chooses a live branch of `par`, and then the owner of the selected node chooses its move. A
control tree records ownership only. It says nothing about how the parties compute their choices
or how local programs for the parties are built from it.

## Main definitions

* `Interaction.Concurrent.Control`: the control tree of a concurrent specification.
* `Interaction.Concurrent.Control.residual`: the control tree after one frontier event.
* `Interaction.Concurrent.Control.IsLive`: the control tree still has an enabled event.
* `Interaction.Concurrent.Control.scheduler?`: the scheduler of a `par` whose two sides are both
  live, if there is one.
* `Interaction.Concurrent.Control.current?`: the party that makes the next decision, a scheduler
  or a node owner.
* `Interaction.Concurrent.Control.controllers`: the list of parties that control one frontier
  event, in order.

## Main statements

* `Interaction.Concurrent.Control.isLive_iff`: a control tree is live exactly when its
  specification is live.
-/

public section

universe u

namespace Interaction
namespace Concurrent

/--
`Control Party S` records who controls the next decision at each structural
position of the concurrent spec `S`.

Constructors mirror the concurrent syntax:

* `done`: there are no further decisions to control;
* `node owner cont`: at an atomic node, `owner` controls the move payload, and
  `cont x` records the residual control tree after choosing `x`;
* `par scheduler left right`: at a parallel node, `scheduler` controls the
  choice between the two concurrently live components `left` and `right`.

This is not a local-view or observation object. It records only control.
-/
inductive Control (Party : Type u) : Spec → Type (u + 1) where
  | /-- Control tree for a terminated concurrent spec. -/
    done : Control Party .done
  | /-- Control tree for an atomic node: `owner` controls the move payload,
    and the continuation records residual control after that move. -/
    node {Moves : Type u} {rest : Moves → Spec}
      (owner : Party)
      (cont : (x : Moves) → Control Party (rest x)) :
      Control Party (.node Moves rest)
  | /-- Control tree for a parallel spec: `scheduler` controls the choice of
    which live side fires next while both sides remain live. -/
    par {left right : Spec}
      (scheduler : Party)
      (leftControl : Control Party left)
      (rightControl : Control Party right) :
      Control Party (.par left right)

namespace Control

/--
`residual control event` is the control tree remaining after scheduling the
frontier event `event`.

This mirrors the residual concurrent spec structurally:
* atomic node control follows the chosen payload branch;
* parallel control updates only the side from which the event came.
-/
@[expose]
def residual {Party : Type u} :
    {S : Spec} → Control Party S → (event : Front S) → Control Party (Concurrent.residual event)
  | .done, .done, event => nomatch event
  | .node _ _, .node _ cont, .move x => cont x
  | .par _ _, .par scheduler leftControl rightControl, .left event =>
      .par scheduler (residual leftControl event) rightControl
  | .par _ _, .par scheduler leftControl rightControl, .right event =>
      .par scheduler leftControl (residual rightControl event)

/--
`control.IsLive` holds when the control tree `control` still exposes an enabled
frontier event.

This is the control-side analogue of asking whether the indexed frontier type is
empty:
* `done` is not live;
* an atomic node is live;
* a parallel control tree is live iff either side is live.

Liveness is decidable (`Control.instDecidableIsLive`).
-/
@[expose]
def IsLive {Party : Type u} : {S : Spec} → Control Party S → Prop
  | .done, .done => False
  | .node _ _, .node _ _ => True
  | .par _ _, .par _ leftControl rightControl => leftControl.IsLive ∨ rightControl.IsLive

/-- Liveness of a control tree is decided by structural recursion. -/
instance instDecidableIsLive {Party : Type u} :
    {S : Spec} → (control : Control Party S) → Decidable control.IsLive
  | .done, .done => .isFalse not_false
  | .node _ _, .node _ _ => .isTrue trivial
  | .par _ _, .par _ leftControl rightControl =>
      haveI := instDecidableIsLive leftControl
      haveI := instDecidableIsLive rightControl
      inferInstanceAs (Decidable (leftControl.IsLive ∨ rightControl.IsLive))

/-- The liveness test of a control tree as a Boolean. -/
@[expose, deprecated IsLive +typeChanged (since := "2026-12-01")]
def isLive {Party : Type u} {S : Spec} (control : Control Party S) : Bool :=
  decide control.IsLive

/--
`scheduler? control` returns the party who currently has a genuine **scheduling
choice** between two live concurrent components.

This returns:
* `some scheduler` at a `par` node exactly when both sides are live;
* `none` otherwise.

So this records *frontier scheduling ownership*, not payload ownership.
-/
@[expose]
def scheduler? {Party : Type u} : {S : Spec} → Control Party S → Option Party
  | .done, .done => none
  | .node _ _, .node _ _ => none
  | .par _ _, .par scheduler leftControl rightControl =>
      if leftControl.IsLive ∧ rightControl.IsLive then some scheduler else none

/--
`current? control` returns the party who currently controls the **next**
decision.

This may be:
* a scheduler at a `par` node when both sides are live;
* otherwise, the controlling party of the unique live side;
* or the owner of an atomic node.

So `current?` collapses scheduler choice and payload choice into the one party
who is currently in control of progress.
-/
@[expose]
def current? {Party : Type u} : {S : Spec} → Control Party S → Option Party
  | .done, .done => none
  | .node _ _, .node owner _ => some owner
  | .par _ _, .par scheduler leftControl rightControl =>
      if leftControl.IsLive then
        if rightControl.IsLive then some scheduler else current? leftControl
      else
        if rightControl.IsLive then current? rightControl else none

/--
`controllers control event` is the full control path of the concrete frontier
event `event`.

For an atomic node, this is the singleton list containing the node owner.
For a parallel node:
* if the opposite side is also live, the scheduler is prepended;
* if the chosen side is the only live side, the scheduler does not appear,
  because there is no genuine scheduling choice to make.

This distinction matters after residual steps such as `.par .done right`,
where control should immediately collapse to the right subtree rather than
crediting a vacuous scheduler choice.
-/
@[expose]
def controllers {Party : Type u} :
    {S : Spec} → Control Party S → (event : Front S) → List Party
  | .done, .done, event => nomatch event
  | .node _ _, .node owner _, .move _ => [owner]
  | .par _ _, .par scheduler leftControl rightControl, .left event =>
      if rightControl.IsLive then scheduler :: controllers leftControl event
      else controllers leftControl event
  | .par _ _, .par scheduler leftControl rightControl, .right event =>
      if leftControl.IsLive then scheduler :: controllers rightControl event
      else controllers rightControl event

@[simp, grind .]
theorem not_isLive_done {Party : Type u} : ¬ IsLive (Party := Party) Control.done := not_false

@[simp, grind .]
theorem isLive_node {Party : Type u} {Moves : Type u} {rest : Moves → Spec}
    (owner : Party) (cont : (x : Moves) → Control Party (rest x)) :
    IsLive (Control.node owner cont) := trivial

@[simp, grind =]
theorem isLive_par {Party : Type u} {left right : Spec} (scheduler : Party)
    (leftControl : Control Party left) (rightControl : Control Party right) :
    IsLive (Control.par scheduler leftControl rightControl) ↔
      leftControl.IsLive ∨ rightControl.IsLive := Iff.rfl

/-- A control tree is live exactly when the spec it controls is. -/
theorem isLive_iff {Party : Type u} :
    {S : Spec} → (control : Control Party S) → (control.IsLive ↔ S.IsLive)
  | .done, .done => Iff.rfl
  | .node _ _, .node _ _ => Iff.rfl
  | .par _ _, .par _ leftControl rightControl => by
      rw [isLive_par, Spec.isLive_par, isLive_iff leftControl, isLive_iff rightControl]

@[simp, grind =]
theorem scheduler?_node {Party : Type u} {Moves : Type u} {rest : Moves → Spec}
    (owner : Party) (cont : (x : Moves) → Control Party (rest x)) :
    scheduler? (Control.node owner cont) = none := rfl

@[simp, grind =]
theorem current?_node {Party : Type u} {Moves : Type u} {rest : Moves → Spec}
    (owner : Party) (cont : (x : Moves) → Control Party (rest x)) :
    current? (Control.node owner cont) = some owner := rfl

@[simp, grind =]
theorem controllers_move {Party : Type u} {Moves : Type u} {rest : Moves → Spec}
    (owner : Party) (cont : (x : Moves) → Control Party (rest x)) (x : Moves) :
    controllers (Control.node owner cont) (.move x) = [owner] := rfl

end Control
end Concurrent
end Interaction

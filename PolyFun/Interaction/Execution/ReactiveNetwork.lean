/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Execution.ReactiveNetwork.Diagram
public import PolyFun.PFunctor.Handler

/-!
# Typed reactive networks with explicit execution disciplines

A reactive network is a routing diagram (`Interaction.Execution.ReactiveNetwork.Diagram`) with
a designated environment node, which holds control first and receives it back after a yield
or a return. Each node has a stable identity, its own polynomial effect and its own packet
interfaces. Routes deliver output packets to typed input mailboxes or to the external boundary.
All effect handlers thread one shared service state, but each component can call only its
declared effect interface. A handler call is atomic, and its internal cost is a separate
obligation.

The file runs a network under one of two disciplines, with the same component machines and
routing data:

* Token passing delivers a send at once. Control passes to its recipient for an internal packet
  and to the environment for an external packet. Only the token holder can be activated.
* FIFO execution queues each send. The schedule selects a component or a delivery activation.
  A delivery consumes an activation even if the queue is empty.

Under both disciplines, a receive with an empty mailbox consumes an activation without advancing
the component, and a tick advances the component and keeps control. A yield or an activation of
an already terminal component gives control back to the environment. A finite run keeps the
residual machines and pending packets. `State.ext` compares residual configurations field by field.

The external output trace is execution data, not a security observation by itself. A caller that
instantiates a security notion must justify its initialization, permitted input, scheduler access
and output projection.

## Main definitions

* `Interaction.Execution.ReactiveNetwork.Network`: a diagram with a designated environment node.
* `Interaction.Execution.ReactiveNetwork.State`: the full residual state of an execution: local
  states, mailboxes, service state, pending packets, external output, token holder and the count
  of activations.
* `Interaction.Execution.ReactiveNetwork.Discipline`: token passing or FIFO execution.
* `Interaction.Execution.ReactiveNetwork.activate`: one step of one component.
* `Interaction.Execution.ReactiveNetwork.runToken`: a token-passing execution for a given number
  of activations.
* `Interaction.Execution.ReactiveNetwork.runFIFO`: a FIFO execution of a given schedule.
* `Interaction.Execution.ReactiveNetwork.outcome`: the terminal outcome of a component, if it has
  one.

## Main statements

* `Interaction.Execution.ReactiveNetwork.runFIFO_append`: a FIFO execution can be paused and
  resumed at any schedule prefix.
* `Interaction.Execution.ReactiveNetwork.runToken_add`: a token-passing execution can be paused
  and resumed without resetting control or mailboxes.
-/

public section

namespace Interaction.Execution.ReactiveNetwork

open PFunctor ReactiveProcess

/-- An open routing diagram with a designated global recipient of yielded control. -/
structure Network (Node : Type) (boundary : PortBoundary) (result : Type)
    extends Diagram Node boundary result where
  /-- Initial holder of control and recipient of control after yield or termination. -/
  environment : Node

/-- The network with diagram `diagram` and environment node `environment`. Choose the
environment only after assembling the open diagram. -/
@[expose] def Diagram.withEnvironment {Node result : Type} {boundary : PortBoundary}
    (diagram : Diagram Node boundary result) (environment : Node) : Network Node boundary result :=
  ⟨diagram, environment⟩

variable {Node result S : Type} {boundary : PortBoundary}

/-- One already-routed packet, including a typed destination for internal traffic. -/
abbrev Destination (network : Network Node boundary result) :=
  ((target : Node) × Interface.Packet (network.ports target).In) ⊕ Interface.Packet boundary.Out

/-- Complete residual state of an execution. Private machine and service states remain
separate from the external output trace. -/
structure State (network : Network Node boundary result) (S : Type) where
  /-- Current private state of every component. -/
  localState : (id : Node) → (network.component id).State
  /-- Delivered input packets, oldest first, for each component. -/
  inbox : (id : Node) → List (Interface.Packet (network.ports id).In)
  /-- Shared state used by the effect handlers. -/
  service : S
  /-- Routed sends awaiting FIFO delivery. -/
  pending : List (Destination network)
  /-- Packets actually delivered to the external boundary, in delivery order. -/
  output : List (Interface.Packet boundary.Out)
  /-- Current token holder; FIFO schedules choose activations independently. -/
  focus : Node
  /-- Number of consumed local or delivery activations, including no-ops. -/
  elapsed : ℕ

/-- Equality of residual configurations preserves private states, traffic, and accounting. -/
@[ext] theorem State.ext {network : Network Node boundary result} {left right : State network S}
    (hlocal : left.localState = right.localState) (hinbox : left.inbox = right.inbox)
    (hservice : left.service = right.service) (hpending : left.pending = right.pending)
    (houtput : left.output = right.output) (hfocus : left.focus = right.focus)
    (helapsed : left.elapsed = right.elapsed) : left = right :=
  match left, right, hlocal, hinbox, hservice, hpending, houtput, hfocus, helapsed with
  | .mk .., .mk .., rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

/-- Initial state with no traffic and the environment holding control. -/
@[expose] def initial (network : Network Node boundary result) (service : S) : State network S :=
  ⟨fun id => (network.component id).init (), fun _ => [], service, [], [], network.environment, 0⟩

/-- The two execution policies interpret sending differently. -/
inductive Discipline where
  | /-- Deliver a send immediately. Select its recipient as token holder for an internal
    packet, or the environment for an external packet. -/
    token
  | /-- FIFO execution: a send joins the queue of pending packets. -/
    fifo
  deriving DecidableEq

/-- A FIFO schedule entry selects a component or attempts a delivery. -/
inductive Activation (Node : Type) where
  | /-- Activate component `id`, even if it is blocked or terminal. -/
    node (id : Node)
  | /-- Deliver the oldest pending packet if there is one. -/
    deliver
  deriving DecidableEq

variable [DecidableEq Node] {network : Network Node boundary result}

/-- Dispatch a routed packet to its destination. An internal packet gives the token to its
recipient. An external packet gives the token to the environment. FIFO schedules choose their
next activation independently of the token holder `focus`. -/
@[expose] def dispatch (packet : Destination network) (state : State network S) : State network S :=
  match packet with
  | .inl ⟨target, packet⟩ =>
      { state with inbox := Function.update state.inbox target (state.inbox target ++ [packet])
                   focus := target }
  | .inr packet => { state with output := state.output ++ [packet], focus := network.environment }

/-- Feed one permitted external input through the diagram's declared ingress route.
Input injection does not consume machine fuel; its cost and admissibility belong to the caller. -/
@[expose] def input (packet : Interface.Packet boundary.In) (state : State network S) :
    State network S := dispatch (.inl (network.ingress packet)) state

/-- Deliver the oldest pending packet. An empty queue still consumes a delivery activation. -/
@[expose] def deliver (state : State network S) : State network S :=
  match state.pending with
  | [] => { state with elapsed := state.elapsed + 1 }
  | packet :: rest => dispatch packet { state with pending := rest, elapsed := state.elapsed + 1 }

variable {m : Type → Type} [Monad m]

/-- Advance one component by one polynomial operation. The effect interpreter is indexed
by the acting component and all invocations thread the same service state. -/
@[expose] def activate
    (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (discipline : Discipline) (id : Node) (state : State network S) : m (State network S) := do
  let state := { state with elapsed := state.elapsed + 1 }
  match (network.component id).view (state.localState id) with
  | .inl _ => pure { state with focus := network.environment }
  | .inr ⟨.effect operation, next⟩ =>
      let (answer, service) ← (impl id operation).run state.service
      pure { state with localState := Function.update state.localState id (next answer), service }
  | .inr ⟨.receive, next⟩ =>
      match state.inbox id with
      | [] => pure state
      | packet :: rest => pure { state with
          localState := Function.update state.localState id (next packet)
          inbox := Function.update state.inbox id rest }
  | .inr ⟨.send packet, next⟩ =>
      let state := { state with localState := Function.update state.localState id (next ()) }
      match discipline with
      | .token => pure (dispatch (network.route id packet) state)
      | .fifo => pure { state with pending := state.pending ++ [network.route id packet] }
  | .inr ⟨.tick, next⟩ =>
      pure { state with localState := Function.update state.localState id (next ()) }
  | .inr ⟨.yield, next⟩ => pure { state with
      localState := Function.update state.localState id (next ())
      focus := network.environment }

/-- One FIFO activation. A schedule contains identities rather than positions in a binary
composition tree. -/
@[expose] def fifoStep
    (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (activation : Activation Node) (state : State network S) : m (State network S) :=
  match activation with
  | .node id => activate impl .fifo id state
  | .deliver => pure (deliver state)

/-- Execute a finite FIFO schedule, retaining the complete residual configuration. -/
@[expose] def runFIFO
    (impl : (id : Node) → Handler (StateT S m) (network.effect id)) :
    List (Activation Node) → State network S → m (State network S)
  | [], state => pure state
  | activation :: rest, state => fifoStep impl activation state >>= runFIFO impl rest

/-- Execute a finite token-passing prefix. Only the current holder can be activated. -/
@[expose] def runToken
    (impl : (id : Node) → Handler (StateT S m) (network.effect id)) :
    ℕ → State network S → m (State network S)
  | 0, state => pure state
  | fuel + 1, state => activate impl .token state.focus state >>= runToken impl fuel

/-- A component's terminal outcome, if it has reached one. Absence is a residual computation,
which may be blocked, runnable, or divergent; it is not an abort. -/
@[expose] def outcome (id : Node) (state : State network S) : Option (Outcome result) :=
  match (network.component id).view (state.localState id) with
  | .inl value => some value
  | .inr _ => none

variable [LawfulMonad m]

/-- FIFO execution can be paused and resumed at any schedule prefix. -/
theorem runFIFO_append
    (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (first rest : List (Activation Node)) (state : State network S) :
    runFIFO impl (first ++ rest) state = (runFIFO impl first state >>= runFIFO impl rest) := by
  induction first generalizing state with
  | nil => simp [runFIFO]
  | cons activation first ih =>
      simp only [List.cons_append, runFIFO, bind_assoc]
      exact bind_congr ih

/-- Token execution can be paused and resumed without resetting control or mailboxes. -/
theorem runToken_add
    (impl : (id : Node) → Handler (StateT S m) (network.effect id))
    (first rest : ℕ) (state : State network S) :
    runToken impl (first + rest) state = (runToken impl first state >>= runToken impl rest) := by
  induction first generalizing state with
  | zero => simp [runToken]
  | succ first ih =>
      simp only [Nat.succ_add, runToken, bind_assoc]
      exact bind_congr ih

end Interaction.Execution.ReactiveNetwork

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Interface
public import PolyFun.PFunctor.Dynamical.DynComputation

/-!
# Reactive polynomial processes

A reactive process is a stateful component that talks to the rest of a network through a typed
port boundary (`Interaction.PortBoundary`). At each step it calls a local effect, receives an
input packet, sends an output packet, does one tick of local work, or yields control, until it
returns a value or aborts. Receiving has the incoming packet type as its directions: the
continuation can depend on the received message. Sending carries the packet in its position and
has one continuation.

A process is a `PFunctor.DynSystem.DynComputation` over the polynomial of these actions, and its
behavior is a `PFunctor.Resumption`, the possibly infinite tree of its actions. Adapting the port
boundary is a polynomial lens: input packets pull back and output packets push forward. Execution
policies, such as the token and FIFO runners of `Interaction.Execution.ReactiveNetwork`, give the
actions their meaning. A tick is a separate action from doing no work.

## Main definitions

* `Interaction.Execution.ReactiveProcess.Outcome`: a terminal outcome, a returned value or an
  explicit abort.
* `Interaction.Execution.ReactiveProcess.Action`: the actions of a reactive process.
* `Interaction.Execution.ReactiveProcess.signature`: the polynomial of actions and their
  responses.
* `Interaction.Execution.ReactiveProcess.Process`: a reactive process with private states, an
  initial state for each input, and terminal outcomes.
* `Interaction.Execution.ReactiveProcess.Behavior`: the possibly infinite behavior of a process,
  with every operation and packet.
* `Interaction.Execution.ReactiveProcess.mapBoundary`: a process with its port boundary adapted
  along a boundary morphism.

## Main statements

* `Interaction.Execution.ReactiveProcess.denote_mapBoundary`: the behavior of an adapted process
  is the behavior of the original process mapped along the boundary lens.
-/

public section

namespace Interaction.Execution.ReactiveProcess

open PFunctor

/-- A terminal outcome distinguishes explicit abort from successful return. -/
inductive Outcome (α : Type) where
  | /-- The process returned `value`. -/
    returned (value : α)
  | /-- The process stopped with an explicit abort. -/
    aborted
  deriving DecidableEq

/-- Positions of a reactive component's operation polynomial. -/
inductive Action (effect : PFunctor.{0, 0}) (boundary : PortBoundary) where
  | /-- Call the local effect `operation`. The answers are `effect.B operation`. -/
    effect (operation : effect.A)
  | /-- Receive an input packet. The continuation depends on the packet. -/
    receive
  | /-- Send `packet` on the output side of the boundary. -/
    send (packet : Interface.Packet boundary.Out)
  | /-- Do one unit of local work. -/
    tick
  | /-- Give control back. -/
    yield

/-- Responses supplied to each operation. Input messages are genuine responses, while
send, tick, and yield each have one continuation. -/
@[expose] def Response {effect : PFunctor.{0, 0}} {boundary : PortBoundary} :
    Action effect boundary → Type
  | .effect operation => effect.B operation
  | .receive => Interface.Packet boundary.In
  | .send _ => Unit
  | .tick => Unit
  | .yield => Unit

/-- The reactive action signature, expressed as a polynomial container. -/
@[expose] def signature (effect : PFunctor.{0, 0}) (boundary : PortBoundary) :
    PFunctor.{0, 0} := ⟨Action effect boundary, Response⟩

/-- A stateful component with explicit initialization and terminal outcomes. -/
abbrev Process (effect : PFunctor.{0, 0}) (boundary : PortBoundary)
    (input result : Type) := DynSystem.DynComputation.{0} (signature effect boundary)
      input (Outcome result)

/-- Exact possibly infinite behavior, retaining every operation and packet. -/
abbrev Behavior (effect : PFunctor.{0, 0}) (boundary : PortBoundary)
    (result : Type) := Resumption (signature effect boundary) (Outcome result)

variable {effect : PFunctor.{0, 0}} {Δ Γ : PortBoundary}

/-- Adapt a component's boundary using the input/output variance of a polynomial lens. -/
@[expose] def boundaryLens (f : PortBoundary.Hom Δ Γ) :
    Lens (signature effect Δ) (signature effect Γ) where
  toFunA
    | .effect operation => .effect operation
    | .receive => .receive
    | .send packet => .send (f.onOut.mapPacket packet)
    | .tick => .tick
    | .yield => .yield
  toFunB
    | .effect _, response => response
    | .receive, packet => f.onIn.mapPacket packet
    | .send _, response => response
    | .tick, response => response
    | .yield, response => response

/-- Boundary adaptation retains the private state carrier and changes only the interface. -/
abbrev mapBoundary {input result : Type} (f : PortBoundary.Hom Δ Γ)
    (process : Process effect Δ input result) : Process effect Γ input result :=
  process.wrap (boundaryLens f)

/-- The behavior of a process with an adapted boundary is the behavior of the original process
mapped along the boundary lens by `PFunctor.Resumption.mapLens`. -/
theorem denote_mapBoundary {input result : Type} (f : PortBoundary.Hom Δ Γ)
    (process : Process effect Δ input result) (value : input) :
    (mapBoundary f process).denote value =
      Resumption.mapLens (boundaryLens f) (process.denote value) :=
  DynSystem.DynComputation.wrap_denote _ _ _

end Interaction.Execution.ReactiveProcess

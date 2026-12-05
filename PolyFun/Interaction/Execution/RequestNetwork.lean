/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Interface
public import PolyFun.PFunctor.Handler.Free

/-!
# FIFO execution of polynomial request clients

Clients have stable identities and at most one outstanding request. A shared service answers
requests in FIFO order, and responses travel through the same queue before resuming their client.
Each request carries a fresh ticket, and a response resumes only the matching waiting client.
Schedules distinguish client activation from packet delivery. With an empty queue, one
request and response cycle takes three entries even for a pure service. The client activation
emits the request, the first delivery calls the handler, and the second delivers its response.

## Main definitions

* `Interaction.Execution.RequestNetwork.ClientState`: a client's residual program, or the
  continuation awaiting one response.
* `Interaction.Execution.RequestNetwork.Envelope`: a request or a typed response in the shared
  queue, with responses in PolyFun's `Interface.RoutedPacket` vocabulary.
* `Interaction.Execution.RequestNetwork.State`: the complete runtime state, including pending
  traffic and delivered responses.
* `Interaction.Execution.RequestNetwork.State.initial`: every client ready, with no traffic and a
  fresh ticket counter.
* `Interaction.Execution.RequestNetwork.ClientState.result`: the value of a returned client, read
  without discarding the network state.
* `Interaction.Execution.RequestNetwork.Activation`: a schedule entry, either a client activation or
  a delivery.
* `Interaction.Execution.RequestNetwork.emit`, `Interaction.Execution.RequestNetwork.accept`,
  `Interaction.Execution.RequestNetwork.deliver`, `Interaction.Execution.RequestNetwork.step`,
  `Interaction.Execution.RequestNetwork.run`: emitting a request, resuming a client, delivering the
  oldest packet, and executing one activation or a finite schedule.

## Main statements

* `Interaction.Execution.RequestNetwork.run_append`: splitting a schedule splits the execution.
* `Interaction.Execution.RequestNetwork.accept_wrong_ticket`: a stale ticket cannot resume a waiting
  client.
* `Interaction.Execution.RequestNetwork.run_roundtrip`: with a client ready to issue a query and
  an empty queue, one client activation and two deliveries implement the handler call and
  pass each returned answer to the client's continuation.

## Implementation notes

The service's monadic effect is atomic at this runtime boundary. Its internal cost is separate
from packet-delivery fuel. No fairness or completion assumption is built into finite execution.
-/

public section

namespace Interaction.Execution.RequestNetwork

open PFunctor

variable {Client α S : Type} {p : PFunctor.{0, 0}}

/-- A client either has executable code or awaits one particular response. -/
inductive ClientState (p : PFunctor.{0, 0}) (α : Type) where
  /-- The client can run `program`. -/
  | ready (program : FreeM p α)
  /-- The client awaits the response to `query` with ticket `ticket`, then continues with
  `next`. -/
  | waiting (ticket : ℕ) (query : p.A) (next : p.B query → FreeM p α)

/-- Requests and typed responses share one FIFO queue. -/
inductive Envelope (Client : Type) (p : PFunctor.{0, 0}) where
  /-- A request from `client` with ticket `ticket`. -/
  | request (client : Client) (ticket : ℕ) (query : p.A)
  /-- A response to the request with ticket `ticket`. -/
  | response (ticket : ℕ) (reply : Interface.RoutedPacket p Client)

/-- The complete runtime state, including pending traffic and delivered responses. -/
structure State (Client : Type) (p : PFunctor.{0, 0}) (α S : Type) where
  /-- Residual code or the single pending continuation of each static client. -/
  clients : Client → ClientState p α
  /-- Private state shared by all calls to the service. -/
  service : S
  /-- Outstanding requests and responses, oldest packet first. -/
  queue : List (Envelope Client p)
  /-- Fresh ticket reserved for the next emitted request. -/
  nextTicket : ℕ
  /-- Responses actually delivered to matching clients, in delivery order. -/
  transcript : List (Interface.RoutedPacket p Client)

/-- Initialize ready clients and a service with no outstanding or delivered traffic. -/
@[expose] def State.initial (programs : Client → FreeM p α) (service : S) :
    State Client p α S := ⟨fun id => .ready (programs id), service, [], 0, []⟩

/-- Observe a completed client without discarding any pending network state. -/
@[expose] def ClientState.result : ClientState p α → Option α
  | .ready (.pure value) => some value
  | _ => none

@[simp] theorem ClientState.result_ready_pure (value : α) :
    ClientState.result (.ready (pure value : FreeM p α)) = some value := rfl

@[simp] theorem ClientState.result_waiting (ticket : Nat) (query : p.A)
    (next : p.B query → FreeM p α) :
    ClientState.result (.waiting ticket query next) = none := rfl

/-- A schedule either activates a client or delivers the oldest queued packet. -/
inductive Activation (Client : Type) where
  /-- Activate client `id`. -/
  | client (id : Client)
  /-- Deliver the oldest queued packet if there is one. -/
  | deliver
  deriving DecidableEq

variable [DecidableEq Client]

/-- Emit one request and suspend its client. Waiting and returned clients emit nothing. -/
@[expose] def emit (id : Client) (state : State Client p α S) : State Client p α S :=
  match state.clients id with
  | .ready (.liftBind a next) =>
      { state with
        clients := Function.update state.clients id (.waiting state.nextTicket a next)
        queue := state.queue ++ [.request id state.nextTicket a]
        nextTicket := state.nextTicket + 1 }
  | _ => state

/-- A returned client emits nothing. -/
theorem emit_ready_pure {id : Client} {state : State Client p α S} {value : α}
    (h : state.clients id = .ready (pure value)) : emit id state = state := by
  unfold emit
  rw [h]
  rfl

/-- A ready client at an operation node emits that request. Stated on the simp normal form
`FreeM.lift a >>= next` of the node, as it appears after constructor normalization. -/
theorem emit_ready_lift_bind {id : Client} {state : State Client p α S} {a : p.A}
    {next : p.B a → FreeM p α} (h : state.clients id = .ready (FreeM.lift a >>= next)) :
    emit id state =
      { state with
        clients := Function.update state.clients id (.waiting state.nextTicket a next)
        queue := state.queue ++ [.request id state.nextTicket a]
        nextTicket := state.nextTicket + 1 } := by
  unfold emit
  rw [h]
  rfl

/-- A suspended client cannot enqueue a second request. -/
theorem emit_waiting (id : Client) (state : State Client p α S)
    (ticket : ℕ) (a : p.A) (next : p.B a → FreeM p α)
    (h : state.clients id = .waiting ticket a next) : emit id state = state := by
  simp [emit, h]

variable [DecidableEq p.A]

/-- Resume a waiting client only when both ticket and dependent query tag match. -/
@[expose] def accept (ticket : ℕ) (reply : Interface.RoutedPacket p Client)
    (state : State Client p α S) : State Client p α S :=
  match state.clients reply.sender with
  | .waiting expected a next =>
      if ticket = expected then
        if ha : reply.packet.1 = a then
          { state with
            clients := Function.update state.clients reply.sender
              (.ready (next (ha ▸ reply.packet.2)))
            transcript := state.transcript ++ [reply] }
        else state
      else state
  | _ => state

variable {m : Type → Type} [Monad m]

/-- Deliver the oldest packet. Servicing a request appends its response at the queue's tail. -/
@[expose] def deliver (impl : Handler (StateT S m) p)
    (state : State Client p α S) : m (State Client p α S) :=
  match state.queue with
  | [] => pure state
  | .request id ticket a :: rest => do
      let (answer, service) ← (impl a).run state.service
      pure { state with service, queue := rest ++ [.response ticket ⟨id, ⟨a, answer⟩⟩] }
  | .response ticket reply :: rest =>
      pure (accept ticket reply { state with queue := rest })

/-- Execute one scheduled activation, including a no-op activation in its fuel count. -/
@[expose] def step (impl : Handler (StateT S m) p)
    (activation : Activation Client) (state : State Client p α S) :
    m (State Client p α S) :=
  match activation with
  | .client id => pure (emit id state)
  | .deliver => deliver impl state

/-- Execute an explicit finite schedule. Unserviced packets remain in the returned state. -/
@[expose] def run (impl : Handler (StateT S m) p) :
    List (Activation Client) → State Client p α S → m (State Client p α S)
  | [], state => pure state
  | action :: rest, state => step impl action state >>= run impl rest

variable [LawfulMonad m]

/-- Splitting a schedule retains all pending traffic, tickets, and private service state. -/
theorem run_append (impl : Handler (StateT S m) p)
    (first second : List (Activation Client)) (state : State Client p α S) :
    run impl (first ++ second) state =
      (run impl first state >>= run impl second) := by
  induction first generalizing state with
  | nil => simp [run]
  | cons action rest ih =>
      simp only [List.cons_append, run, bind_assoc]
      congr 1
      funext next
      exact ih next

/-- A stale ticket cannot resume a waiting client or enter its delivered transcript. -/
theorem accept_wrong_ticket (ticket expected : ℕ)
    (reply : Interface.RoutedPacket p Client) (state : State Client p α S)
    (a : p.A) (next : p.B a → FreeM p α)
    (h : state.clients reply.sender = .waiting expected a next) (hne : ticket ≠ expected) :
    accept ticket reply state = state := by
  simp [accept, h, hne]

/-- From a ready query and an empty queue, a client activation and two deliveries perform
the handler call. For each answer the handler returns, the client resumes its continuation
and the transcript records the answer with the client identity. -/
theorem run_roundtrip (impl : Handler (StateT S m) p) (id : Client)
    (state : State Client p α S) (a : p.A) (next : p.B a → FreeM p α)
    (hclient : state.clients id = .ready (FreeM.lift a >>= next)) (hqueue : state.queue = []) :
    run impl [.client id, .deliver, .deliver] state = (do
      let (answer, service) ← (impl a).run state.service
      pure { state with
        clients := Function.update state.clients id (.ready (next answer))
        service
        queue := []
        nextTicket := state.nextTicket + 1
        transcript := state.transcript ++ [⟨id, ⟨a, answer⟩⟩] }) := by
  simp [run, step, emit_ready_lift_bind hclient, deliver, hqueue, accept]

end Interaction.Execution.RequestNetwork

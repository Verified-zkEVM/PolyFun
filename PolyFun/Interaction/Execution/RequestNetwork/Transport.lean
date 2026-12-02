/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Execution.RequestNetwork

/-!
# Transporting FIFO executions along component identities

A bijection of static component identities transports the complete runtime, including waiting
clients, queued requests and responses, and delivered transcripts. Transporting the schedule
along the same bijection commutes with execution in any lawful monad. The commutation is an
equality of monadic computations and therefore preserves sampling effects. It assumes no
reassociation of nested scheduler choices.

## Main definitions

* `Interaction.Execution.RequestNetwork.Envelope.rename`,
  `Interaction.Execution.RequestNetwork.Activation.rename`,
  `Interaction.Execution.RequestNetwork.State.rename`: transport of queued traffic, schedules and
  runtime states along a bijection of client identities.

## Main statements

* `Interaction.Execution.RequestNetwork.emit_rename`,
  `Interaction.Execution.RequestNetwork.accept_rename`,
  `Interaction.Execution.RequestNetwork.deliver_rename`,
  `Interaction.Execution.RequestNetwork.step_rename`: each runtime operation commutes with renaming.
* `Interaction.Execution.RequestNetwork.run_rename`: execution of a finite schedule commutes
  with transport of the schedule and the state.
-/

public section

namespace Interaction.Execution.RequestNetwork

open PFunctor

-- Delivery constructs dependent packets explicitly before applying their public transport laws.
attribute [local implicit_reducible] PFunctor.Idx

variable {Client Client' α S : Type} {p : PFunctor.{0, 0}}

/-- Transport both kinds of queued traffic while retaining their unique tickets. -/
@[expose] def Envelope.rename (e : Client ≃ Client') :
    Envelope Client p → Envelope Client' p
  | .request id ticket a => .request (e id) ticket a
  | .response ticket reply => .response ticket (reply.mapSender e)

/-- Relabel a schedule without changing its ordering or delivery fuel. -/
@[expose] def Activation.rename (e : Client ≃ Client') : Activation Client → Activation Client'
  | .client id => .client (e id)
  | .deliver => .deliver

/-- Transport the complete state; private service state and ticket allocation are shared. -/
@[expose] def State.rename (e : Client ≃ Client') (state : State Client p α S) :
    State Client' p α S where
  clients := fun id => state.clients (e.symm id)
  service := state.service
  queue := state.queue.map (Envelope.rename e)
  nextTicket := state.nextTicket
  transcript := state.transcript.map (Interface.RoutedPacket.mapSender e)

variable [DecidableEq Client] [DecidableEq Client']

private theorem update_rename (e : Client ≃ Client') (clients : Client → ClientState p α)
    (id : Client) (next : ClientState p α) :
    Function.update (fun id => clients (e.symm id)) (e id) next =
      fun id' => Function.update clients id next (e.symm id') := by
  funext id'
  by_cases h : id' = e id
  · subst id'; simp
  · have h' : e.symm id' ≠ id := fun heq => h (by simpa using congrArg e heq)
    simp [Function.update_of_ne h, Function.update_of_ne h']

/-- Emission commutes with relabeling, including the client's waiting continuation. -/
theorem emit_rename (e : Client ≃ Client') (id : Client) (state : State Client p α S) :
    emit (e id) (state.rename e) = (emit id state).rename e := by
  have hrename : (state.rename e).clients (e id) = state.clients id := by
    simp [State.rename]
  cases h : state.clients id with
  | waiting ticket a next =>
      rw [emit_waiting (e id) (state.rename e) ticket a next (hrename.trans h),
        emit_waiting id state ticket a next h]
  | ready program =>
      cases program with
      | pure value =>
          rw [emit_ready_pure (hrename.trans h), emit_ready_pure h]
      | liftBind a next =>
          rw [emit_ready_lift_bind (a := a) (next := next) (hrename.trans h),
            emit_ready_lift_bind (a := a) (next := next) h]
          simp [State.rename, Envelope.rename, update_rename]

variable [DecidableEq p.A]

/-- Accepting a typed response commutes with relabeling its destination client. -/
theorem accept_rename (e : Client ≃ Client') (ticket : ℕ)
    (reply : Interface.RoutedPacket p Client) (state : State Client p α S) :
    accept ticket (reply.mapSender e) (state.rename e) = (accept ticket reply state).rename e := by
  rcases reply with ⟨sender, packet⟩
  rw [Interface.RoutedPacket.mapSender_mk]
  cases h : state.clients sender with
  | ready program => simp [accept, State.rename, h]
  | waiting expected a next =>
      by_cases ht : ticket = expected <;> by_cases ha : packet.1 = a <;>
        simp [accept, State.rename, h, ht, ha, update_rename,
          Interface.RoutedPacket.mapSender_mk]

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- FIFO delivery commutes with renaming component identities, with the service's effects intact. -/
theorem deliver_rename (impl : Handler (StateT S m) p) (e : Client ≃ Client')
    (state : State Client p α S) :
    deliver impl (state.rename e) = State.rename e <$> deliver impl state := by
  cases h : state.queue with
  | nil => simp [deliver, State.rename, h]
  | cons packet rest =>
      cases packet with
      | request id ticket a =>
          simp [deliver, State.rename, h, Envelope.rename]
      | response ticket reply =>
          simpa only [deliver, State.rename, h, List.map_cons, Envelope.rename, map_pure] using
            congrArg (pure (f := m)) (accept_rename e ticket reply { state with queue := rest })

/-- The same relabeling applies to client activations and packet-delivery activations. -/
theorem step_rename (impl : Handler (StateT S m) p) (e : Client ≃ Client')
    (activation : Activation Client) (state : State Client p α S) :
    step impl (activation.rename e) (state.rename e) =
      State.rename e <$> step impl activation state := by
  cases activation with
  | client id => simp [step, Activation.rename, emit_rename]
  | deliver => exact deliver_rename impl e state

/-- Renaming an explicit schedule transports all pending traffic and its sampled execution. -/
theorem run_rename (impl : Handler (StateT S m) p) (e : Client ≃ Client')
    (schedule : List (Activation Client)) (state : State Client p α S) :
    run impl (schedule.map (Activation.rename e)) (state.rename e) =
      State.rename e <$> run impl schedule state := by
  induction schedule generalizing state with
  | nil => simp [run]
  | cons action rest ih =>
      simp only [List.map_cons, run, step_rename, bind_map_left, map_bind]
      congr 1
      funext next
      exact ih next

end Interaction.Execution.RequestNetwork

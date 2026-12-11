/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

import all PolyFun.Interaction.Concurrent.Spec
import all PolyFun.Interaction.Concurrent.Frontier
import all PolyFun.Interaction.Concurrent.Control
import all PolyFun.Interaction.Concurrent.Independence
import all PolyFun.Interaction.Concurrent.Trace
import all PolyFun.Interaction.Concurrent.Interleaving
import all PolyFun.Interaction.Concurrent.Process
import all PolyFun.Interaction.Concurrent.Profile
import all PolyFun.Interaction.Concurrent.Current
import all PolyFun.Interaction.Concurrent.Machine
import all PolyFun.Interaction.Concurrent.Execution
import all PolyFun.Interaction.Concurrent.Policy
import all PolyFun.Interaction.Concurrent.Tree
import all PolyFun.Interaction.Concurrent.Run
import all PolyFun.Interaction.Concurrent.Fairness
import all PolyFun.Interaction.Concurrent.Liveness
import all PolyFun.Interaction.Concurrent.Observation
import all PolyFun.Interaction.Concurrent.Refinement
import all PolyFun.Interaction.Concurrent.MutualSafetyRefinement
import all PolyFun.Interaction.Concurrent.Equivalence
public import PolyFun.Interaction.Concurrent.Equivalence
public import PolyFun.Interaction.Concurrent.Execution
public import PolyFun.Interaction.Concurrent.Fairness
public import PolyFun.Interaction.Concurrent.Independence
public import PolyFun.Interaction.Concurrent.Interleaving
public import PolyFun.Interaction.Concurrent.Liveness
public import PolyFun.Interaction.Concurrent.Machine
public import PolyFun.Interaction.Concurrent.Observation
public import PolyFun.Interaction.Concurrent.Policy
public import PolyFun.Interaction.Concurrent.Refinement
public import PolyFun.Interaction.Concurrent.Run
public import PolyFun.Interaction.Concurrent.Tree

/-!
# Concurrent interaction examples

Small definitional examples for the concurrent layer:

* binary structural parallelism;
* frontier events and residuals;
* per-party observation profiles over concurrently live components;
* scheduler ownership versus atomic payload ownership;
* the combined current local view of the next frontier event;
* process executions, controller paths and observed local traces;
* interleaving equivalence under commuting independent steps;
* executable scheduler and controller policies over finite traces;
* run observations, and weak and strong fairness of a ticketed run;
* chaining `.trans` on the `refl` of each process-equivalence alias;
* flat machines compiled to processes.
-/

@[expose] public section

universe u

namespace Interaction
namespace Concurrent
namespace Examples

/-- Three parties for the toy concurrent examples: two honest parties and a
network adversary. -/
inductive Party where
  | alice
  | bob
  | adv

deriving instance DecidableEq for Party

/-- One atomic message-delivery step whose payload is a pair of a public header
and a private payload bit. -/
def delivery : Spec :=
  .node (Nat × Bool) (fun _ => .done)

/-- A profile where Alice originates the payload, Bob sees the whole message,
and the adversary sees only the public header. -/
def deliveryProfile : Profile Party delivery :=
  .node (fun
      | .alice => .pick
      | .bob => .observe
      | .adv => .react ⟨Nat, Prod.fst⟩)
    (fun _ => .done)

/-- A second atomic node that only Bob fully observes, while the adversary
learns nothing. -/
def ack : Spec :=
  .node Bool (fun _ => .done)

/-- Local observations for the acknowledgement node. -/
def ackProfile : Profile Party ack :=
  .node (fun
      | .alice => .hidden
      | .bob => .observe
      | .adv => .hidden)
    (fun _ => .done)

/-- A concurrent system where delivery and acknowledgement are both live. -/
def inFlight : Spec :=
  .par delivery ack

/-- The corresponding concurrent observation profile. -/
def inFlightProfile : Profile Party inFlight :=
  .par deliveryProfile ackProfile

/-- Control ownership for the delivery step: Alice chooses the payload. -/
def deliveryControl : Control Party delivery :=
  .node .alice (fun _ => .done)

/-- Control ownership for the acknowledgement step: Bob chooses the bit. -/
def ackControl : Control Party ack :=
  .node .bob (fun _ => .done)

/-- The adversary controls scheduling between the two concurrently live
subsystems, while Alice and Bob still control their respective atomic nodes. -/
def inFlightControl : Control Party inFlight :=
  .par .adv deliveryControl ackControl

/-! `Profile.observe` tags each event with its side and applies the party's view, and
`Profile.residual` finishes only the side that fired. These fail if an event is mis-tagged, the
adversary sees the private payload bit, or the residual keeps the wrong side. -/

example :
    Profile.observe Party.adv inFlightProfile (.left (.move (5, false))) =
      (Sum.inl (α := Nat) (β := PUnit) 5) := rfl

example :
    Profile.observe Party.adv inFlightProfile (.right (.move true)) = Sum.inr PUnit.unit := rfl

example :
    Profile.residual inFlightProfile (.left (.move (7, true))) = .par .done ackProfile := rfl

example :
    Profile.residual inFlightProfile (.right (.move false)) = .par deliveryProfile .done := rfl

/-! With both sides live, the adversary owns the scheduling choice: `scheduler?` and `current?`
report it, and `controllers` puts it before the node owner. These fail if the scheduler is
dropped, reordered or not preferred. -/

example : Control.scheduler? inFlightControl = some .adv := rfl

example : Control.current? inFlightControl = some .adv := rfl

example :
    Control.controllers inFlightControl (.left (.move (5, false))) = [.adv, .alice] := rfl

example :
    Control.controllers inFlightControl (.right (.move true)) = [.adv, .bob] := rfl

def afterDelivery : Control Party (.par .done ack) :=
  Control.residual inFlightControl (.left (.move (7, true)))

/-! Liveness is decidable: a quiescent `par` is not live, while a residual with one live side is. -/

example : afterDelivery.IsLive := by decide

example : ¬ (Control.residual afterDelivery (.right (.move false))).IsLive := by decide

/-! Once one side has finished there is no scheduling choice: `scheduler?` is `none`, and
`current?` and `controllers` collapse to the surviving side's owner. These fail if a vacuous
scheduler is still credited. -/

example : Control.scheduler? afterDelivery = none := rfl

example : Control.current? afterDelivery = some .bob := rfl

example : Control.controllers afterDelivery (.right (.move false)) = [.bob] := rfl

/-! With both sides live, the scheduler picks the whole frontier event and observes it unchanged,
while every other party sees its profile observation, side-tagged and wrapped in `PLift`. These
fail if a party gets the wrong view or loses the side tag. -/

example :
    Current.view Party.adv inFlightControl inFlightProfile = Multiparty.ViewMode.pick := rfl

example :
    Current.observe Party.adv inFlightControl inFlightProfile
      (Front.left (.move (5, false))) =
      (Front.left (.move (5, false))) := rfl

example :
    Current.observe Party.alice inFlightControl inFlightProfile (.left (.move (5, false))) =
      (show PLift (Sum (Nat × Bool) PUnit) from ⟨Sum.inl (5, false)⟩) := rfl

example :
    Current.observe Party.bob inFlightControl inFlightProfile (.right (.move true)) =
      (show PLift (Sum (Nat × Bool) Bool) from ⟨Sum.inr true⟩) := rfl

def afterDeliveryProfile : Profile Party (.par .done ack) :=
  Profile.residual inFlightProfile (.left (.move (7, true)))

/-! After delivery only Bob's side is live: `Current.controller?` gives Bob, `Current.scheduler?`
gives `none`, and each view collapses to the surviving node without a branch tag. These fail if
the two re-exported abbrevs are swapped or the scheduler keeps its pick. -/

example : Current.controller? afterDelivery = some .bob := rfl

example : Current.scheduler? afterDelivery = none := rfl

example :
    Current.view Party.bob afterDelivery afterDeliveryProfile = Multiparty.ViewMode.pick := rfl

example :
    Current.view Party.adv afterDelivery afterDeliveryProfile = Multiparty.ViewMode.hidden := rfl

/-- A concrete structural trace where the adversary schedules delivery first and the
remaining acknowledgement second. -/
def deliveryThenAck : Trace inFlight :=
  .step (.left (.move (7, true)))
    (.step (.right (.move false)) (Trace.doneOfNotLive (by decide)))

/-- The dynamic process compiled from the structural tree frontend. -/
def inFlightProcess : Process (Tree.State Party) Party :=
  Tree.toProcess (Party := Party)

/-- The packaged initial structural state of the in-flight system. -/
def inFlightState : Tree.State Party :=
  Tree.init inFlightControl inFlightProfile

/-- The process execution induced by `deliveryThenAck`. -/
def deliveryThenAckExec :
    Process.Trace inFlightProcess inFlightState :=
  Tree.ofLinearization inFlightControl inFlightProfile deliveryThenAck

/-! A structural trace compiles to a process execution whose controllers and controller paths are
pinned in both scheduling orders, and whose observed traces have one entry per step, hidden nodes
included. These fail if linearization loses the residual control, reorders path entries, or the
observation functions stop reducing. -/

example :
    Process.Trace.currentControllers deliveryThenAckExec = [some .adv, some .bob] := rfl

example :
    Process.Trace.controllerPaths deliveryThenAckExec = [[.adv, .alice], [.bob]] := rfl

example :
    (Process.ObservedTrace.ofTrace Party.bob inFlightProcess deliveryThenAckExec).length =
      2 := rfl

/-- A concrete structural trace where the adversary schedules the acknowledgement before
the delivery event. -/
def ackThenDelivery : Trace inFlight :=
  .step (.right (.move true))
    (.step (.left (.move (9, false))) (Trace.doneOfNotLive (by decide)))

/-- The process execution induced by `ackThenDelivery`. -/
def ackThenDeliveryExec :
    Process.Trace inFlightProcess inFlightState :=
  Tree.ofLinearization inFlightControl inFlightProfile ackThenDelivery

example :
    Process.Trace.controllerPaths ackThenDeliveryExec = [[.adv, .bob], [.alice]] := rfl

example :
    ((Step.observe Party.adv inFlightState.currentStep
      (inFlightState.pathOfEvent (.right (.move true)))).length = 1) := rfl

/-! Independent events commute: the two orders of delivery and acknowledgement are related by one
`Trace.Equiv.swap`. Two moves of one atomic node are not independent, while two moves on opposite
sides of the `par` are. These fail if `swap` stops applying to concretely written traces or
`Independent` relates alternative moves. -/

def deliveryEvent : Front inFlight :=
  .left (.move (4, true))

def ackEvent : Front inFlight :=
  .right (.move false)

def leftThenRight : Trace inFlight :=
  .step deliveryEvent
    (.step (Independent.afterLeft (Independent.left_right (.move (4, true)) (.move false)))
      (Trace.doneOfNotLive (by decide)))

def rightThenLeft : Trace inFlight :=
  .step ackEvent
    (.step (Independent.afterRight (Independent.left_right (.move (4, true)) (.move false)))
      (Trace.doneOfNotLive (by decide)))

example : Trace.Equiv leftThenRight rightThenLeft :=
  .swap (Independent.left_right (.move (4, true)) (.move false)) (Trace.doneOfNotLive (by decide))

example : IsEmpty (Independent (S := delivery) (.move (1, true)) (.move (2, false))) := ⟨nofun⟩

example : Nonempty (Independent (S := inFlight) (.left (.move (4, true))) (.right (.move false))) :=
  ⟨.left_right (.move (4, true)) (.move false)⟩

/-- When both sides of a live `par` are available, prefer the left branch. -/
def preferLeft : Process.StepPolicy inFlightProcess :=
  fun {p} tr =>
    match p with
    | ⟨.par _ _, .par _ leftControl rightControl, _⟩ =>
        match tr with
        | ⟨event, _⟩ =>
            match decide leftControl.IsLive, decide rightControl.IsLive, event with
            | true, true, .left _ => true
            | true, true, .right _ => false
            | _, _, _ => true
    | _ => true

/-! `Trace.respects` conjoins a policy's verdict on every step: preferring the left branch accepts
delivery first and rejects acknowledgement first, and `byController` reads each step's head
controller. These fail if a rejected step is ignored or the wrong controller is read. -/

example : Process.Trace.respects preferLeft deliveryThenAckExec = true := rfl

example : Process.Trace.respects preferLeft ackThenDeliveryExec = false := rfl

example :
    Process.Trace.respects (Process.StepPolicy.byController (fun | .bob => false | _ => true))
      deliveryThenAckExec = false := rfl

example :
    Process.Trace.respects (Process.StepPolicy.byController (fun | .bob => false | _ => true))
      ackThenDeliveryExec = true := rfl

section PhaseOneExamples

/-- Node semantics for a tiny looping process:
the adversary actively chooses the boolean step, Bob observes it, and Alice is
hidden from it. -/
def loopNode : NodeProfile Party Bool where
  controllers := fun _ => [.adv]
  views
    | .adv => .pick
    | .bob => .observe
    | .alice => .hidden

/-- A tiny one-state looping process used to exercise runs, tickets, fairness,
and refinement. -/
def loopProcess : Process PUnit Party :=
  ProcessOver.ofStep PUnit fun _ =>
    { tree := .node Bool (fun _ => .done)
      semantics := ⟨loopNode, fun _ => PUnit.unit⟩
      next := fun _ => PUnit.unit }

/-- A ticketed view of `loopProcess` using the chosen boolean as the stable
ticket. -/
def loopTicketed : Process.Ticketed Party where
  State := PUnit
  toDynSystem := loopProcess
  Ticket := Bool
  ticket := fun _ tr =>
    match tr with
    | ⟨b, _⟩ => b

/-- A simple always-true infinite run of `loopProcess`. -/
def trueRun : Process.Run loopProcess where
  state _ := PUnit.unit
  dir _ := ⟨true, PUnit.unit⟩
  next_state _ := rfl

/-! Runs of the one-state loop: `ticketsUpTo` and `observationsUpTo` evaluate on concrete runs, and
the always-`true` run is strongly fair for the ticket `true` but not weakly fair for `false`, which
stays enabled and never fires. These fail if the run projections stop reducing or list tickets out
of order, or if the fairness predicates stop telling the two tickets apart. -/

/-- A run of `loopProcess` that chooses `true` at steps zero and one and `false` afterwards. -/
def trueTwiceRun : Process.Run loopProcess where
  state _ := PUnit.unit
  dir n := ⟨decide (n < 2), PUnit.unit⟩
  next_state _ := rfl

/-- The tickets come out one per step, in order, from step zero: the reversed list, a list shifted
by any number of steps, one that skips every other step and one that repeats the first ticket all
differ from `[true, true, false, false]`. -/
example :
    Process.Run.ticketsUpTo loopTicketed.ticket trueTwiceRun 4 = [true, true, false, false] := by
  simp [PFunctor.DynSystem.Run.ticket, PFunctor.DynSystem.Run.tail, loopTicketed, trueTwiceRun]

example :
    (Observation.Process.Run.observationsUpTo Party.adv trueRun 2).length = 2 := rfl

/-- The ticket `false` stays enabled and never fires on `trueRun`, so weak fairness fails for it;
the strong-fairness example below is the member. -/
example : ¬ Process.Ticketed.WeakFairOn loopTicketed trueRun false := by
  intro h
  have hfired := h (Filter.Eventually.of_forall fun _ => ⟨⟨false, PUnit.unit⟩, rfl⟩)
  rw [ProcessOver.Run.infinitelyOften_iff] at hfired
  obtain ⟨n, -, hn⟩ := hfired 0
  simp [ProcessOver.Ticketed.firedAt, loopTicketed, trueRun] at hn

example :
    Process.Ticketed.StrongFairOn loopTicketed trueRun true := by
  intro _
  rw [ProcessOver.Run.infinitelyOften_iff]
  intro N
  refine ⟨N, Nat.le_refl _, ?_⟩
  simp [ProcessOver.Ticketed.firedAt, loopTicketed, trueRun]

/-- A trivial system wrapper around `loopProcess`. -/
def loopSystem : Process.SafetySpec Party where
  State := PUnit
  toDynSystem := loopProcess
  Init _ := True
  Assumptions _ := True
  Safe _ := True

/-! `.trans` resolves on the value that each equivalence alias's `refl` returns only while that
`refl` returns the alias type, not the generic `MutualSafetyRefinement` (see the alias-layer notes
in `docs/development/troubleshooting.md`). Each chain fails if its alias's `refl` loses that type;
the last example is the control. -/

example : Equivalence.Controller loopSystem loopSystem :=
  (Equivalence.Controller.refl loopSystem).trans
    (Equivalence.Controller.refl loopSystem)

example : Equivalence.ControllerPath loopSystem loopSystem :=
  (Equivalence.ControllerPath.refl loopSystem).trans
    (Equivalence.ControllerPath.refl loopSystem)

example : Equivalence.Trace loopSystem loopSystem
    loopTicketed.ticket loopTicketed.ticket :=
  (Equivalence.Trace.refl loopSystem loopTicketed.ticket).trans
    (Equivalence.Trace.refl loopSystem loopTicketed.ticket)

example : Equivalence.Ticket loopSystem loopSystem
    loopTicketed.ticket loopTicketed.ticket :=
  (Equivalence.Ticket.refl loopSystem loopTicketed.ticket).trans
    (Equivalence.Ticket.refl loopSystem loopTicketed.ticket)

example : Equivalence.Observation Party.bob loopSystem loopSystem :=
  (Equivalence.Observation.refl Party.bob loopSystem).trans Party.bob
    (Equivalence.Observation.refl Party.bob loopSystem)

example : Equivalence.Trace loopSystem loopSystem loopTicketed.ticket loopTicketed.ticket := by
  fail_if_success
    exact (show Refinement.MutualSafetyRefinement loopSystem loopSystem _ _ from
      Equivalence.Trace.refl loopSystem loopTicketed.ticket).trans
        (Equivalence.Trace.refl loopSystem loopTicketed.ticket)
  exact Equivalence.Trace.refl loopSystem loopTicketed.ticket

end PhaseOneExamples

section MachineExamples

/-! ## Flat machines as processes

`Machine.toProcess` compiles each state of a machine built with `Machine.mk'` to a one-node step
over its enabled events. The check fails if the successor is not the machine step on the chosen
event (`true` gives 4, not 3). -/

/-- A counter machine via the classical constructor: at every state a boolean
event is enabled — `true` increments, `false` stays. -/
def counterMachine : Machine ℕ :=
  Machine.mk' ℕ (fun _ => Bool) (fun n b => if b then n + 1 else n)

/-- Node semantics for compiling the counter machine into a process. -/
def counterProfile :
    (σ : ℕ) → NodeProfile Party (counterMachine.Enabled σ) :=
  fun _ => { controllers := fun _ => [.adv], views := fun _ => .observe }

/-- The one-node-step process compiled from the counter machine. -/
def counterProcess : Process ℕ Party := counterMachine.toProcess counterProfile

example : (counterProcess.step (3 : ℕ)).next ⟨true, PUnit.unit⟩ = (4 : ℕ) := rfl

end MachineExamples

end Examples
end Concurrent
end Interaction

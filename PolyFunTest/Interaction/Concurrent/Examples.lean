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
* process executions and controller paths;
* executable scheduler and controller policies over finite traces;
* weak and strong fairness of a ticketed run;
* flat machines as dynamical systems.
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

example :
    Profile.observe Party.adv inFlightProfile (.left (.move (5, false))) =
      (Sum.inl (α := Nat) (β := PUnit) 5) := rfl

example :
    Profile.observe Party.adv inFlightProfile (.right (.move true)) = Sum.inr PUnit.unit := rfl

example :
    Profile.residual inFlightProfile (.left (.move (7, true))) = .par .done ackProfile := rfl

example :
    Profile.residual inFlightProfile (.right (.move false)) = .par deliveryProfile .done := rfl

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

example : Control.scheduler? afterDelivery = none := rfl

example : Control.current? afterDelivery = some .bob := rfl

example : Control.controllers afterDelivery (.right (.move false)) = [.bob] := rfl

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

example :
    Process.Trace.currentControllers deliveryThenAckExec = [some .adv, some .bob] := rfl

example :
    Process.Trace.controllerPaths deliveryThenAckExec = [[.adv, .alice], [.bob]] := rfl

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

example :
    Process.Run.ticketsUpTo loopTicketed.ticket trueRun 3 = [true, true, true] := by
  simp only [ProcessOver.Run.ticketsUpTo_succ, ProcessOver.Run.ticketsUpTo_zero,
    PFunctor.DynSystem.Run.ticket, PFunctor.DynSystem.Run.tail, loopTicketed, trueRun]

example :
    Process.Ticketed.WeakFairOn loopTicketed trueRun true := by
  intro _
  rw [ProcessOver.Run.infinitelyOften_iff]
  intro N
  refine ⟨N, Nat.le_refl _, ?_⟩
  simp [ProcessOver.Ticketed.firedAt, loopTicketed, trueRun]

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

/-! `.trans` resolves on the value that `Equivalence.Controller.refl` returns, which needs `refl`
to return the alias type rather than the generic one. -/

example : Equivalence.Controller loopSystem loopSystem :=
  (Equivalence.Controller.refl loopSystem).trans
    (Equivalence.Controller.refl loopSystem)

end PhaseOneExamples

section MachineExamples

/-! ## Flat machines as dynamical systems

`Machine` is `PFunctor.DynSystem PFunctor.univ`, so the classical vocabulary
(`mk'`, `Enabled`, `step`) coexists with the whole dynamical-system toolkit
(`out`, `ObsEq`, `SafetySpec`, …) via dot notation through the abbrev. -/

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

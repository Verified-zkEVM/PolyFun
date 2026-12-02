/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Basic

/-!
# Labels, tickets, and verification predicates for dynamical systems

This file attaches comparison data to the transitions of a `p`-dynamical system: event labels,
scheduling tickets, and the predicates of a safety-verification problem. The data stays out of
`DynSystem` itself to keep the core dynamics minimal. Concrete steps and their relations are in
`PolyFun/PFunctor/Dynamical/Basic.lean` as `DynSystem.Step` and `DynSystem.StepRel`.

Instantiating `p` gives the corresponding bundles for the concrete system notions built on
`DynSystem`, such as concurrent machines and processes.

## Main definitions

* `PFunctor.DynSystem.EventMap`: assigns an external label to a transition given its source
  state and direction. Refinement can preserve these labels, and runs can compare them.
* `PFunctor.DynSystem.Labeled`: a machine bundled with an event map.
* `PFunctor.DynSystem.TicketMap`: assigns a stable scheduling obligation identifier to a
  transition. Fairness and liveness statements can quantify over these tickets independently
  of the state-dependent direction types.
* `PFunctor.DynSystem.Ticketed`: a machine bundled with a ticket map.
* `PFunctor.DynSystem.SafetySpec`: a machine together with an initial-state predicate, ambient
  assumptions on states, and a safety predicate on states.
-/

@[expose] public section

universe u uA uB w

namespace PFunctor

namespace DynSystem

variable {p : PFunctor.{uA, uB}}

/-- A stable external label for each transition of a dynamical system: at each
state, an assignment of an `Event` to every direction at the exposed position. -/
abbrev EventMap {S : Type u} (s : DynSystem S p) (Event : Type w) :=
  (st : S) → p.B (s.expose st) → Event

/-- A stable obligation identifier for each transition of a dynamical system.

Unlike the direction itself, a ticket is meant to persist across different
representations of the same scheduling obligation. Fairness and liveness
layers therefore quantify over tickets rather than over the direction type of
one particular state. -/
abbrev TicketMap {S : Type u} (s : DynSystem S p) (Ticket : Type w) :=
  (st : S) → p.B (s.expose st) → Ticket

set_option linter.checkUnivs false in
/-- A dynamical system equipped with a stable external event label for each
transition. This is the smallest bundle supporting statements about observable
event traces. -/
-- The system's state/interface universes and the event-label universe (`w`) are independent.
structure Labeled (p : PFunctor.{uA, uB}) extends Machine.{u} p where
  /-- The type of observable external event labels. -/
  Event : Type w
  /-- The assignment of an event label to each transition. -/
  event : toMachine.toDynSystem.EventMap Event

set_option linter.checkUnivs false in
/-- A dynamical system equipped with a stable ticket for each transition. This
is the entry point for fairness and liveness statements. -/
-- The system's state/interface universes and the ticket universe (`w`) are independent.
structure Ticketed (p : PFunctor.{uA, uB}) extends Machine.{u} p where
  /-- The type of stable scheduling-obligation identifiers. -/
  Ticket : Type w
  /-- The assignment of a ticket to each transition. -/
  ticket : toMachine.toDynSystem.TicketMap Ticket

/-- A safety-verification problem: dynamics together with initial states,
ambient assumptions, and the state predicate to be established.

These predicates are independent of the dynamics. They stay out of `DynSystem`
and are bundled only for verification statements. -/
-- The system's state universe (`u`) and interface universes are independent.
structure SafetySpec (p : PFunctor.{uA, uB}) extends Machine.{u} p where
  /-- The predicate characterizing the system's initial states. -/
  Init : State → Prop
  /-- The ambient assumptions imposed on states. -/
  Assumptions : State → Prop := fun _ => True
  /-- The safety predicate that states are required to satisfy. -/
  Safe : State → Prop := fun _ => True

end DynSystem

end PFunctor

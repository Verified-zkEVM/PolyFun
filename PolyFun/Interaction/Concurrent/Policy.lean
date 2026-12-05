/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Execution

/-!
# Executable step policies for dynamic concurrent processes

A step policy is a Boolean test on one complete step of a process
`Interaction.Concurrent.ProcessOver`: it sees the current residual state and the path chosen for
the step, and allows or forbids that step. A finite trace respects a policy when the policy
allows every step of the trace. Policies express rules that can be checked step by step, such as
scheduler rules, authorization filters, event allowlists and ticket filters. They constrain
finite executions only. Fairness and liveness conditions on infinite runs are in
`PolyFun/Interaction/Concurrent/Fairness.lean` and
`PolyFun/Interaction/Concurrent/Liveness.lean`.

## Main definitions

* `Interaction.Concurrent.ProcessOver.StepPolicy`: a Boolean test on one complete process step.
* `Interaction.Concurrent.ProcessOver.StepPolicy.byController`,
  `Interaction.Concurrent.ProcessOver.StepPolicy.byPath`,
  `Interaction.Concurrent.ProcessOver.StepPolicy.byEvent`,
  `Interaction.Concurrent.ProcessOver.StepPolicy.byTicket`: policies that test the current
  controller, the controller path, the event label or the ticket of a step.
* `Interaction.Concurrent.ProcessOver.Trace.respects`: every step of a finite trace satisfies a
  policy.
* `Interaction.Concurrent.Process.StepPolicy`: the closed-world version.

## Main statements

* `Interaction.Concurrent.ProcessOver.Trace.respects_top`: every trace respects the policy that
  allows every step.
-/

public section

universe u v w w₂ w₃

namespace Interaction
namespace Concurrent
namespace ProcessOver

/--
`StepPolicy process` is an executable constraint on one complete process step.

A policy sees:

* the current residual process state `p`;
* the concrete sequential path `tr` chosen for the current step protocol
  `process.step p`.

It returns `true` when that step is allowed and `false` when it is forbidden.
-/
abbrev StepPolicy
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} (process : ProcessOver P Γ) :=
  {p : process.Proc} → (process.step p).tree.Path → Bool

namespace StepPolicy

/-- The permissive policy that allows every step path. -/
def top
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ} : StepPolicy process :=
  fun _ => true

/-- Conjunction of two step policies. A step is allowed exactly when both
component policies allow it. -/
def inter
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    (left right : StepPolicy process) : StepPolicy process :=
  fun tr => left tr && right tr

/--
`byController resolve allow` constrains only the current controlling party of
the concrete step path, after projecting the generic context into
`StepContext`. A step with no controller is allowed.
-/
def byController
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Party : Type u}
    {P : Type v} {process : ProcessOver P Γ}
    (resolve : Interaction.TypeTree.Node.ContextHom Γ (StepContext Party))
    (allow : Party → Bool) : StepPolicy process :=
  fun {p} tr =>
    match ((process.step p).mapContext resolve).currentController? tr with
    | some controller => allow controller
    | none => true

/--
`byPath resolve allow` constrains the full controller path of the concrete step
path, after projecting the generic context into `StepContext`.
-/
def byPath
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Party : Type u}
    {P : Type v} {process : ProcessOver P Γ}
    (resolve : Interaction.TypeTree.Node.ContextHom Γ (StepContext Party))
    (allow : List Party → Bool) : StepPolicy process :=
  fun {p} tr => allow (((process.step p).mapContext resolve).controllerPath tr)

/--
`byEvent eventMap allow` constrains the stable event label induced by the
path-level event map `eventMap`.
-/
def byEvent
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {Event : Type w₃}
    (eventMap : process.EventMap Event)
    (allow : Event → Bool) : StepPolicy process :=
  fun {p} tr => allow (eventMap p tr)

/--
`byTicket ticketMap allow` constrains the stable ticket attached to each step
path by `ticketMap`.
-/
def byTicket
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {Ticket : Type w₃}
    (ticketMap : process.TicketMap Ticket)
    (allow : Ticket → Bool) : StepPolicy process :=
  fun {p} tr => allow (ticketMap p tr)

end StepPolicy

namespace Trace

/--
`respects policy trace` checks whether every step of the finite process
execution `trace` satisfies the executable step policy `policy`.
-/
@[expose]
def respects
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    (policy : StepPolicy process) :
    {p : process.Proc} → Trace process p → Bool
  | _, .done _ => true
  | _, .step tr tail => policy tr && respects policy tail

@[simp, grind =]
theorem respects_top
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {p : process.Proc} (trace : Trace process p) :
    respects StepPolicy.top trace = true := by
  induction trace with
  | done _ => rfl
  | step tr tail ih => simp [Trace.respects, StepPolicy.top, ih]

end Trace

end ProcessOver

namespace Process

/-- The closed-world specialization of `ProcessOver.StepPolicy`. -/
abbrev StepPolicy {Party : Type u} {P : Type v} (process : Process P Party) :=
  ProcessOver.StepPolicy process

namespace StepPolicy

/-- The permissive closed-world step policy. -/
abbrev top {Party : Type u} {P : Type v} {process : Process P Party} : StepPolicy process :=
  ProcessOver.StepPolicy.top

/-- Conjunction of closed-world step policies. -/
abbrev inter {Party : Type u} {P : Type v} {process : Process P Party}
    (left right : StepPolicy process) : StepPolicy process :=
  ProcessOver.StepPolicy.inter left right

/--
`byController allow` constrains only the current controlling party of the
concrete closed-world step path.
-/
abbrev byController {Party : Type u} {P : Type v} {process : Process P Party}
    (allow : Party → Bool) : StepPolicy process :=
  ProcessOver.StepPolicy.byController
    (resolve := Interaction.TypeTree.Node.ContextHom.id (StepContext Party))
    allow

/--
`byPath allow` constrains the full controller path of the concrete closed-world
step path.
-/
abbrev byPath {Party : Type u} {P : Type v} {process : Process P Party}
    (allow : List Party → Bool) : StepPolicy process :=
  ProcessOver.StepPolicy.byPath
    (resolve := Interaction.TypeTree.Node.ContextHom.id (StepContext Party))
    allow

/--
`byEvent eventMap allow` constrains the stable event label induced by the
path-level event map `eventMap`.
-/
abbrev byEvent {Party : Type u} {P : Type v} {process : Process P Party}
    {Event : Type w₃}
    (eventMap : process.EventMap Event)
    (allow : Event → Bool) : StepPolicy process :=
  ProcessOver.StepPolicy.byEvent eventMap allow

/--
`byTicket ticketMap allow` constrains the stable ticket attached to each
closed-world step path by `ticketMap`.
-/
abbrev byTicket {Party : Type u} {P : Type v} {process : Process P Party}
    {Ticket : Type w₃}
    (ticketMap : process.TicketMap Ticket)
    (allow : Ticket → Bool) : StepPolicy process :=
  ProcessOver.StepPolicy.byTicket ticketMap allow

end StepPolicy

namespace Trace

/--
`respects policy trace` checks whether every step of the finite closed-world
process execution `trace` satisfies the executable step policy `policy`.
-/
abbrev respects {Party : Type u} {P : Type v} {process : Process P Party}
    (policy : StepPolicy process) :
    {p : process.Proc} → Trace process p → Bool :=
  ProcessOver.Trace.respects policy

@[grind =]
theorem respects_top {Party : Type u} {P : Type v} {process : Process P Party}
    {p : process.Proc} (trace : Trace process p) :
    respects StepPolicy.top trace = true :=
  ProcessOver.Trace.respects_top trace

end Trace

end Process
end Concurrent
end Interaction

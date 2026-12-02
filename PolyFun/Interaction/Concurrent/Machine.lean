/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/

module

public import PolyFun.Interaction.Concurrent.Process

/-!
# State-indexed concurrent machines

A machine is the flat, transition-system presentation of a concurrent system: a global state
`σ`, a type `Enabled σ` of events that may happen next, and a successor state for each enabled
event. Many protocol models, including state-heavy distributed and cryptographic protocols, start
from this picture. A process (`Interaction.Concurrent.Process`) instead exposes one sequential
interaction step at each state, which suits models where the shape of the current interaction
matters.

`Interaction.Concurrent.Machine` is the dynamical system over the universe polynomial
`PFunctor.univ`: the exposed position at a state is the type of enabled events, and the update is
the successor state. The `PFunctor.DynSystem` results (behavior, runs, labels, tickets, safety
predicates) apply to machines directly. `Interaction.Concurrent.Machine.toProcess` turns each
enabled-event type into a one-node step and gives a process.

## Main definitions

* `Interaction.Concurrent.Machine`: a dynamical system over `PFunctor.univ`, with enabled events
  `Machine.Enabled` and successor function `Machine.step`.
* `Interaction.Concurrent.Machine.mk'`: a machine from its states, enabled events and successor
  function.
* `Interaction.Concurrent.Machine.SafetySpec`: a machine with initial states, assumptions and a
  safety predicate.
* `Interaction.Concurrent.Machine.toProcess`: a machine as a process, given the controllers and
  views of each enabled-event node.
* `Interaction.Concurrent.Machine.SafetySpec.toProcess`: the same translation for a machine
  safety specification, keeping its predicates.
-/

public section

universe u v

namespace Interaction
namespace Concurrent

/--
`Machine S` is the minimal state-indexed presentation of a concurrent system
with residual states `S`: a dynamical system over the universe polynomial. At
any residual state `σ`, the exposed position `Enabled σ` is the type of events
that may occur next, and `step σ e` is the successor state produced by choosing
the enabled event `e`.

This carrier intentionally contains only dynamics, to keep the core transition
semantics small and reusable. Event labels, fairness tickets, and
verification predicates are added by the generic `PFunctor.DynSystem` layers
(`DynSystem.Labeled`, `DynSystem.Ticketed`, `Machine.SafetySpec`, …). Controller
ownership and local views enter through the `semantics` argument of
`Machine.toProcess`.
-/
-- The state universe (`v`) and the enabled-event universe (`u`) are independent.
abbrev Machine (S : Type v) := PFunctor.DynSystem S PFunctor.univ.{u}

namespace Machine

/-- The events enabled at a given residual state: the machine's exposed
position, read as a type. -/
abbrev Enabled {S : Type v} (machine : Machine.{u, v} S) (σ : S) : Type u :=
  machine.expose σ

/-- The successor state produced by choosing an enabled event at a state: the
machine's transition function. -/
abbrev step {S : Type v} (machine : Machine.{u, v} S) (σ : S) (e : machine.Enabled σ) : S :=
  machine.update σ e

open scoped PFunctor in
/-- Build a machine from its state set, enabled-event family, and successor
function, using the classical field names. -/
@[expose]
def mk' (State : Type v) (Enabled : State → Type u) (step : (σ : State) → Enabled σ → State) :
    Machine.{u, v} State :=
  Enabled ⇆ step

@[simp] theorem enabled_mk' (State : Type v) (Enabled : State → Type u)
    (step : (σ : State) → Enabled σ → State) : (mk' State Enabled step).Enabled = Enabled := rfl

@[simp] theorem step_mk' (State : Type v) (Enabled : State → Type u)
    (step : (σ : State) → Enabled σ → State) : (mk' State Enabled step).step = step := rfl

set_option linter.checkUnivs false in
/--
`Machine.SafetySpec` is a machine-level safety-verification problem: dynamics,
initial states, ambient assumptions, and the safety predicate.
-/
-- The machine's state universe (`v`) and event universe (`u`) are independent.
abbrev SafetySpec := PFunctor.DynSystem.SafetySpec.{v} PFunctor.univ.{u}

/--
Compile a flat state-indexed machine into the continuation-based
`Concurrent.Process` core.

At each machine state `σ`, the enabled event type `Enabled σ` becomes a
one-node sequential interaction step, and choosing `e : Enabled σ` moves the
machine to `step σ e`. The supplied `semantics σ` gives that node its controllers and the
local view of each party. Use `toProcess` to state results about processes,
such as runs, refinement and fairness, for a transition-system model.
-/
def toProcess {Party : Type u} {S : Type v} (machine : Machine S)
    (semantics : (σ : S) → NodeProfile Party (machine.Enabled σ)) : Process S Party :=
  ProcessOver.ofStep S fun σ =>
    { tree := .node (machine.Enabled σ) (fun _ => .done)
      semantics := ⟨semantics σ, fun _ => PUnit.unit⟩
      next := fun
        | ⟨event, _⟩ => machine.step σ event }

/--
Lift `Machine.toProcess` from bare dynamics to `Process.SafetySpec` by reusing
the same initial-state, assumption, and safety predicates.
-/
def SafetySpec.toProcess {Party : Type u} (system : Machine.SafetySpec)
    (semantics : (σ : system.State) → NodeProfile Party (system.toDynSystem.expose σ)) :
    Process.SafetySpec Party :=
  { system with toMachine :=
      { system.toMachine with
        toDynSystem := Machine.toProcess system.toDynSystem semantics } }

end Machine
end Concurrent
end Interaction

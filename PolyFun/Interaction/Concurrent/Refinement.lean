/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `Admissible`, `Safe`, `Satisfies`
import all PolyFun.Interaction.Concurrent.Liveness
public import PolyFun.Interaction.Concurrent.Liveness
public import PolyFun.Interaction.Concurrent.Observation
public import PolyFun.PFunctor.Dynamical.Refinement

/-!
# Forward refinement for dynamic concurrent processes

A safety refinement from an implementation `impl` to a specification `spec`, both
`Interaction.Concurrent.ProcessOver.SafetySpec`s, is a forward simulation with these
obligations:

* a relation between implementation and specification states serves as the simulation invariant;
* every initial implementation state is related to some initial specification state;
* assumptions transfer from implementation states to related specification states;
* at related states, every complete implementation step path has a specification path such that
  the paths satisfy `matchStep` and the successor states are related;
* safety of a specification state implies safety of every related implementation state.

The step relation decides what each matched step must preserve: events, tickets, controller data
or local observations. With such a refinement, a safety property proved for the specification
under a fairness assumption holds for the implementation's own safety predicate when the
simulation carries the implementation's fairness assumption to the specification's.

`Interaction.Concurrent.Refinement.SafetyRefinement` is the dynamical-system
`PFunctor.DynSystem.SafetyRefinement` at the step polynomial, with step relations on complete step
paths (`Interaction.Concurrent.ProcessOver.StepRel`).

## Main definitions

* `Interaction.Concurrent.Refinement.SafetyRefinement`: a safety refinement between two process
  safety specifications.
* `Interaction.Concurrent.Refinement.IsSafetyRefinement`: a relation between states meets the
  obligations of a safety refinement.
* `Interaction.Concurrent.Refinement.SafetyRefinement.matchPath`: the specification step path that
  the simulation picks for an implementation step path.

## Main statements

* `Interaction.Concurrent.Refinement.SafetyRefinement.admissible_mapRun`: the specification run
  that matches an admissible implementation run is admissible.
* `Interaction.Concurrent.Refinement.SafetyRefinement.observationsUpTo_mapRun`: an
  observation-preserving refinement preserves one party's packed observations on every finite
  prefix. The lemmas `currentControllersUpTo_mapRun`, `controllerPathsUpTo_mapRun`,
  `eventsUpTo_mapRun` and `ticketsUpTo_mapRun` do the same for controllers, controller paths,
  events and tickets.
* `Interaction.Concurrent.Refinement.SafetyRefinement.safe_of_satisfies`: safety of the
  specification under a fairness assumption gives safety of the implementation under any fairness
  assumption that maps to it along the simulation.

## Implementation notes

The state transport (`matchDir`, `matchedState`, `mapRun`) and the lemmas `stateRel_mapRun`,
`match_mapRun`, `safe_of_mapRun`, `relUpTo_mapRun` and `rel_mapRun` are stated for
`PFunctor.DynSystem` and apply to processes directly. `SafetyRefinement.isSafetyRefinement` and
`SafetyRefinement.ofIsSafetyRefinement`, also generic, convert between the bundled and the
predicate form.
-/

public section

universe u v w w₂ w₃

namespace Interaction
namespace Concurrent
namespace Refinement

/--
`SafetyRefinement impl spec matchStep` is a forward simulation from the
implementation system `impl` to the specification system `spec`: the generic
`PFunctor.DynSystem.SafetyRefinement` at the step polynomial.

The meaning is:

* every initial implementation state is related to some initial specification
  state;
* assumptions are preserved from implementation to specification;
* every implementation step path can be matched by some specification
  step path satisfying `matchStep`;
* related safe specification states imply safe implementation states.

The parameter `matchStep` determines what behavioral information the
simulation preserves at each step. Choosing different path relations
gives event-preserving, ticket-preserving, controller-preserving, or
observation-preserving refinements.
-/
abbrev SafetyRefinement
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    (impl : ProcessOver.SafetySpec Γ)
    (spec : ProcessOver.SafetySpec Δ)
    (matchStep :
      ProcessOver.StepRel impl.toProcess spec.toProcess :=
        ⊤) :=
  PFunctor.DynSystem.SafetyRefinement impl spec matchStep

/--
`IsSafetyRefinement impl spec matchStep R`: the relation `R` between
implementation and specification process states satisfies the obligations of
`SafetyRefinement impl spec matchStep`. It is the generic
`PFunctor.DynSystem.IsSafetyRefinement` at the step polynomial.
-/
abbrev IsSafetyRefinement
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    (impl : ProcessOver.SafetySpec Γ)
    (spec : ProcessOver.SafetySpec Δ)
    (matchStep : ProcessOver.StepRel impl.toProcess spec.toProcess)
    (R : impl.Proc → spec.Proc → Prop) : Prop :=
  PFunctor.DynSystem.IsSafetyRefinement impl spec matchStep R

namespace SafetyRefinement

/--
Choose the matching specification path for one implementation
path: the specification-side step selected by the simulation for the
given implementation step, as the generic `matchDir` read at the
step-polynomial interface.
-/
noncomputable abbrev matchPath
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    {impl : ProcessOver.SafetySpec Γ} {spec : ProcessOver.SafetySpec Δ}
    {matchStep :
      ProcessOver.StepRel impl.toProcess spec.toProcess}
    (sim : SafetyRefinement impl spec matchStep)
    {pImpl pSpec : _}
    (hrel : sim.StateRel pImpl pSpec)
    (trImpl : (impl.step pImpl).tree.Path) :
    (spec.step pSpec).tree.Path :=
  sim.matchDir hrel trImpl

/--
If an implementation run is admissible, then its mapped specification run is
also admissible.

So ambient assumptions are preserved along the run translation induced by the
simulation.
-/
theorem admissible_mapRun
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    {impl : ProcessOver.SafetySpec Γ} {spec : ProcessOver.SafetySpec Δ}
    {matchStep :
      ProcessOver.StepRel impl.toProcess spec.toProcess}
    (sim : SafetyRefinement impl spec matchStep)
    (run : ProcessOver.Run impl.toProcess)
    {pSpec : spec.Proc}
    (hrel : sim.StateRel run.initial pSpec)
    (hadm : ProcessOver.SafetySpec.Admissible impl run) :
    ProcessOver.SafetySpec.Admissible spec (sim.mapRun run hrel) :=
  sim.assumptions_mapRun run hrel hadm

/-- A controller-preserving simulation preserves the current controller sequence
of every finite run prefix. -/
theorem currentControllersUpTo_mapRun {Party : Type u}
    {impl spec : Process.SafetySpec Party}
    (sim : SafetyRefinement impl spec Observation.Process.StepRel.byController)
    (run : Process.Run impl.toProcess)
    {pSpec : spec.Proc}
    (hrel : sim.StateRel run.initial pSpec) (n : Nat) :
    Process.Run.currentControllersUpTo run n =
      Process.Run.currentControllersUpTo (sim.mapRun run hrel) n :=
  Observation.Process.Run.currentControllersUpTo_eq_of_relUpTo_byController
    run (sim.mapRun run hrel)
    (Observation.Process.Run.relUpTo_of_pointwise
      Observation.Process.StepRel.byController
      run (sim.mapRun run hrel) (sim.match_mapRun run hrel) n)

/-- A controller-path-preserving simulation preserves the controller-path
sequence of every finite run prefix. -/
theorem controllerPathsUpTo_mapRun {Party : Type u}
    {impl spec : Process.SafetySpec Party}
    (sim : SafetyRefinement impl spec Observation.Process.StepRel.byPath)
    (run : Process.Run impl.toProcess)
    {pSpec : spec.Proc}
    (hrel : sim.StateRel run.initial pSpec) (n : Nat) :
    Process.Run.controllerPathsUpTo run n =
      Process.Run.controllerPathsUpTo (sim.mapRun run hrel) n :=
  Observation.Process.Run.controllerPathsUpTo_eq_of_relUpTo_byPath
    run (sim.mapRun run hrel)
    (Observation.Process.Run.relUpTo_of_pointwise
      Observation.Process.StepRel.byPath
      run (sim.mapRun run hrel) (sim.match_mapRun run hrel) n)

/-- An event-preserving simulation preserves the stable event sequence of every
finite run prefix. -/
theorem eventsUpTo_mapRun {Party : Type u}
    {impl spec : Process.SafetySpec Party} {Event : Type w}
    {eventImpl : impl.toProcess.EventMap Event}
    {eventSpec : spec.toProcess.EventMap Event}
    (sim : SafetyRefinement impl spec
      (Observation.Process.StepRel.byEvent eventImpl eventSpec))
    (run : Process.Run impl.toProcess)
    {pSpec : spec.Proc}
    (hrel : sim.StateRel run.initial pSpec) (n : Nat) :
    Process.Run.eventsUpTo eventImpl run n =
      Process.Run.eventsUpTo eventSpec (sim.mapRun run hrel) n :=
  Observation.Process.Run.eventsUpTo_eq_of_relUpTo_byEvent
    eventImpl eventSpec run (sim.mapRun run hrel)
    (Observation.Process.Run.relUpTo_of_pointwise
      (Observation.Process.StepRel.byEvent eventImpl eventSpec)
      run (sim.mapRun run hrel) (sim.match_mapRun run hrel) n)

/-- A ticket-preserving simulation preserves the stable ticket sequence of every
finite run prefix. -/
theorem ticketsUpTo_mapRun {Party : Type u}
    {impl spec : Process.SafetySpec Party} {Ticket : Type w}
    {ticketImpl : impl.toProcess.TicketMap Ticket}
    {ticketSpec : spec.toProcess.TicketMap Ticket}
    (sim : SafetyRefinement impl spec
      (Observation.Process.StepRel.byTicket ticketImpl ticketSpec))
    (run : Process.Run impl.toProcess)
    {pSpec : spec.Proc}
    (hrel : sim.StateRel run.initial pSpec) (n : Nat) :
    Process.Run.ticketsUpTo ticketImpl run n =
      Process.Run.ticketsUpTo ticketSpec (sim.mapRun run hrel) n :=
  Observation.Process.Run.ticketsUpTo_eq_of_relUpTo_byTicket
    ticketImpl ticketSpec run (sim.mapRun run hrel)
    (Observation.Process.Run.relUpTo_of_pointwise
      (Observation.Process.StepRel.byTicket ticketImpl ticketSpec)
      run (sim.mapRun run hrel) (sim.match_mapRun run hrel) n)

/-- An observation-preserving simulation preserves one party's packed
observations of every finite run prefix. -/
theorem observationsUpTo_mapRun {Party : Type u} [DecidableEq Party]
    (me : Party)
    {impl spec : Process.SafetySpec Party}
    (sim : SafetyRefinement impl spec
      (Observation.Process.StepRel.byObservation me))
    (run : Process.Run impl.toProcess)
    {pSpec : spec.Proc}
    (hrel : sim.StateRel run.initial pSpec) (n : Nat) :
    Observation.Process.Run.observationsUpTo me run n =
      Observation.Process.Run.observationsUpTo me (sim.mapRun run hrel) n :=
  Observation.Process.Run.observationsUpTo_eq_of_relUpTo_byObservation
    me run (sim.mapRun run hrel)
    (Observation.Process.Run.relUpTo_of_pointwise
      (Observation.Process.StepRel.byObservation me)
      run (sim.mapRun run hrel) (sim.match_mapRun run hrel) n)

/--
If the specification system satisfies safety under some fairness assumption,
then the implementation system also satisfies safety under any implementation
fairness assumption that transfers along the simulation.

With this theorem, a proof of safety on the specification side, together with a
proof that fairness transfers, discharges the safety obligation of the
implementation.
-/
theorem safe_of_satisfies
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    {impl : ProcessOver.SafetySpec Γ} {spec : ProcessOver.SafetySpec Δ}
    {matchStep :
      ProcessOver.StepRel impl.toProcess spec.toProcess}
    (sim : SafetyRefinement impl spec matchStep)
    (fairImpl : ProcessOver.Run.Pred impl.toProcess)
    (fairSpec : ProcessOver.Run.Pred spec.toProcess)
    (hfair :
      ∀ (run : ProcessOver.Run impl.toProcess) {pSpec : spec.Proc},
        (hrel : sim.StateRel run.initial pSpec) →
          fairImpl run → fairSpec (sim.mapRun run hrel))
    (hspec : ProcessOver.SafetySpec.Satisfies spec fairSpec (ProcessOver.SafetySpec.Safe spec)) :
    ProcessOver.SafetySpec.Satisfies impl fairImpl (ProcessOver.SafetySpec.Safe impl) := by
  intro run hInit hAdm hFair
  rcases sim.init run.initial hInit with ⟨pSpec, hInitSpec, hrel⟩
  have hAdmSpec : ProcessOver.SafetySpec.Admissible spec (sim.mapRun run hrel) :=
    admissible_mapRun sim run hrel hAdm
  have hSafeSpec : ProcessOver.SafetySpec.Safe spec (sim.mapRun run hrel) :=
    hspec (sim.mapRun run hrel) hInitSpec hAdmSpec (hfair run hrel hFair)
  exact sim.safe_of_mapRun run hrel hSafeSpec

end SafetyRefinement

end Refinement
end Concurrent
end Interaction

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Current
public import PolyFun.Interaction.Concurrent.Execution
public import PolyFun.Interaction.Concurrent.Trace

/-!
# Structural-tree frontend for dynamic processes

This file compiles a structural concurrent specification, with its control tree and observation
profile, into a dynamic process `Interaction.Concurrent.Process`. A process state is a residual
specification together with its control tree and profile. One process step is one scheduled
frontier event: the move type of the step is `Front S`, and the node semantics records

* the controller path `Interaction.Concurrent.Control.controllers control event` of each chosen
  event `event`, and
* the current local view `Interaction.Concurrent.Current.view me control profile` of that event
  for each party `me`.

Structural traces map to process traces, which lets results about processes apply to the
structural syntax.

## Main definitions

* `Interaction.Concurrent.Tree.State`: a residual specification packaged with its control tree
  and profile.
* `Interaction.Concurrent.Tree.State.currentStep`: the process step of a residual state, whose
  moves are its frontier events.
* `Interaction.Concurrent.Tree.toProcess`: the process whose states are residual states.
* `Interaction.Concurrent.Tree.ofLinearization`: a structural trace as a trace of
  `Interaction.Concurrent.Tree.toProcess`.
-/

public section

universe u

namespace Interaction
namespace Concurrent
namespace Tree

/--
`State Party` is one structural concurrent residual state packaged together
with its control tree and observation profile.

This is the exact structural data needed to view the current tree as one state
of a dynamic `Concurrent.Process`.
-/
structure State (Party : Type u) where
  /-- The structural concurrent specification of the residual state. -/
  spec : Concurrent.Spec
  /-- The control tree governing which parties may act at this state. -/
  control : Control Party spec
  /-- The observation profile recording each party's local view. -/
  profile : Profile Party spec

namespace State

/--
`currentStep st` is the one-step process view of the structural residual state
`st`.

Its move type is the current structural frontier `Front st.spec`. The
controller-path contribution of each move is exactly
`Control.controllers st.control`, and the local view of that move is exactly
`Current.view me st.control st.profile`.
-/
@[expose]
def currentStep {Party : Type u} [DecidableEq Party] (st : State Party) :
    Step Party (State Party) :=
  { tree := .node (Front st.spec) (fun _ => .done)
    semantics :=
      ⟨{ controllers := Control.controllers st.control
         views := fun me => Current.view me st.control st.profile },
        fun _ => PUnit.unit⟩
    next := fun
      | ⟨event, _⟩ =>
          { spec := residual event
            control := Control.residual st.control event
            profile := Profile.residual st.profile event } }

/--
`eventOfPath st tr` forgets the trivial `done` tail of the process step
path and recovers the scheduled structural frontier event.
-/
def eventOfPath {Party : Type u} [DecidableEq Party] (st : State Party) :
    PFunctor.FreeM.Path st.currentStep.tree → Front st.spec
  | ⟨event, _⟩ => event

/--
`pathOfEvent st event` re-expresses a structural frontier event as the
corresponding one-step process path.
-/
@[expose]
def pathOfEvent {Party : Type u} [DecidableEq Party] (st : State Party) :
    Front st.spec → PFunctor.FreeM.Path st.currentStep.tree
  | event => ⟨event, PUnit.unit⟩

end State

/--
`toProcess` compiles the structural concurrent-tree frontend into the dynamic
`Concurrent.Process` core.

Each process state is one packaged structural residual state, and each process
step is the current frontier interaction produced by `State.currentStep`.
-/
@[expose]
def toProcess {Party : Type u} [DecidableEq Party] : Process (State Party) Party :=
  ProcessOver.ofStep (State Party) State.currentStep

/-- Package one structural residual state as the initial state of the tree
frontend process. -/
def init {Party : Type u} {spec : Concurrent.Spec} (control : Control Party spec)
    (profile : Profile Party spec) : State Party :=
  { spec := spec, control := control, profile := profile }

/--
`ofLinearization control profile trace` converts a structural frontier trace
into the corresponding dynamic process execution trace of `Tree.toProcess`.
-/
def ofLinearization {Party : Type u} [DecidableEq Party] :
    {spec : Concurrent.Spec} →
      (control : Control Party spec) →
      (profile : Profile Party spec) →
      Concurrent.Trace spec →
      Process.Trace (toProcess (Party := Party)) (init control profile)
  | _, control, profile, .done h =>
      .done (fun tr => h ((init control profile).eventOfPath tr))
  | _, control, profile, .step event tail =>
      .step
        ((init control profile).pathOfEvent event)
        (ofLinearization (Control.residual control event) (Profile.residual profile event) tail)

end Tree
end Concurrent
end Interaction

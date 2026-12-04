/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Run
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Safety and liveness predicates over concurrent runs

This file states safety and liveness for runs of a process `Interaction.Concurrent.ProcessOver`,
without a temporal-logic syntax. A run property is any predicate on runs. A state predicate lifts
to a run in three ways: it holds at every state, at some state, or at arbitrarily late states. For
a safety specification `Interaction.Concurrent.ProcessOver.SafetySpec`, a run is admissible when
the assumptions hold at every state, safe when the safety predicate holds at every state, and
initial when it starts in an initial state. A specification satisfies a run property under a
fairness assumption when every initial, admissible run that meets the fairness assumption has the
property. Fairness assumptions are typically the ticket conditions of
`PolyFun/Interaction/Concurrent/Fairness.lean`, but any run predicate can serve.

## Main definitions

* `Interaction.Concurrent.ProcessOver.Run.AlwaysState`,
  `Interaction.Concurrent.ProcessOver.Run.EventuallyState`,
  `Interaction.Concurrent.ProcessOver.Run.InfinitelyOftenState`: a state predicate holds at every
  state, at some state, or at arbitrarily late states of a run.
* `Interaction.Concurrent.ProcessOver.SafetySpec.Admissible`,
  `Interaction.Concurrent.ProcessOver.SafetySpec.Safe`,
  `Interaction.Concurrent.ProcessOver.SafetySpec.Initial`: a run is admissible, safe, or starts
  in an initial state.
* `Interaction.Concurrent.ProcessOver.SafetySpec.Satisfies`: every initial, admissible run that
  meets a fairness assumption has a given run property.

## Main statements

* `Interaction.Concurrent.ProcessOver.SafetySpec.alwaysState_of_safe`: on a safe run, every state
  predicate implied by the safety predicate holds at every state.

The `Interaction.Concurrent.Process` versions fix the node context to
`Interaction.Concurrent.StepContext`.
-/

public section

universe u v w w₂

namespace Interaction
namespace Concurrent

namespace ProcessOver
namespace Run

/-- `Pred process` is the type of semantic properties of whole runs of
`process`. -/
abbrev Pred
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} (process : ProcessOver P Γ) :=
  ProcessOver.Run process → Prop

/-- `StatePred process` is the type of predicates on residual process
states. -/
abbrev StatePred
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} (process : ProcessOver P Γ) :=
  process.Proc → Prop

/-- `AlwaysState P run` means that the state predicate `P` holds at every state
of the run `run`. -/
def AlwaysState
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    (P : StatePred process) (run : ProcessOver.Run process) : Prop :=
  ∀ n, P (run.state n)

/--
`EventuallyState P run` means that the run eventually reaches a state
satisfying `P`.
-/
def EventuallyState
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    (P : StatePred process) (run : ProcessOver.Run process) : Prop :=
  ∃ n, P (run.state n)

/-- `InfinitelyOftenState P run` means that `P` holds at arbitrarily late
states of `run`: the state predicate holds frequently with respect to
`Filter.atTop`.  This is the same encoding the temporal operators in
`Concurrent/Fairness.lean` use. -/
def InfinitelyOftenState
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    (P : StatePred process) (run : ProcessOver.Run process) : Prop :=
  ∃ᶠ n in Filter.atTop, P (run.state n)

/-- Characterize infinite recurrence of a state predicate by a witness at or
after every requested index. -/
theorem infinitelyOftenState_iff
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {P : StatePred process} {run : ProcessOver.Run process} :
    InfinitelyOftenState P run ↔ ∀ N, ∃ n, N ≤ n ∧ P (run.state n) :=
  Filter.frequently_atTop

/-- Monotonicity of `AlwaysState`. -/
theorem alwaysState_mono
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {P Q : StatePred process}
    (himp : ∀ p, P p → Q p) :
    ∀ {run : ProcessOver.Run process}, AlwaysState P run → AlwaysState Q run := by
  intro run hP n
  exact himp _ (hP n)

/-- Monotonicity of `EventuallyState`. -/
theorem eventuallyState_mono
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {P Q : StatePred process}
    (himp : ∀ p, P p → Q p) :
    ∀ {run : ProcessOver.Run process}, EventuallyState P run → EventuallyState Q run := by
  rintro run ⟨n, hP⟩
  exact ⟨n, himp _ hP⟩

/-- Monotonicity of `InfinitelyOftenState`. -/
theorem infinitelyOftenState_mono
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {P : Type v} {process : ProcessOver P Γ}
    {P Q : StatePred process}
    (himp : ∀ p, P p → Q p) :
    ∀ {run : ProcessOver.Run process},
      InfinitelyOftenState P run → InfinitelyOftenState Q run :=
  fun hP => hP.mono fun _ h => himp _ h

end Run

namespace SafetySpec

/-- A run of `system` is admissible when the ambient assumptions hold at every
state along the run. -/
def Admissible
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : ProcessOver.SafetySpec Γ)
    (run : ProcessOver.Run system.toProcess) : Prop :=
  ProcessOver.Run.AlwaysState system.Assumptions run

/-- A run of `system` is safe when the safety predicate holds at every state
along the run. -/
def Safe
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : ProcessOver.SafetySpec Γ)
    (run : ProcessOver.Run system.toProcess) : Prop :=
  ProcessOver.Run.AlwaysState (PFunctor.DynSystem.SafetySpec.Safe system) run

/-- A run starts from an initial state when its first residual process state
satisfies `system.Init`. -/
def Initial
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : ProcessOver.SafetySpec Γ)
    (run : ProcessOver.Run system.toProcess) : Prop :=
  system.Init run.initial

/--
`Satisfies system fairness property` means:
every initial admissible run of `system` that satisfies the fairness
assumption `fairness` also satisfies the run property `property`.
-/
def Satisfies
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : ProcessOver.SafetySpec Γ)
    (fairness property : ProcessOver.Run.Pred system.toProcess) : Prop :=
  ∀ run : ProcessOver.Run system.toProcess,
    Initial system run →
      Admissible system run →
        fairness run →
          property run

/--
If a run is safe and every safe state satisfies `P`, then `P` holds at every
state along the run.
-/
theorem alwaysState_of_safe
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : ProcessOver.SafetySpec Γ)
    {P : ProcessOver.Run.StatePred system.toProcess}
    (himp : ∀ p, PFunctor.DynSystem.SafetySpec.Safe system p → P p) :
    ∀ {run : ProcessOver.Run system.toProcess},
      Safe system run → ProcessOver.Run.AlwaysState P run := by
  intro run hsafe n
  exact himp _ (hsafe n)

end SafetySpec

end ProcessOver

namespace Process
namespace Run

/-- The closed-world specialization of `ProcessOver.Run.Pred`. -/
abbrev Pred {Party : Type u} {P : Type v} (process : Process P Party) :=
  ProcessOver.Run.Pred process

/-- The closed-world specialization of `ProcessOver.Run.StatePred`. -/
abbrev StatePred {Party : Type u} {P : Type v} (process : Process P Party) :=
  ProcessOver.Run.StatePred process

/-- `AlwaysState` for closed-world runs. -/
abbrev AlwaysState {Party : Type u} {P : Type v} {process : Process P Party}
    (P : StatePred process) (run : Process.Run process) : Prop :=
  ProcessOver.Run.AlwaysState P run

/-- `EventuallyState` for closed-world runs. -/
abbrev EventuallyState {Party : Type u} {P : Type v} {process : Process P Party}
    (P : StatePred process) (run : Process.Run process) : Prop :=
  ProcessOver.Run.EventuallyState P run

/-- `InfinitelyOftenState` for closed-world runs. -/
abbrev InfinitelyOftenState {Party : Type u} {P : Type v} {process : Process P Party}
    (P : StatePred process) (run : Process.Run process) : Prop :=
  ProcessOver.Run.InfinitelyOftenState P run

theorem alwaysState_mono {Party : Type u} {P : Type v} {process : Process P Party}
    {P Q : StatePred process}
    (himp : ∀ p, P p → Q p) :
    ∀ {run : Process.Run process}, AlwaysState P run → AlwaysState Q run :=
  ProcessOver.Run.alwaysState_mono himp

theorem eventuallyState_mono {Party : Type u} {P : Type v} {process : Process P Party}
    {P Q : StatePred process}
    (himp : ∀ p, P p → Q p) :
    ∀ {run : Process.Run process}, EventuallyState P run → EventuallyState Q run :=
  ProcessOver.Run.eventuallyState_mono himp

theorem infinitelyOftenState_mono {Party : Type u} {P : Type v} {process : Process P Party}
    {P Q : StatePred process}
    (himp : ∀ p, P p → Q p) :
    ∀ {run : Process.Run process},
      InfinitelyOftenState P run → InfinitelyOftenState Q run :=
  ProcessOver.Run.infinitelyOftenState_mono himp

end Run

namespace SafetySpec

/-- The closed-world specialization of run admissibility. -/
abbrev Admissible {Party : Type u} (system : Process.SafetySpec Party)
    (run : Process.Run system.toProcess) : Prop :=
  ProcessOver.SafetySpec.Admissible system run

/-- The closed-world specialization of run safety. -/
abbrev Safe {Party : Type u} (system : Process.SafetySpec Party)
    (run : Process.Run system.toProcess) : Prop :=
  ProcessOver.SafetySpec.Safe system run

/-- The closed-world specialization of initiality. -/
abbrev Initial {Party : Type u} (system : Process.SafetySpec Party)
    (run : Process.Run system.toProcess) : Prop :=
  ProcessOver.SafetySpec.Initial system run

/-- The closed-world specialization of semantic satisfaction under fairness. -/
abbrev Satisfies {Party : Type u} (system : Process.SafetySpec Party)
    (fairness property : Process.Run.Pred system.toProcess) : Prop :=
  ProcessOver.SafetySpec.Satisfies system fairness property

theorem alwaysState_of_safe {Party : Type u} (system : Process.SafetySpec Party)
    {P : Process.Run.StatePred system.toProcess}
    (himp : ∀ p, PFunctor.DynSystem.SafetySpec.Safe system p → P p) :
    ∀ {run : Process.Run system.toProcess},
      Safe system run → Process.Run.AlwaysState P run :=
  ProcessOver.SafetySpec.alwaysState_of_safe system himp

end SafetySpec

end Process

end Concurrent
end Interaction

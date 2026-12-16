/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import all PolyFun.Interaction.Open.Emulates
import all PolyFun.Interaction.Open.OpenProcessModel
public import PolyFun.Interaction.Open.Emulates
public import PolyFun.Interaction.Open.OpenProcessModel
public import PolyFun.Interaction.Open.OpenSyntax.Expr
public import PolyFun.Interaction.Open.Scheduler
meta import PolyFun.Interaction.Open.Scheduler

/-!
# Observation-level factorization examples

Regression checks that instance search gives every observation on the free
syntax models the factorization laws, through
`respectsFactorization_of_hasPlugFactorization`, and that the process-backed
`openTheory` reaches the `plug` half of the suite from an exact
`Observation.RespectsPlugComm` assumption.

The scheduler truth tables `OpenProcessFactorization.sourceSchedule`, `leftSchedule` and
`rightSchedule` are checked against the scheduler draws that they record.

The final canary uses syntactic equality as a concrete, nontrivial observation
on closed processes. Two processes that differ only in `stepSampler` are
activation equivalent but are not equal. This rejects any global bridge from
the structural `OpenProcessActivationEquiv` relation to a security observation.
-/

@[expose] public section

universe u v w w'

namespace Interaction.Open.EmulatesFactorizationExamples

/-! ### Free syntax models get the factorization laws by instance search -/

section FreeModel

variable {Atom : PortBoundary → Type u} (Obs : Observation (OpenSyntax.Expr.theory Atom))

/-- Strict plug/wire factorization gives every observation the factorization
laws, so instance synthesis needs no help on the free model. -/
example : Obs.RespectsFactorization := inferInstance

end FreeModel

/-! ### The process model consumes an exact plug-commutation law -/

section ProcessModel

variable {Party : Type u} {m : Type w → Type w'} {schedulerSampler : m (ULift.{w, 0} Bool)}
  (Obs : Observation (openTheory.{u, v, w, w'} Party m schedulerSampler))
  [Obs.RespectsPlugComm]

/-- `Emulates.plug_compose` applies to the process model without claiming that
activation equivalence preserves security-visible data. -/
example {Δ : PortBoundary}
    {real ideal : (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj Δ}
    {K_real K_ideal :
      (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj (PortBoundary.swap Δ)}
    (hProt : Emulates real ideal Obs) (hEnv : Emulates K_real K_ideal Obs) :
    Obs.rel ((openTheory.{u, v, w, w'} Party m schedulerSampler).close real K_real)
      ((openTheory.{u, v, w, w'} Party m schedulerSampler).close ideal K_ideal) :=
  Emulates.plug_compose hProt hEnv

end ProcessModel

/-!
### Scheduler truth tables

`sourceSchedule`, `leftSchedule` and `rightSchedule` record which coin lists select each leaf.
Fed to a scripted scheduler, each entry makes the matching draw return its leaf. These checks fail
if a table entry or a draw's coin order changes without the other.
-/

section ScheduleTables

open OpenProcessFactorization

/-- A scheduler that answers each binary choice with the next coin of a script, and `false` once
the script is used up. -/
def scriptedScheduler : BinaryScheduler (StateM (List Bool)) := fun _ _ => do
  match ← get with
  | b :: rest => set rest; pure (ULift.up b)
  | [] => pure (ULift.up false)

/-- The leaf that a draw selects on a coin script, provided that the draw uses up the script. -/
def runScript (draw : StateM (List Bool) (ULift.{0, 0} Leaf)) (coins : List Bool) :
    Option Leaf :=
  match (draw.run coins).run with
  | (leaf, []) => some leaf.down
  | _ => none

/-- info: true -/
#guard_msgs in
#eval [Leaf.first, Leaf.second, Leaf.context].all fun leaf =>
  runScript (BinaryScheduler.sourceDraw scriptedScheduler 1 1 1) (sourceSchedule leaf) == some leaf

/-- info: true -/
#guard_msgs in
#eval [Leaf.first, Leaf.second, Leaf.context].all fun leaf =>
  runScript (BinaryScheduler.leftDraw scriptedScheduler 1 1 1) (leftSchedule leaf) == some leaf

/-- info: true -/
#guard_msgs in
#eval [Leaf.first, Leaf.second, Leaf.context].all fun leaf =>
  runScript (BinaryScheduler.rightDraw scriptedScheduler 1 1 1) (rightSchedule leaf) == some leaf

-- Controls: swapping an entry selects another leaf, and an unused coin is rejected.
/-- info: true -/
#guard_msgs in
#eval runScript (BinaryScheduler.leftDraw scriptedScheduler 1 1 1) [false, true] != some .second

/-- info: true -/
#guard_msgs in
#eval runScript (BinaryScheduler.leftDraw scriptedScheduler 1 1 1) [true, false] == none

end ScheduleTables

/-! ### Activation equivalence does not imply observation equivalence -/

section ErasureCanary

/-- A one-state closed process with one activated Boolean action. The sampler
is the only component that depends on `sample`. -/
def samplerProcess (sample : Bool) :
    OpenProcess.{0, 0, 0, 0} Id PUnit PortBoundary.empty where
  Proc := PUnit
  step := fun _ =>
    { tree := .node Bool fun _ => .done
      semantics :=
        ⟨{ controllers := fun _ => []
           views := fun _ => .hidden
           boundary := .activated PortBoundary.empty Bool },
         fun _ => ⟨⟩⟩
      next := fun _ => PUnit.unit }
  stepSampler := fun _ => ⟨sample, fun _ => ⟨⟩⟩

/-- Syntactic equality is a concrete observation that retains the full closed
process, including its sampler. -/
abbrev exactProcessObservation :
    Observation (openTheory PUnit Id (ULift.up true)) :=
  Observation.eq _

/-- The activation-labelled transition systems do not depend on the sampler,
so these processes are structurally activation equivalent. -/
example : OpenProcessActivationEquiv (samplerProcess true) (samplerProcess false) := by
  unfold OpenProcessActivationEquiv
  exact Control.DelayBisimulationEquivalent.refl _

/-- Exact observation distinguishes the two sampler choices. Together with
the previous example, this rejects a bridge that erases `stepSampler`. -/
example : ¬ exactProcessObservation.rel (samplerProcess true) (samplerProcess false) := by
  intro h
  injection h with _ _ hsampler
  have hs := congrFun hsampler PUnit.unit
  have hb := congrArg Prod.fst hs
  exact Bool.noConfusion hb

end ErasureCanary

end Interaction.Open.EmulatesFactorizationExamples

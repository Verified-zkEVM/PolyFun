/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Kernel
public import PolyFun.PFunctor.Wiring

/-!
# Kernel semantics of recursive polynomial wiring

`PFunctor.Wiring.runKernel` interprets a `PFunctor.Wiring` through its universal free handler,
running the result against external services given as kernels on a shared state space `S`.
The box law identifies this with interpreting the children first and supplying their kernels to
the box implementation. Every wire uses the same state space `S`, and each service call
receives the state returned by the call before it. Two references to one external service
therefore share state.

## Main definitions

* `PFunctor.Wiring.runKernel`: run a wiring against shared external kernel services.

## Main statements

* `PFunctor.Wiring.runKernel_eq`: `runKernel` is `FreeM.runKernel` applied to `Wiring.eval`.
* `PFunctor.Wiring.runKernel_box`: a box can be interpreted after its children, when the
  answer types of its ports are countable with measurable singletons.
-/

public section

open MeasureTheory ProbabilityTheory

universe uBoxes uArity uInputs uA uB uS

namespace PFunctor.Wiring

variable {Boxes : Type uBoxes} {Inputs : Type uInputs} {Arity : Boxes → Type uArity}
  {Dom : (b : Boxes) → Arity b → PFunctor.{uA, uB}}
  {Cod : Boxes → PFunctor.{uA, uB}} {inputInterface : Inputs → PFunctor.{uA, uB}}
  {S : Type uS} [MeasurableSpace S]
  [∀ a, MeasurableSpace ((PFunctor.sigma inputInterface).B a)]
  [∀ a, Countable ((PFunctor.sigma inputInterface).B a)]
  [∀ a, MeasurableSingletonClass ((PFunctor.sigma inputInterface).B a)]

/-- Run a recursive wiring against shared external kernel services. Each service sends a state
to a measure on pairs of an answer and an updated state. The result is the kernel from the initial
state to the output answer and the final state. -/
noncomputable def runKernel
    (implementation : (b : Boxes) → PFunctor.Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b))
    (services : KernelHandler (PFunctor.sigma inputInterface) S)
    {output : PFunctor.{uA, uB}}
    (wiring : Wiring Boxes Arity Dom Cod Inputs inputInterface output)
    (a : output.A) [MeasurableSpace (output.B a)] : Kernel S (output.B a × S) :=
  FreeM.runKernel services (wiring.eval implementation a)

/-- Kernel evaluation is the stateful interpretation of the wiring's free handler. -/
theorem runKernel_eq
    (implementation : (b : Boxes) → PFunctor.Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b))
    (services : KernelHandler (PFunctor.sigma inputInterface) S)
    {output : PFunctor.{uA, uB}}
    (wiring : Wiring Boxes Arity Dom Cod Inputs inputInterface output)
    (a : output.A) [MeasurableSpace (output.B a)] :
    runKernel implementation services wiring a =
      FreeM.runKernel services (wiring.eval implementation a) := by rfl

/-- A box may be interpreted after its children, with no change to its result or state law.
The countability and measurability assumptions on the box's domain directions make
`FreeM.runKernel` available for the box implementation. -/
theorem runKernel_box
    (implementation : (b : Boxes) → PFunctor.Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b))
    (services : KernelHandler (PFunctor.sigma inputInterface) S) (b : Boxes)
    [∀ a, MeasurableSpace ((PFunctor.sigma (Dom b)).B a)]
    [∀ a, Countable ((PFunctor.sigma (Dom b)).B a)]
    [∀ a, MeasurableSingletonClass ((PFunctor.sigma (Dom b)).B a)]
    (children : (port : Arity b) →
      Wiring Boxes Arity Dom Cod Inputs inputInterface (Dom b port))
    (a : (Cod b).A) [MeasurableSpace ((Cod b).B a)] (state : S) :
    runKernel implementation services (.box b children) a state =
      FreeM.runKernel
        (fun q : (PFunctor.sigma (Dom b)).A =>
          FreeM.runKernel services (eval implementation (children q.1) q.2))
        (implementation b a) state := by
  unfold runKernel
  rw [eval_box, FreeM.runKernel_liftM]
  rfl

end PFunctor.Wiring

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Basic
public import ToCslib.Probability.Kernel.Subprobability

/-!
# Stateful kernel interpretation of polynomial programs

A kernel handler `PFunctor.KernelHandler P S` gives each operation of `P` a kernel that draws
the answer and the successor state jointly from the current state in `S`. Extending
it to whole programs, `PFunctor.FreeM.runKernel` interprets a free program as a kernel from
initial states to the joint law of the result and the final state. This is the measure semantics
of a program run against a stateful, randomized implementation of its operations: one state is
threaded through all calls.

Answer types are countable with measurable singletons, while states and results may be
continuous. Countability makes the continuation that a returned answer selects jointly
measurable with the state when each answer singleton is measurable.

## Main definitions

* `PFunctor.KernelHandler`: a kernel for each operation, from states to answers and states.
* `PFunctor.FreeM.runKernel`: the kernel of a whole program.

## Main statements

* `PFunctor.FreeM.runKernel_pure`: a leaf gives a Dirac measure at its result and input state.
* `PFunctor.FreeM.runKernel_liftBind`: compose the call's measure with the continuation selected
  by its answer, starting from the successor state.
* `PFunctor.FreeM.runKernel_lift`: the run of a single call gives its operation kernel.
* `PFunctor.FreeM.runKernel_bind`: at an initial state, bind the first run's measure with the
  continuation's kernel. Intermediate results must be countable with measurable singletons.
* `PFunctor.FreeM.runKernel_liftM`: running a program simulated by a free handler is running the
  source program under the kernels of the implementations.
* `PFunctor.FreeM.runKernel.instIsSubprobabilityKernel`: subprobability operation kernels give a
  subprobability program kernel.
-/

public section

open MeasureTheory ProbabilityTheory

universe uA uB uS uR uT uQ

namespace PFunctor

/-- A kernel handler for `P` with states `S`: for each operation `a`, a kernel from the current
state to the joint law of an answer in `P.B a` and the successor state. -/
abbrev KernelHandler (P : PFunctor.{uA, uB}) (S : Type uS)
    [∀ a, MeasurableSpace (P.B a)] [MeasurableSpace S] :=
  (a : P.A) → Kernel S (P.B a × S)

namespace FreeM

variable {P : PFunctor.{uA, uB}} {S : Type uS} {α : Type uR} {β : Type uT}
variable [∀ a, MeasurableSpace (P.B a)] [MeasurableSpace S]
variable [MeasurableSpace α] [MeasurableSpace β]

private noncomputable def runStateMeasure (impl : KernelHandler P S) :
    FreeM P α → S → Measure (α × S)
  | .pure x, state => Measure.dirac (x, state)
  | .liftBind a next, state =>
      (impl a state).bind fun out => runStateMeasure impl (next out.1) out.2

variable [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]

private theorem measurable_runStateMeasure (impl : KernelHandler P S) (program : FreeM P α) :
    Measurable (runStateMeasure impl program) := by
  induction program with
  | pure x => exact Measure.measurable_dirac.comp (measurable_const.prodMk measurable_id)
  | lift_bind a next ih =>
      exact (Measure.measurable_bind' (measurable_from_prod_countable_right ih)).comp
        (impl a).measurable

/-- Run a free program under the kernel handler `impl`: the kernel from an initial state to the
joint law of the result and the final state. Each call at `a` draws its answer and the next state
from `impl a` at the current state, which threads one state through all calls. The answer types
are countable with measurable singletons, which makes the continuations measurable. -/
noncomputable def runKernel (impl : KernelHandler P S) (program : FreeM P α) :
    Kernel S (α × S) where
  toFun := runStateMeasure impl program
  measurable' := measurable_runStateMeasure impl program

/-- Post-processing the run factors through a refinement: if the kernel `coarse` on results and
final states is `g ∘ₖ fine`, then following the run by `coarse` and then `d` is the same kernel as
following it by `fine` and then `d ∘ₖ g`. This holds for every handler and program. -/
theorem comp_runKernel_of_factor {Fine Coarse Action : Type*}
    [MeasurableSpace Fine] [MeasurableSpace Coarse] [MeasurableSpace Action]
    {fine : Kernel (α × S) Fine} {coarse : Kernel (α × S) Coarse}
    (g : Kernel Fine Coarse) (h : coarse = g ∘ₖ fine) (d : Kernel Coarse Action)
    (impl : KernelHandler P S) (program : FreeM P α) :
    d ∘ₖ (coarse ∘ₖ runKernel impl program) =
      (d ∘ₖ g) ∘ₖ (fine ∘ₖ runKernel impl program) := by
  simp only [h, Kernel.comp_assoc]

/-- Returning a value keeps the current state. -/
@[simp]
theorem runKernel_pure (impl : KernelHandler P S) (value : α) (state : S) :
    runKernel impl (pure value) state = Measure.dirac (value, state) := by rfl

/-- A query samples its answer and successor state jointly before running the continuation. -/
theorem runKernel_liftBind (impl : KernelHandler P S) (a : P.A)
    (next : P.B a → FreeM P α) (state : S) :
    runKernel impl (.liftBind a next) state =
      (impl a state).bind (fun out => runKernel impl (next out.1) out.2) := by rfl

/-- The continuation selected by a countable result is jointly measurable with private state. -/
theorem measurable_runKernel_continuation [Countable α] [MeasurableSingletonClass α]
    (impl : KernelHandler P S) (next : α → FreeM P β) :
    Measurable fun out : α × S => runKernel impl (next out.1) out.2 :=
  measurable_from_prod_countable_right fun x => (runKernel impl (next x)).measurable

/-- The free kernel extension preserves the per-operation subprobability invariant. -/
instance runKernel.instIsSubprobabilityKernel (impl : KernelHandler P S)
    [∀ a, IsSubprobabilityKernel (impl a)] (program : FreeM P α) :
    IsSubprobabilityKernel (runKernel impl program) := by
  induction program with
  | pure x => exact ⟨fun state => by simp⟩
  | lift_bind a next ih =>
      let := ih
      refine ⟨fun state => ?_⟩
      change ((impl a state).bind fun out => runKernel impl (next out.1) out.2) Set.univ ≤ 1
      let := isSubprobabilityMeasure_bind (μ := impl a state)
        (measurable_runKernel_continuation impl next).aemeasurable
      exact measure_univ_le _

/-- Stateful interpretation respects sequential substitution. -/
theorem runKernel_bind [Countable α] [MeasurableSingletonClass α]
    (impl : KernelHandler P S) (program : FreeM P α) (next : α → FreeM P β) (state : S) :
    runKernel impl (FreeM.bind program next) state =
      (runKernel impl program state).bind fun out => runKernel impl (next out.1) out.2 := by
  induction program generalizing state with
  | pure x =>
      exact (Measure.dirac_bind (measurable_runKernel_continuation impl next) (x, state)).symm
  | lift_bind a rest ih =>
      change (impl a state).bind (fun out =>
        runKernel impl ((rest out.1).bind next) out.2) =
          ((impl a state).bind fun out => runKernel impl (rest out.1) out.2).bind
            (fun out => runKernel impl (next out.1) out.2)
      rw [Measure.bind_bind (measurable_runKernel_continuation impl rest).aemeasurable
        (measurable_runKernel_continuation impl next).aemeasurable]
      exact Measure.bind_congr_right (Filter.Eventually.of_forall fun out => ih out.1 out.2)

/-- An isolated query has exactly its supplied answer-and-state kernel. -/
@[simp]
theorem runKernel_lift (impl : KernelHandler P S) (a : P.A) (state : S) :
    runKernel impl (FreeM.lift a) state = impl a state := by
  change (impl a state).bind Measure.dirac = impl a state
  exact Measure.bind_dirac

variable {Q : PFunctor.{uQ, uB}} [∀ a, MeasurableSpace (Q.B a)]
  [∀ a, Countable (Q.B a)] [∀ a, MeasurableSingletonClass (Q.B a)]

/-- Interpreting an inlined polynomial handler agrees with interpreting each local handler as
a kernel first. Both sides retain the same shared private state across all calls. -/
theorem runKernel_liftM {X : Type uB} [MeasurableSpace X]
    (impl : KernelHandler Q S) (handler : (a : P.A) → FreeM Q (P.B a))
    (program : FreeM P X) (state : S) :
    runKernel impl (program.liftM handler) state =
      runKernel (fun a => runKernel impl (handler a)) program state := by
  induction program generalizing state with
  | pure x => rfl
  | lift_bind a next ih =>
      change runKernel impl ((handler a).bind (fun b => (next b).liftM handler)) state =
        (runKernel impl (handler a) state).bind
          (fun out => runKernel (fun a => runKernel impl (handler a)) (next out.1) out.2)
      rw [runKernel_bind]
      exact Measure.bind_congr_right (Filter.Eventually.of_forall fun out => ih out.1 out.2)

end FreeM
end PFunctor

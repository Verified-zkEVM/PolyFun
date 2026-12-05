/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Multiparty.Observation
public import PolyFun.PFunctor.Free.Measure.Kernel
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Terminal decisions on deterministic observations

This file proves one lemma about refinement of observations (`Observation.Refines`, defined in
`PolyFun/Interaction/Multiparty/Observation.lean`) and the kernel semantics of free programs
(`PFunctor.FreeM.runKernel`, defined in `PolyFun/PFunctor/Free/Measure/Kernel.lean`). A program
run under a kernel handler gives a kernel from initial states to a result and a final state. An
observation of that pair is a report of the run. Suppose `coarse.Refines fine`, which says that
the coarse report is a function of the fine report. Suppose also that both observations are
measurable and that fine reports carry a discrete measurable structure. Then one deterministic
map on fine reports turns every randomized decision on coarse reports into a decision on fine
reports with the same outcome. This holds for programs whose answer types are countable with
measurable singletons.

## Main statements

* `Interaction.Multiparty.Observation.Refines.exists_comp_runKernel`: one map on fine reports
  works for every decision kernel, every handler and every program with countable answer types
  that have measurable singletons.
-/

public section

open ProbabilityTheory PFunctor

namespace Interaction.Multiparty.Observation

/-- A decision on a coarse observation can be used after a finer discrete report by first
applying a deterministic function. Suppose `coarse` refines `fine`, both observations are
measurable, and the fine report space is discrete. Then there is one map `f` from fine reports to
coarse reports with the following property. For every decision kernel `d` on coarse reports,
every kernel handler and every program whose answer types are countable with measurable
singletons, deciding on the coarse report of a run equals deciding on `f` of the fine report. The
function is shared across handlers, programs and initial states. -/
theorem Refines.exists_comp_runKernel {α S : Type*}
    [MeasurableSpace α] [MeasurableSpace S]
    {coarse fine : Observation (α × S)} [MeasurableSpace coarse.1] [MeasurableSpace fine.1]
    [DiscreteMeasurableSpace fine.1] (h : coarse.Refines fine)
    (hc : Measurable coarse.2) (hf : Measurable fine.2) :
    ∃ f : fine.1 → coarse.1,
      ∀ {Action : Type*} [MeasurableSpace Action] (d : Kernel coarse.1 Action)
        {P : PFunctor} [∀ a, MeasurableSpace (P.B a)]
        [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
        (impl : KernelHandler P S) (program : FreeM P α),
      d ∘ₖ (Kernel.deterministic coarse.2 hc ∘ₖ FreeM.runKernel impl program) =
        (d ∘ₖ Kernel.deterministic f Measurable.of_discrete) ∘ₖ
          (Kernel.deterministic fine.2 hf ∘ₖ FreeM.runKernel impl program) := by
  obtain ⟨f, hfactor⟩ := h
  refine ⟨f, ?_⟩
  intro Action _ d P _ _ _ impl program
  apply FreeM.comp_runKernel_of_factor
  rw [Kernel.deterministic_comp_deterministic]
  congr 1
  exact funext hfactor

end Interaction.Multiparty.Observation

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Subprobability measures

`IsSubprobabilityMeasure μ` states that `μ Set.univ ≤ 1`. Such a measure describes a computation
that may fail to return a value. Its defect `1 - μ Set.univ` is the mass that reaches no value.
A returned result and a failure therefore stay distinguishable without an `Option` wrapper.

Mathlib has no such class. `IsZeroOrProbabilityMeasure` is a different condition: it admits only
total mass `0` or `1`, and it cannot describe a computation that fails with probability strictly
between the two.

The class has automatic instances for `dirac`, products, and `map`. A pushforward of a nonzero
measure along a map that is not almost everywhere measurable is a Dirac mass, which still has mass
at most one. Bind preserves the bound for an almost-everywhere measurable subprobability family.
Exact mass preservation also requires the relevant measurability proofs.

## Main definitions

* `MeasureTheory.IsSubprobabilityMeasure`: the measure has total mass at most one.
* `MeasureTheory.Measure.defect`: the mass `1 - μ Set.univ` that a measure assigns to no value.

## Main statements

* `MeasureTheory.Measure.isSubprobabilityMeasure_map`: pushforward along any map, measurable or
  not, keeps the bound.
* `MeasureTheory.isSubprobabilityMeasure_bind`: bind with an almost-everywhere measurable family
  of subprobability measures keeps the bound.
-/

@[expose] public section

-- upstream candidate

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measure with total mass at most one. -/
class IsSubprobabilityMeasure (μ : Measure α) : Prop where
  /-- The total mass of a subprobability measure is at most one. -/
  measure_univ_le' : μ Set.univ ≤ 1

section

variable (μ : Measure α) [IsSubprobabilityMeasure μ]

/-- The total mass of a subprobability measure is at most one. -/
theorem measure_univ_le : μ Set.univ ≤ 1 := IsSubprobabilityMeasure.measure_univ_le'

/-- Every set has measure at most one under a subprobability measure. -/
theorem measure_le_one (s : Set α) : μ s ≤ 1 :=
  le_trans (measure_mono (Set.subset_univ s)) (measure_univ_le μ)

instance (priority := 100) IsSubprobabilityMeasure.toIsFiniteMeasure : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt (measure_univ_le μ) ENNReal.one_lt_top⟩

/-- The mass a subprobability measure does not assign to any value. -/
noncomputable def Measure.defect : ℝ≥0∞ := 1 - μ Set.univ

/-- The real-valued defect is one minus the real-valued total mass. -/
@[simp]
theorem Measure.defect_toReal : μ.defect.toReal = 1 - (μ Set.univ).toReal := by
  rw [Measure.defect, ENNReal.toReal_sub_of_le (measure_univ_le μ) ENNReal.one_ne_top,
    ENNReal.toReal_one]

@[simp]
theorem Measure.defect_add_measure_univ : μ.defect + μ Set.univ = 1 :=
  tsub_add_cancel_of_le (measure_univ_le μ)

end

instance (priority := 100) IsProbabilityMeasure.toIsSubprobabilityMeasure (μ : Measure α)
    [IsProbabilityMeasure μ] : IsSubprobabilityMeasure μ :=
  ⟨le_of_eq (measure_univ (μ := μ))⟩

instance : IsSubprobabilityMeasure (0 : Measure α) := ⟨by simp⟩

instance (a : α) : IsSubprobabilityMeasure (Measure.dirac a) := inferInstance

/-- Independent products preserve the subprobability bound. -/
instance Measure.isSubprobabilityMeasure_prod (μ : Measure α) [IsSubprobabilityMeasure μ]
    (ν : Measure β) [IsSubprobabilityMeasure ν] : IsSubprobabilityMeasure (μ.prod ν) := by
  refine ⟨?_⟩
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  simpa only [one_mul] using mul_le_mul' (measure_univ_le μ) (measure_univ_le ν)

/-- Pushing a subprobability measure forward along a measurable function preserves its mass
bound. It is a theorem rather than an instance because it takes the hypothesis `hf`. The
instance `MeasureTheory.Measure.isSubprobabilityMeasure_map` needs no measurability
hypothesis. -/
theorem isSubprobabilityMeasure_map (μ : Measure α) [IsSubprobabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsSubprobabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]; exact measure_univ_le μ⟩

/-- Pushforward preserves the subprobability bound, including the Dirac fallback for a
nonzero measure and a map that is not almost everywhere measurable. -/
instance Measure.isSubprobabilityMeasure_map (μ : Measure α) [IsSubprobabilityMeasure μ]
    (f : α → β) : IsSubprobabilityMeasure (μ.map f) := by
  by_cases hf : AEMeasurable f μ
  · refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ_le μ
  · by_cases hμ : μ = 0
    · subst μ
      simpa only [Measure.map_zero] using (inferInstance : IsSubprobabilityMeasure (0 : Measure β))
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hf hμ]
      infer_instance

/-- Giry bind of a subprobability family against a subprobability measure stays a
subprobability measure. The measurability hypothesis is the one `Measure.bind_apply` needs. -/
theorem isSubprobabilityMeasure_bind {μ : Measure α} [IsSubprobabilityMeasure μ]
    {f : α → Measure β} (hf : AEMeasurable f μ)
    [hsub : ∀ a, IsSubprobabilityMeasure (f a)] :
    IsSubprobabilityMeasure (μ.bind f) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hf]
  calc ∫⁻ a, f a Set.univ ∂μ
      ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun a => measure_univ_le (f a)
    _ = μ Set.univ := by simp
    _ ≤ 1 := measure_univ_le μ

end MeasureTheory

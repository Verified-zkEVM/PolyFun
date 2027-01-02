/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Almost everywhere measurable functions on countable concentration sets

A function need only be controlled on the portion of its domain seen by the input measure.
On a countable measurable concentration set, every function has a measurable modification.
-/

public section

-- upstream candidate: `Mathlib.MeasureTheory.Measure.AEMeasurable`, where Mathlib keeps its
-- `AEMeasurable` lemmas; Mathlib's `MeasureTheory/Function/` has no `AEMeasurable` module.

open MeasureTheory

universe u v

namespace MeasureTheory

/-- Every function is almost everywhere measurable when the input measure concentrates on a
countable set of measurable singleton points. -/
theorem aemeasurable_of_ae_mem_countable {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {μ : Measure α} {s : Set α} (hs : s.Countable) (hμ : ∀ᵐ a ∂μ, a ∈ s) (f : α → β) :
    AEMeasurable f μ := by
  classical
  cases isEmpty_or_nonempty β
  · exact (measurable_of_subsingleton_codomain f).aemeasurable
  exact ⟨s.piecewise f fun _ ↦ Classical.arbitrary β,
    (measurable_const (a := Classical.arbitrary β)).measurable_of_countable_ne
      (hs.mono fun a ha ↦ by_contra fun h ↦ ha (by simp [h])),
    hμ.mono fun a ha ↦ by simp [ha]⟩

end MeasureTheory

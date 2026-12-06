/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Domain.Measure

/-!
# Measurable partial results

Regression tests for the measurable structure on `DomainResult ε α`. Its instances agree with the
coproduct structure of `Option (DiscreteOrder ε ⊕ α)` by unfolding instances alone, and errors need
no σ-algebra on `ε`. A three-atom measure splits into its values and its failure mass.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PolyFunTest.Probability.DomainMeasurable

/-! ## Instances -/

/-! Results with `String` errors are singleton-measurable and discrete although `String` has no
σ-algebra. These fail if either instance stops resolving. -/

example : MeasurableSingletonClass (DomainResult String ℕ) := inferInstance

example : DiscreteMeasurableSpace (DomainResult String ℕ) := inferInstance

/-- The instance is the coproduct structure of `Option` over the sum, up to instance unfolding. -/
example {ε α : Type} [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (DomainResult ε α)) =
      (inferInstance : MeasurableSpace (Option (DiscreteOrder ε ⊕ α))) := by
  with_reducible_and_instances rfl

/-- The equivalence with optional sums is the identity function. -/
example (x : DomainResult String ℕ) : DomainResult.measurableEquiv x = x := rfl

example (x : Option (DiscreteOrder String ⊕ ℕ)) : DomainResult.measurableEquiv.symm x = x := rfl

-- There is no measurable structure on `WithBot` in general.
/--
error: failed to synthesize
  MeasurableSpace (WithBot ℕ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth MeasurableSpace (WithBot ℕ)

/-! ## Measurable functions

`fun_prop` proves `toOption` and `value` measurable on `ℝ`. That space is not discrete, so
`Measurable.of_discrete` cannot close these goals, and `fun_prop` has to use the registered lemmas
`DomainResult.measurable_toOption` and `DomainResult.measurable_value`. These fail if either lemma
loses its `fun_prop` registration. -/

example : Measurable (DomainResult.toOption : DomainResult String ℝ → Option ℝ) := by fun_prop

example : Measurable (DomainResult.value : ℝ → DomainResult String ℝ) := by fun_prop

/-! ## Values and failure -/

/-- Half the mass returns `3`, a quarter reports an error, and a quarter diverges. -/
noncomputable def threeAtoms : Measure (DomainResult String ℕ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (DomainResult.value 3) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (DomainResult.error "timeout") +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac ⊥

example : DomainResult.success threeAtoms = (2⁻¹ : ℝ≥0∞) • Measure.dirac 3 := by
  simp [threeAtoms]

example : DomainResult.failureMass threeAtoms = 4⁻¹ + 4⁻¹ := by
  simp [threeAtoms]

end PolyFunTest.Probability.DomainMeasurable

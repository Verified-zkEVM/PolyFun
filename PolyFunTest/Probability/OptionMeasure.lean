/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import ToCslib.MeasureTheory.MeasurableSpace.Instances
import ToCslib.MeasureTheory.Measure.Option

/-!
# Optional outcomes and discrete words

`simp` evaluates `dropNone` on Dirac measures and after `withFailure`, and applies a measurable
equivalence extended to `Option`; these examples fail if `simp` can no longer do so. Inference
finds the discrete σ-algebra on a product of bit vectors, which needs ToCslib's `Finite` instance
for `BitVec`.
-/

open MeasureTheory

namespace PolyFunTest.Probability.OptionMeasure

/-- Discarding failure after a successful point keeps the point. -/
example : (Measure.dirac (some true)).dropNone = Measure.dirac true := by simp

example : (Measure.dirac (none : Option Bool)).dropNone = 0 := by simp

/-- Discarding `none` after completion recovers the measure. -/
example (μ : Measure Bool) : μ.withFailure.dropNone = μ := by simp

/-- A measurable equivalence extends to optional values. -/
example (e : Bool ≃ᵐ Bool) (b : Bool) : e.optionCongr (some b) = some (e b) := by simp

/-- Bit vectors carry the discrete σ-algebra, and it propagates to products. -/
example : DiscreteMeasurableSpace (BitVec 4 × BitVec 4) := inferInstance

end PolyFunTest.Probability.OptionMeasure

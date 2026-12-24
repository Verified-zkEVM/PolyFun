/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Losslessness of measure-valued computations

A computation is lossless when it returns with probability one: its successful-output measure is
a probability measure, Mathlib's `IsProbabilityMeasure`. Bind preserves this property when its
continuation is lossless almost everywhere. Possible zero-probability branches impose no
additional obligation.

`LosslessEvalDistSemantics m` is the mixin stating that every computation of `m` is lossless, in
every measurable structure on its outputs. It is a `Prop` beside `EvalDistSemantics m`, in the
style of the lawful classes, and supplies the `IsProbabilityMeasure` instance of every
denotation.

## Main definitions

* `LosslessEvalDistSemantics`: every computation of the monad denotes a probability measure.

## Main statements

* `evalDist.isProbabilityMeasure_bind_iff`: after a lossless first draw, a bind with a measurable
  continuation is lossless exactly when the continuation is lossless almost everywhere.
* `evalDist.isProbabilityMeasure_bind`: on a discrete intermediate space, a lossless first draw
  followed by continuations that are all lossless is lossless.
-/

public section

open MeasureTheory

universe u v

/-- A measure semantics is lossless when every computation denotes a probability measure: no
computation fails or diverges with positive probability. -/
class LosslessEvalDistSemantics (m : Type u → Type v) [EvalDistSemantics m] : Prop where
  /-- Every computation denotes a probability measure. -/
  isProbabilityMeasure {α : Type u} [MeasurableSpace α] (mx : m α) :
    IsProbabilityMeasure (evalDist mx)

/-- Under a lossless semantics, every denotation is a probability measure. -/
instance evalDist.instIsProbabilityMeasure {m : Type u → Type v} [EvalDistSemantics m]
    [LosslessEvalDistSemantics m] {α : Type u} [MeasurableSpace α] (mx : m α) :
    IsProbabilityMeasure (evalDist mx) :=
  LosslessEvalDistSemantics.isProbabilityMeasure mx

/-- Under a lossless semantics, every computation has successful-output mass one. -/
theorem evalDist_apply_univ_of_lossless {m : Type u → Type v} [EvalDistSemantics m]
    [LosslessEvalDistSemantics m] {α : Type u} [MeasurableSpace α] (mx : m α) :
    evalDist mx Set.univ = 1 :=
  measure_univ

section

variable {m : Type u → Type v} [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/-- A measurable output map preserves losslessness on the chosen output spaces. -/
theorem evalDist.isProbabilityMeasure_map [LawfulMonad m]
    (mx : m α) [IsProbabilityMeasure (evalDist mx)] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (evalDist (f <$> mx)) :=
  ⟨by rw [evalDist_map_apply_univ mx hf, measure_univ]⟩

/-- A lossless computation followed by almost everywhere lossless continuations is lossless. -/
theorem evalDist.isProbabilityMeasure_bind_of_ae (mx : m α) (f : α → m β)
    [IsProbabilityMeasure (evalDist mx)] (hf : Measurable fun a ↦ evalDist (f a))
    (hprob : ∀ᵐ a ∂evalDist mx, IsProbabilityMeasure (evalDist (f a))) :
    IsProbabilityMeasure (evalDist (mx >>= f)) := by
  rw [isProbabilityMeasure_iff, evalDist_bind_apply_univ mx f hf]
  exact lintegral_eq_const (hprob.mono fun _ ha ↦ ha.measure_univ)

/-- For a lossless input, losslessness after bind means almost everywhere lossless continuation. -/
theorem evalDist.isProbabilityMeasure_bind_iff (mx : m α) (f : α → m β)
    [IsProbabilityMeasure (evalDist mx)] (hf : Measurable fun a ↦ evalDist (f a)) :
    IsProbabilityMeasure (evalDist (mx >>= f)) ↔
      ∀ᵐ a ∂evalDist mx, IsProbabilityMeasure (evalDist (f a)) := by
  have hfinite : ∫⁻ a, evalDist (f a) Set.univ ∂evalDist mx ≠ ⊤ := by
    rw [← evalDist_bind_apply_univ mx f hf]
    exact measure_ne_top _ _
  simp only [isProbabilityMeasure_iff, evalDist_bind_apply_univ mx f hf]
  simpa only [lintegral_const, measure_univ, mul_one, Filter.EventuallyEq] using
    lintegral_eq_iff_ae_eq_of_ae_le hfinite aemeasurable_const
      (.of_forall fun a ↦ evalDist_apply_univ_le_one (f a))

/-- On a discrete intermediate space, a lossless computation followed by continuations that are
all lossless is lossless. No measurability proof for the continuation is needed. -/
theorem evalDist.isProbabilityMeasure_bind (mx : m α) (f : α → m β)
    [DiscreteMeasurableSpace α] [IsProbabilityMeasure (evalDist mx)]
    (hprob : ∀ a, IsProbabilityMeasure (evalDist (f a))) :
    IsProbabilityMeasure (evalDist (mx >>= f)) :=
  evalDist.isProbabilityMeasure_bind_of_ae mx f Measurable.of_discrete
    (Filter.Eventually.of_forall hprob)

end

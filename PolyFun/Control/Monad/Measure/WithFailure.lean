/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Control.Monad.Measure.Event
public import ToCslib.MeasureTheory.Measure.Option

/-!
# Evaluation with an explicit failure result

`evalDistWithFailure mx` extends the successful-output measure of `mx : m α` to a probability
measure on `Option α`. The outcome `none` carries the mass missing from the successful-output
measure, and `some x` carries the mass of the returned value `x`. A returned value keeps its mass
even when it encodes a rejection or an error. This is a measure, not an executable procedure: it
does not recover from failure, and it does not identify a returned error with `none`.

Under lawful semantics the mass on `none` is the probability of failure or nontermination,
`prFail` (`evalDistWithFailure_none_eq_prFail`). Without the bind law it can be larger. The
measure fold of free programs also loses mass at a call whose continuation is not almost
everywhere measurable, so a program that neither fails nor diverges can put mass on `none`.

`evalDistWithFailure` is `Measure.withFailure` applied to `evalDist`, and its laws need only the
measure semantics of the monad.

## Main definitions

* `evalDistWithFailure`: the probability measure on `Option α` with the missing mass at `none`.

## Main statements

* `evalDistWithFailure_none_eq_prFail`: under lawful semantics, the mass at `none` is `prFail`.
* `evalDistWithFailure_some`: with measurable singletons, `some x` has the mass of `x` in the
  output measure.
-/

public section

open MeasureTheory

universe u v
variable {m : Type u → Type v} [EvalDistSemantics m]
    {α : Type u} [MeasurableSpace α]

/-- Evaluate a computation with its missing mass on `none` and its returned values under `some`. -/
noncomputable def evalDistWithFailure (program : m α) : Measure (Option α) :=
  (evalDist program).withFailure

/-- The semantics' subprobability bound makes the result a probability measure. -/
@[instance]
theorem evalDistWithFailure_isProbabilityMeasure (program : m α) :
    IsProbabilityMeasure (evalDistWithFailure program) :=
  inferInstanceAs (IsProbabilityMeasure (evalDist program).withFailure)

/-- `none` carries exactly the missing successful-output mass. -/
theorem evalDistWithFailure_none (program : m α) :
    evalDistWithFailure program {none} = 1 - evalDist program Set.univ :=
  Measure.withFailure_apply_none _

/-- With measurable singletons, a returned value `x` has the same mass at `some x` as in the
output measure, also when `x` encodes an error. -/
theorem evalDistWithFailure_some [MeasurableSingletonClass α] (program : m α) (x : α) :
    evalDistWithFailure program {some x} = evalDist program {x} :=
  Measure.withFailure_apply_some _ x

/-- When the computation has total mass one, `none` has probability zero. -/
theorem evalDistWithFailure_none_of_total (program : m α)
    (total : evalDist program Set.univ = 1) :
    evalDistWithFailure program {none} = 0 := by
  rw [evalDistWithFailure_none, total, tsub_self]

/-- The failure-completed measure puts the failure probability `prFail mx` at `none`. -/
theorem evalDistWithFailure_none_eq_prFail [Monad m] [LawfulMonad m]
    [LawfulEvalDistSemantics m] (mx : m α) : evalDistWithFailure mx {none} = prFail mx := by
  rw [evalDistWithFailure_none, prFail_eq_one_sub_evalDist_univ]

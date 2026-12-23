/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Path
public import PolyFun.PFunctor.Derivative.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Marked occurrences along a run

A finite family of runs contributes a monomial per run. Its coefficient is the
weight of that run and its exponent counts the charged occurrences. Marking
an unordered set of visits therefore computes binomial moments of the charge.
-/

@[expose] public section
open MeasureTheory Polynomial
open scoped ENNReal
universe u v w
namespace PFunctor.FreeM

variable {P : PFunctor.{u, v}} [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure]
  {α : Type w}
  (p : FreeM P α) [MeasurableSpace (Path p)] [DiscreteMeasurableSpace (Path p)]
  [Finite (Path p)]

/-- Weighting each path by a function of its result retains cost–result correlations. -/
noncomputable def pathPolynomial (cost : Path p → ℕ) (reward : α → ℝ≥0∞) : ℝ≥0∞[X] :=
  (ofArity cost).countWith (fun r => reward (output p r) * pathMeasure p {r})

theorem hasseDeriv_pathPolynomial_eval_one (cost : Path p → ℕ) (reward : α → ℝ≥0∞) (k : ℕ) :
    (hasseDeriv k (pathPolynomial p cost reward)).eval 1 =
      ∫⁻ r, ((cost r).choose k : ℝ≥0∞) * reward (output p r) ∂pathMeasure p := by
  let := Fintype.ofFinite (Path p)
  rw [pathPolynomial, hasseDeriv_countWith_ofArity_eval_one, lintegral_fintype]
  simp only [mul_assoc]

variable [∀ a, DiscreteMeasurableSpace (P.B a)]

/-- A unit reward retains the full mass of the path distribution. -/
@[simp] theorem pathPolynomial_eval_one (cost : Path p → ℕ) :
    (pathPolynomial p cost (fun _ => 1)).eval 1 = 1 := by
  let := Fintype.ofFinite (Path p)
  simp [pathPolynomial, countWith_ofArity, eval_finsetSum, eval_monomial]

/-- The first derivative gives the library's expected query count. -/
theorem derivative_pathPolynomial_eval_one :
    (Polynomial.derivative (pathPolynomial p (Path.length p) (fun _ => 1))).eval 1 =
      expectedQueryCount p := by
  rw [← hasseDeriv_one', hasseDeriv_pathPolynomial_eval_one, expectedQueryCount,
    ← map_length_pathMeasure, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp

end PFunctor.FreeM

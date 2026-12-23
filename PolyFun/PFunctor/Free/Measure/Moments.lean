/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative.Count
public import PolyFun.PFunctor.Free.Measure.ExpectedCharge
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The generating polynomial of a finite run

A program with finitely many completed paths has a generating polynomial for each cost
`cost : Path p → ℕ` of its paths and each reward `reward : α → ℝ≥0∞` of its results: the sum over
paths of `probability * reward * X ^ cost`. It is the weighted count (`PFunctor.countWith`, in
`PolyFun/PFunctor/Derivative/Count.lean`) of an interface with a request for each path and an answer
for each unit of its cost. The coefficients give the distribution of the cost, and the Hasse
derivatives at one give its binomial moments: the expected number of sets of `k` paid units.

The cost may be any function of the path. An additive price on requests is the cost
`PFunctor.FreeM.Path.charge`, whose first moment is the library's expected charge.

## Main definitions

* `PFunctor.FreeM.pathPolynomial`: the generating polynomial of a cost, weighted by a reward.

## Main statements

* `PFunctor.FreeM.coeff_pathPolynomial`: the coefficient at `n` is the expected reward on the paths
  of cost `n`. With unit reward it is the probability of cost `n`
  (`PFunctor.FreeM.coeff_pathPolynomial_one`).
* `PFunctor.FreeM.eval_pathPolynomial`: the value at `z` is the expectation of `z ^ cost * reward`.
* `PFunctor.FreeM.hasseDeriv_pathPolynomial_eval_one`: the `k`-th Hasse derivative at one is the
  expectation of `cost.choose k * reward`.
* `PFunctor.FreeM.derivative_pathPolynomial_charge_eval_one`: for an additive price, the derivative
  at one is the expected charge. `PFunctor.FreeM.derivative_pathPolynomial_eval_one` is the case of
  the query count.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

universe u v w

namespace PFunctor.FreeM

variable {P : PFunctor.{u, v}} [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure] {α : Type w}
  (p : FreeM P α) [MeasurableSpace (Path p)]

/-- The generating polynomial of the cost of a run: each completed path contributes the monomial
whose exponent is its cost and whose coefficient is its probability times the reward of its result.
Weighting paths by a reward keeps the correlation between cost and result. Like
`PFunctor.countWith`, it is `0` when infinitely many paths have a nonzero coefficient. -/
@[expose] noncomputable def pathPolynomial (cost : Path p → ℕ) (reward : α → ℝ≥0∞) : ℝ≥0∞[X] :=
  (ofArity cost).countWith fun r => reward (output p r) * pathMeasure p {r}

variable [DiscreteMeasurableSpace (Path p)] [Finite (Path p)]

/-- The coefficient at `n` is the expected reward on the paths of cost `n`. -/
theorem coeff_pathPolynomial (cost : Path p → ℕ) (reward : α → ℝ≥0∞) (n : ℕ) :
    (pathPolynomial p cost reward).coeff n =
      ∫⁻ r in {r | cost r = n}, reward (output p r) ∂pathMeasure p := by
  classical
  let := Fintype.ofFinite (Path p)
  rw [← lintegral_indicator .of_discrete, lintegral_fintype, pathPolynomial, coeff_countWith,
    Finset.sum_filter]
  simp [Set.indicator_apply]

/-- With unit reward, the coefficient at `n` is the probability that the run costs exactly `n`. -/
theorem coeff_pathPolynomial_one (cost : Path p → ℕ) (n : ℕ) :
    (pathPolynomial p cost fun _ => 1).coeff n = pathMeasure p {r | cost r = n} := by
  simp [coeff_pathPolynomial]

/-- The value at `z` is the expectation of `z ^ cost`, weighted by the reward. -/
theorem eval_pathPolynomial (cost : Path p → ℕ) (reward : α → ℝ≥0∞) (z : ℝ≥0∞) :
    (pathPolynomial p cost reward).eval z =
      ∫⁻ r, z ^ cost r * reward (output p r) ∂pathMeasure p := by
  let := Fintype.ofFinite (Path p)
  simp only [pathPolynomial, countWith_ofArity, eval_finsetSum, eval_monomial, lintegral_fintype]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The `k`-th Hasse derivative at one is the expected number of sets of `k` paid units, weighted by
the reward. -/
theorem hasseDeriv_pathPolynomial_eval_one (cost : Path p → ℕ) (reward : α → ℝ≥0∞) (k : ℕ) :
    (hasseDeriv k (pathPolynomial p cost reward)).eval 1 =
      ∫⁻ r, ((cost r).choose k : ℝ≥0∞) * reward (output p r) ∂pathMeasure p := by
  let := Fintype.ofFinite (Path p)
  rw [pathPolynomial, hasseDeriv_countWith_ofArity_eval_one, lintegral_fintype]
  simp only [mul_assoc]

/-- When every path costs `n`, the generating polynomial is the monomial of degree `n` whose
coefficient is the expected reward. -/
theorem pathPolynomial_of_constant_cost (cost : Path p → ℕ) (reward : α → ℝ≥0∞) (n : ℕ)
    (hcost : ∀ r, cost r = n) :
    pathPolynomial p cost reward =
      Polynomial.monomial n (∫⁻ r, reward (output p r) ∂pathMeasure p) := by
  let := Fintype.ofFinite (Path p)
  simp only [pathPolynomial, countWith_ofArity, hcost, ← map_sum, lintegral_fintype]

variable [∀ a, DiscreteMeasurableSpace (P.B a)]

/-- With unit reward the coefficients sum to one: they are the distribution of the cost. -/
@[simp] theorem pathPolynomial_eval_one (cost : Path p → ℕ) :
    (pathPolynomial p cost fun _ => 1).eval 1 = 1 := by
  simp [eval_pathPolynomial]

/-- For an additive price `c`, the derivative at one is the expected charge of the program. -/
theorem derivative_pathPolynomial_charge_eval_one (c : P.A → ℕ) :
    (Polynomial.derivative (pathPolynomial p (Path.charge c p) fun _ => 1)).eval 1 =
      wpFold (OpSpec.expectedCharge AnswerMeasure.toMeasure fun a => (c a : ℝ≥0∞)) p
        fun _ => 0 := by
  rw [← hasseDeriv_one', hasseDeriv_pathPolynomial_eval_one]
  simpa [Function.comp_def] using lintegral_charge_pathMeasure (Nat.castAddMonoidHom ℝ≥0∞) c p

/-- For the length of the path, the derivative at one is the expected query count. -/
theorem derivative_pathPolynomial_eval_one :
    (Polynomial.derivative (pathPolynomial p (Path.length p) fun _ => 1)).eval 1 =
      expectedQueryCount p := by
  rw [funext (Path.length_eq_charge_one p), derivative_pathPolynomial_charge_eval_one,
    expectedQueryCount_eq_wpFold]
  simp only [Nat.cast_one]

end PFunctor.FreeM

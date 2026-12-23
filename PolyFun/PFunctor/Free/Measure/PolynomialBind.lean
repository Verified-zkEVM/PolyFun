/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Moments
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Generating polynomials of sequential programs

The generating polynomial (`PFunctor.FreeM.pathPolynomial`, in
`PolyFun/PFunctor/Free/Measure/Moments.lean`) of a bind under an additive price. A path of the first
program contributes its probability and its charge, and selects a continuation by its output, whose
polynomial it multiplies. The laws need an additive price, since the charge of the continuation may
not depend on what the first program already paid for.

## Main statements

* `PFunctor.FreeM.pathPolynomial_bind`: the polynomial of a bind as a sum over the paths of the
  first program.
* `PFunctor.FreeM.hasseDeriv_pathPolynomial_bind_eval_one`: the binomial moments of a bind, with no
  condition on the continuations.
* `PFunctor.FreeM.pathPolynomial_bind_of_constant`: the product law, when every continuation that
  the first program can select has the same polynomial.
* `PFunctor.FreeM.hasseDeriv_two_pathPolynomial_bind_of_constant`: in that case, the expected number
  of pairs of paid units splits into the pairs within each phase and the product of the means.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

universe u v w x

namespace PFunctor.FreeM

variable {P : PFunctor.{u, v}} {α : Type w} {β : Type x}
  [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure] [∀ a, DiscreteMeasurableSpace (P.B a)]
  (p : FreeM P α) (f : α → FreeM P β)
  [MeasurableSpace (Path p)] [DiscreteMeasurableSpace (Path p)]
  [∀ r, MeasurableSpace (Path (f (output p r)))]
  [∀ r, DiscreteMeasurableSpace (Path (f (output p r)))]
  [∀ r, Finite (Path (f (output p r)))]
  [MeasurableSpace (Path (p.bind f))] [DiscreteMeasurableSpace (Path (p.bind f))]

/-- Each path of the first program contributes its monomial, with its probability as coefficient,
times the polynomial of the continuation at its output. The continuation may depend on that output,
so its cost may be correlated with the first program's. -/
theorem pathPolynomial_bind [Fintype (Path p)] (c : P.A → ℕ) (reward : β → ℝ≥0∞) :
    pathPolynomial (p.bind f) (Path.charge c _) reward =
      ∑ r : Path p, Polynomial.monomial (Path.charge c p r) (pathMeasure p {r}) *
        pathPolynomial (f (output p r)) (Path.charge c _) reward := by
  have := fun r => Fintype.ofFinite (Path (f (output p r)))
  let := Fintype.ofEquiv _ (Path.bindEquiv p f)
  simp only [pathPolynomial]
  rw [← countWith_ofArity_sigma (fun r => pathMeasure p {r}) (Path.charge c p)
    (fun r s => reward (output (f (output p r)) s) * pathMeasure (f (output p r)) {s})
    (fun r => Path.charge c (f (output p r))), countWith_ofArity, countWith_ofArity,
    ← (Path.bindEquiv p f).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Path.bindEquiv_apply, Path.charge_joinBind, Path.output_joinBind, pathMeasure_joinBind,
    mul_left_comm]

variable [Finite (Path p)] (c : P.A → ℕ)

/-- The binomial moments of a bind. To choose `k` paid units, choose `i` in the first program and
`j` in the continuation it selects, with `i + j = k`. The continuation's moment is averaged together
with the number of choices in the first program, because the two may be correlated. -/
theorem hasseDeriv_pathPolynomial_bind_eval_one (reward : β → ℝ≥0∞) (k : ℕ) :
    (hasseDeriv k (pathPolynomial (p.bind f) (Path.charge c _) reward)).eval 1 =
      ∫⁻ r, ∑ ij ∈ Finset.antidiagonal k, ((Path.charge c p r).choose ij.1 : ℝ≥0∞) *
        (hasseDeriv ij.2 (pathPolynomial (f (output p r)) (Path.charge c _) reward)).eval 1
        ∂pathMeasure p := by
  let := Fintype.ofFinite (Path p)
  rw [pathPolynomial_bind, map_sum, eval_finsetSum, lintegral_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hasseDeriv_mul, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [eval_mul, hasseDeriv_monomial, eval_monomial, one_pow, mul_one, mul_right_comm]

variable (Q : ℝ≥0∞[X])

/-- When every continuation that the first program can select has the polynomial `Q`, the bind has
the product of `Q` with the first program's polynomial at unit reward. -/
theorem pathPolynomial_bind_of_constant (reward : β → ℝ≥0∞)
    (h : ∀ r, pathPolynomial (f (output p r)) (Path.charge c _) reward = Q) :
    pathPolynomial (p.bind f) (Path.charge c _) reward =
      pathPolynomial p (Path.charge c _) (fun _ => 1) * Q := by
  let := Fintype.ofFinite (Path p)
  rw [pathPolynomial_bind]
  simp only [h]
  simp only [pathPolynomial, countWith_ofArity, one_mul, Finset.sum_mul]

/-- An unordered pair of paid units lies within the first program, within the continuation, or has
one unit in each. When every continuation has the same polynomial, the last kind contributes the
product of the two mean charges. -/
theorem hasseDeriv_two_pathPolynomial_bind_of_constant
    (h : ∀ r, pathPolynomial (f (output p r)) (Path.charge c _) (fun _ => 1) = Q) :
    (hasseDeriv 2 (pathPolynomial (p.bind f) (Path.charge c _) fun _ => 1)).eval 1 =
      (hasseDeriv 2 (pathPolynomial p (Path.charge c _) fun _ => 1)).eval 1 +
        (Polynomial.derivative (pathPolynomial p (Path.charge c _) fun _ => 1)).eval 1 *
          (Polynomial.derivative Q).eval 1 +
        (hasseDeriv 2 Q).eval 1 := by
  obtain ⟨r⟩ := nonempty_of_isProbabilityMeasure (pathMeasure p)
  have hQ : Q.eval 1 = 1 := by rw [← h r, pathPolynomial_eval_one]
  rw [pathPolynomial_bind_of_constant p f c Q _ h, hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, hQ, add_comm, add_left_comm]

end PFunctor.FreeM

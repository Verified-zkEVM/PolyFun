/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Moments
public import PolyFun.PFunctor.Free.Path.Charge
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Generating polynomials of sequential programs

A prefix contributes its mass and charge, then selects the polynomial of its continuation
by its output. A constant continuation polynomial gives ordinary multiplication.
-/

public section
open MeasureTheory Polynomial
open scoped ENNReal

universe u v w x
namespace PFunctor.FreeM

variable {P : PFunctor.{u, v}} {α : Type w} {β : Type x}

/-- Recording a sequential path amounts to joining the two recorded subpaths. -/
theorem withPath_bind (p : FreeM P α) (f : α → FreeM P β) :
    withPath (p.bind f) = (withPath p).bind fun r =>
      FreeM.map (Path.joinBind p f r) (withPath (f (output p r))) := by
  induction p using FreeM.rec with
  | pure a =>
    change withPath (f a) = FreeM.map id (withPath (f a))
    simp
  | liftBind a k ih =>
    rw [withPath_liftBind_bind]
    change withPath (FreeM.liftBind a (fun b => (k b).bind f)) = _
    rw [withPath_liftBind]
    apply congrArg (FreeM.liftBind a)
    funext b
    rw [ih, FreeM.map_bind]
    apply congrArg (FreeM.bind (withPath (k b)))
    funext r
    rw [← FreeM.comp_map]
    rfl

/-- A path of a sequential program splits uniquely at the bind. -/
def Path.bindEquiv (p : FreeM P α) (f : α → FreeM P β) :
    (Σ r : Path p, Path (f (output p r))) ≃ Path (p.bind f) :=
  ⟨fun z => Path.joinBind p f z.1 z.2, Path.splitBind p f,
    fun ⟨_, _⟩ => Path.splitBind_joinBind _ _ _ _, Path.joinBind_splitBind p f⟩

variable [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure]
  [∀ a, DiscreteMeasurableSpace (P.B a)] (p : FreeM P α) (f : α → FreeM P β)
  [MeasurableSpace (Path p)] [DiscreteMeasurableSpace (Path p)]
  [∀ a, MeasurableSpace (Path (f a))] [∀ a, DiscreteMeasurableSpace (Path (f a))]
  [MeasurableSpace (Path (p.bind f))] [DiscreteMeasurableSpace (Path (p.bind f))]

/-- When every path costs n, the generating polynomial is a single monomial. -/
theorem pathPolynomial_of_constant_charge [Finite (Path p)] (c : P.A → ℕ) (n : ℕ)
    (hc : ∀ r, Path.charge c p r = n) :
    pathPolynomial p (Path.charge c p) (fun _ => 1) = Polynomial.monomial n 1 := by
  let := Fintype.ofFinite (Path p)
  have hm : ∑ r : Path p, pathMeasure p {r} = 1 := by
    simp
  simp only [pathPolynomial, countWith_ofArity, hc, one_mul, ← map_sum, hm]

/-- The suffix probability is taken in the continuation selected by this prefix. -/
theorem pathMeasure_joinBind [Finite (Path p)] (r : Path p) (s : Path (f (output p r))) :
    pathMeasure (p.bind f) {Path.joinBind p f r s} =
      pathMeasure p {r} * pathMeasure (f (output p r)) {s} := by
  classical
  let := Fintype.ofFinite (Path p)
  unfold pathMeasure
  rw [withPath_bind, denote_bind_of_discrete, Measure.bind_apply (measurableSet_singleton _)
    Measurable.of_discrete.aemeasurable, lintegral_fintype, Finset.sum_eq_single r]
  · rw [denote_map_of_discrete, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _), mul_comm]
    have he : Path.joinBind p f r ⁻¹' {Path.joinBind p f r s} = {s} := by
      ext t
      change Path.joinBind p f r t = Path.joinBind p f r s ↔ t = s
      refine ⟨fun h => ?_, congrArg _⟩
      have eq := congrArg (Path.splitBind p f) h
      simpa only [Path.splitBind_joinBind, Sigma.mk.injEq, heq_eq_eq, true_and] using eq
    rw [he]
  · intro t _ hne
    rw [denote_map_of_discrete, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _)]
    have he : Path.joinBind p f t ⁻¹' {Path.joinBind p f r s} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro u h
      apply hne
      change Path.joinBind p f t u = Path.joinBind p f r s at h
      simpa only [Path.splitBind_joinBind] using
        congrArg (fun z => (Path.splitBind p f z).1) h
    rw [he, measure_empty, zero_mul]
  · simp

variable [Fintype (Path p)] [∀ a, Finite (Path (f a))]

/-- Compose additive charges without forgetting the dependence of cost on output. -/
theorem pathPolynomial_bind (c : P.A → ℕ) (h : β → ℝ≥0∞) :
    pathPolynomial (p.bind f) (Path.charge c _) h =
      ∑ r : Path p, Polynomial.monomial (Path.charge c p r) (pathMeasure p {r}) *
        pathPolynomial (f (output p r)) (Path.charge c _) h := by
  classical
  have := fun a => Fintype.ofFinite (Path (f a))
  let := Fintype.ofEquiv _ (Path.bindEquiv p f)
  unfold pathPolynomial
  rw [← countWith_ofArity_sigma (fun r => pathMeasure p {r}) (Path.charge c p)
    (fun r s => h (output (f (output p r)) s) * pathMeasure (f (output p r)) {s})
    (fun r => Path.charge c (f (output p r)))]
  symm
  rw [countWith_ofArity, countWith_ofArity]
  apply Fintype.sum_equiv (Path.bindEquiv p f)
  rintro ⟨r, s⟩
  dsimp only [Path.bindEquiv, Equiv.coe_fn_mk]
  rw [Path.charge_joinBind, Path.output_joinBind, pathMeasure_joinBind, mul_left_comm]

omit [Fintype (Path p)] in
/-- When all continuations have polynomial Q, composition multiplies by Q. -/
theorem pathPolynomial_bind_of_constant [Finite (Path p)] (c : P.A → ℕ) (h : β → ℝ≥0∞) (Q : ℝ≥0∞[X])
    (he : ∀ a, pathPolynomial (f a) (Path.charge c _) h = Q) :
    pathPolynomial (p.bind f) (Path.charge c _) h =
      pathPolynomial p (Path.charge c _) (fun _ => 1) * Q := by
  let := Fintype.ofFinite (Path p)
  rw [pathPolynomial_bind]
  simp only [he]
  simp only [pathPolynomial, countWith_ofArity, one_mul, Finset.sum_mul]

omit [Fintype (Path p)] in
/-- An unordered pair lies within the prefix, straddles the bind or lies within the suffix.
The cross term factors when every continuation has the same charge distribution. -/
theorem hasseDeriv_two_pathPolynomial_bind_of_constant [Finite (Path p)]
    (c : P.A → ℕ) (Q : ℝ≥0∞[X])
    (h : ∀ a, pathPolynomial (f a) (Path.charge c _) (fun _ => 1) = Q) :
    let T := pathPolynomial p (Path.charge c p) (fun _ => 1)
    (hasseDeriv 2 (pathPolynomial (p.bind f) (Path.charge c _) (fun _ => 1))).eval 1 =
      (hasseDeriv 2 T).eval 1 +
        (Polynomial.derivative T).eval 1 * (Polynomial.derivative Q).eval 1 +
        (hasseDeriv 2 Q).eval 1 := by
  obtain ⟨r⟩ := nonempty_of_isProbabilityMeasure (pathMeasure p)
  have hq : Q.eval 1 = 1 := by rw [← h (output p r), pathPolynomial_eval_one]
  rw [pathPolynomial_bind_of_constant p f c _ Q h, hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, hq, add_comm, add_left_comm]

end PFunctor.FreeM

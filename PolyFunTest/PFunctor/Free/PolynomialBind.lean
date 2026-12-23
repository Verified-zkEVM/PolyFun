/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.PolynomialBind
public import PolyFun.PFunctor.Free.Measure.Uniform

/-!
# Generating polynomials of sequential coin programs

A free toss chooses between two paid requests and none, and two phases each pay once.
-/

@[expose] public section

open _root_.PFunctor FreeM MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal

namespace PolyFunTest.Burst

/-- A free request `false` and a paid request `true`, each answered by a fair coin. -/
abbrev ops : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

noncomputable instance : ops.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty ops

/-- The free toss. -/
def toss : FreeM ops Bool := FreeM.lift false

/-- After heads make two paid requests, after tails none. -/
def next (b : Bool) : FreeM ops Unit := if b then do
    let _ ← FreeM.lift true
    let _ ← FreeM.lift true
    pure ()
  else pure ()

/-- The request `true` costs one. -/
def price (b : Bool) : ℕ := if b then 1 else 0

local instance {α : Type} (p : FreeM ops α) : MeasurableSpace (Path p) := ⊤
local instance {α : Type} (p : FreeM ops α) : DiscreteMeasurableSpace (Path p) :=
  ⟨fun _ => trivial⟩

private theorem coinMass (b : Bool) :
    pathMeasure toss {(⟨b, ⟨⟩⟩ : Path toss)} = 2⁻¹ := by
  have e : (output toss) ⁻¹' {b} = {(⟨b, ⟨⟩⟩ : Path toss)} := by
    ext ⟨a, u⟩
    cases u
    change a = b ↔ (⟨a, ⟨⟩⟩ : Σ _ : Bool, PUnit) = ⟨b, ⟨⟩⟩
    simp
  rw [← e, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
    map_output_pathMeasure toss]
  change evalDist (FreeM.lift (P := ops) false) _ = _
  rw [(isUniform_lift (P := ops) false rfl).evalDist_eq, uniformOn_univ_apply_singleton]
  simp

/-! ## A continuation that depends on the result

The polynomial is `(1 + X²) / 2`, with half a pair on average. A law that used one continuation for
both results of the toss, or charged the toss, would give another value. This fails if
`pathPolynomial_bind` asks the continuations to be alike, or for anything else that these two are
not. -/

theorem burst :
    pathPolynomial (toss.bind next) (Path.charge price _) (fun _ => 1) =
      Polynomial.monomial 2 (2⁻¹) + Polynomial.monomial 0 (2⁻¹) := by
  rw [pathPolynomial_bind toss next]
  have h (b : Bool) : pathPolynomial (next b) (Path.charge price _) (fun _ => 1) =
      Polynomial.monomial (if b then 2 else 0) 1 := by
    rw [pathPolynomial_of_constant_cost (next b) _ _ (if b then 2 else 0)]
    · simp
    · cases b
      · exact fun _ => rfl
      · exact fun ⟨_, _, _⟩ => rfl
  change (∑ r : (Σ _ : Bool, PUnit), _) = _
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  simp only [Fintype.sum_unique, h]
  change Polynomial.monomial 0 (pathMeasure toss {(⟨true, ⟨⟩⟩ : Path toss)}) *
      Polynomial.monomial 2 1 +
    Polynomial.monomial 0 (pathMeasure toss {(⟨false, ⟨⟩⟩ : Path toss)}) *
      Polynomial.monomial 0 1 = _
  rw [coinMass true, coinMass false, monomial_mul_monomial, monomial_mul_monomial,
    mul_one]

example :
    (hasseDeriv 2 (pathPolynomial (toss.bind next) (Path.charge price _) fun _ => 1)).eval 1 =
      2⁻¹ := by
  rw [burst, map_add, hasseDeriv_monomial, hasseDeriv_monomial]
  simp

/-! ## Two phases that each pay once

The only pair has one unit in each phase, so the pairs within the phases are zero and the product of
the two means is the whole count. This fails if the pair law asks for more than one polynomial common
to the continuations. -/

/-- One request, whose answer is discarded. -/
def phase : FreeM ops Unit := toss.bind fun _ => pure ()

example :
    (hasseDeriv 2 (pathPolynomial (phase.bind fun _ => phase)
      (Path.charge (fun _ => 1) _) (fun _ => 1))).eval 1 = 1 := by
  have one : pathPolynomial phase (Path.charge (fun _ => 1) _) (fun _ => 1) = Polynomial.X := by
    rw [pathPolynomial_of_constant_cost phase _ _ 1 fun ⟨_, _⟩ => rfl]
    simp [monomial_one_one_eq_X]
  rw [hasseDeriv_two_pathPolynomial_bind_of_constant phase (fun _ => phase) _ _ fun _ => one]
  simp [one, hasseDeriv_X 2 (by decide)]

end PolyFunTest.Burst

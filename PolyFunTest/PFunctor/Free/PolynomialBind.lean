/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.PolynomialBind
public import PolyFun.PFunctor.Free.Measure.Uniform

/-!
# Two paid operations or none

The first operation is a free coin toss. Only one of its two results triggers the paid calls.
-/

@[expose] public section
namespace PolyFunTest.Burst

open _root_.PFunctor FreeM MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal

abbrev ops : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩
noncomputable instance : ops.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty ops

def toss : FreeM ops Bool := FreeM.lift false
def next (b : Bool) : FreeM ops Unit := if b then do
    let _ ← FreeM.lift true
    let _ ← FreeM.lift true
    pure ()
  else pure ()
def price (b : Bool) : ℕ := if b then 1 else 0

local instance (p : FreeM ops Unit) : MeasurableSpace (Path p) := ⊤
local instance (p : FreeM ops Unit) : DiscreteMeasurableSpace (Path p) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Path toss) := ⊤
local instance : DiscreteMeasurableSpace (Path toss) := ⟨fun _ => trivial⟩
local instance : Fintype (Path toss) := inferInstanceAs (Fintype (Σ _ : Bool, PUnit))
local instance (b : Bool) : Fintype (Path (next b)) := by
  cases b
  · exact inferInstanceAs (Fintype PUnit)
  · exact inferInstanceAs (Fintype (Σ _ : Bool, Σ _ : Bool, PUnit))
local instance : Fintype (Path (toss.bind next)) :=
  Fintype.ofEquiv (Σ r : Path toss, Path (next (output toss r)))
    (Path.bindEquiv toss next)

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

theorem burst :
    pathPolynomial (toss.bind next) (Path.charge price _) (fun _ => 1) =
      Polynomial.monomial 2 (2⁻¹) + Polynomial.monomial 0 (2⁻¹) := by
  rw [pathPolynomial_bind toss next]
  have h (b : Bool) : pathPolynomial (next b) (Path.charge price _) (fun _ => 1) =
      Polynomial.monomial (if b then 2 else 0) 1 := by
    apply pathPolynomial_of_constant_charge
    cases b
    · intro r
      rfl
    · rintro ⟨a, b, r⟩
      rfl
  change (∑ r : (Σ _ : Bool, PUnit), _) = _
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  simp only [Fintype.sum_unique, h]
  change Polynomial.monomial 0 (pathMeasure toss {(⟨true, ⟨⟩⟩ : Path toss)}) *
      Polynomial.monomial 2 1 +
    Polynomial.monomial 0 (pathMeasure toss {(⟨false, ⟨⟩⟩ : Path toss)}) *
      Polynomial.monomial 0 1 = _
  rw [coinMass true, coinMass false, monomial_mul_monomial, monomial_mul_monomial,
    mul_one]

end PolyFunTest.Burst

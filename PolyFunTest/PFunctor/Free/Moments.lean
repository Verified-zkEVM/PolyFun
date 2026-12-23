/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Moments
public import PolyFun.PFunctor.Free.Measure.Uniform

/-!
# Generating polynomials of finite runs

Closed coin programs whose cost distributions are known by hand.
-/

@[expose] public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal
open _root_.PFunctor FreeM

namespace PolyFunTest.Moments

/-! ## Moments of a weighted count

A constant cost of one and a cost of zero or two with equal chances have the same mean, and expect
zero pairs and half a pair. This fails if the second Hasse derivative is replaced by the second
derivative, which is twice as large, or by a function of the mean. -/

example :
    let mass := fun _ : Bool => (2 : ℝ≥0∞)⁻¹
    let steady := (ofArity (fun _ : Bool => 1)).countWith mass
    let burst := (ofArity (fun b : Bool => if b then 2 else 0)).countWith mass
    (hasseDeriv 1 steady).eval 1 = (hasseDeriv 1 burst).eval 1 ∧
      (hasseDeriv 2 steady).eval 1 = 0 ∧ (hasseDeriv 2 burst).eval 1 = 2⁻¹ := by
  simp only [hasseDeriv_countWith_ofArity_eval_one, Fintype.sum_bool]
  simp [Nat.choose, two_mul]

/-! ## The polynomial of one toss

The toss costs two and earns the reward on heads, and costs nothing on tails. Its polynomial is
`X² / 2`. If the reward were averaged apart from the cost, the coefficient at zero would be a
quarter. The last example enumerates the paths of a program that stops early on tails: it fails if
the enumeration stops computing, or counts one path for each tape of answers. -/

/-- One request, answered by a fair coin. -/
abbrev coin : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

noncomputable instance : coin.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty coin

/-- Toss the coin once and return the result. -/
def toss : FreeM coin Bool := FreeM.lift ()

local instance (p : FreeM coin Bool) : MeasurableSpace (Path p) := ⊤
local instance (p : FreeM coin Bool) : DiscreteMeasurableSpace (Path p) := ⟨fun _ => trivial⟩

private theorem coeff_toss (n : ℕ) :
    (pathPolynomial toss (fun r => if output toss r then 2 else 0)
      (fun b => if b then 1 else 0)).coeff n = if n = 2 then 2⁻¹ else 0 := by
  rw [coeff_pathPolynomial toss,
    show {r | (if output toss r then 2 else 0) = n} =
      output toss ⁻¹' {b : Bool | (if b then 2 else 0) = n} from rfl,
    ← setLIntegral_map (g := output toss) (f := fun b : Bool => if b then 1 else 0)
      .of_discrete .of_discrete .of_discrete, map_output_pathMeasure toss]
  change ∫⁻ b in _, _ ∂evalDist (FreeM.lift (P := coin) ()) = _
  rw [(isUniform_lift (P := coin) () rfl).evalDist_eq, ← lintegral_indicator .of_discrete,
    lintegral_fintype]
  simp only [uniformOn_univ_apply_singleton]
  simp [Set.indicator_apply, eq_comm]

example : pathPolynomial toss (fun r => if output toss r then 2 else 0)
    (fun b => if b then 1 else 0) = Polynomial.monomial 2 (2⁻¹ : ℝ≥0∞) := by
  ext n
  rw [coeff_toss]
  grind [Polynomial.coeff_monomial]

/-- Toss once, and again after heads. -/
def tossTwice : FreeM coin Bool := toss.bind fun b => if b then toss else pure false

example : Fintype.card (Path tossTwice) = 3 := by decide

/-! ## Weighted products -/

-- Two Boolean choices of weights 2 and 3 have total weight 12 at cost one.
example :
    ((ofArity (fun x : Fin 2 → Bool => ∑ i, if x i then 1 else 0)).countWith
      (fun x => ∏ i, if x i then (3 : ℕ) else 2)).coeff 1 = 12 := by
  rw [countWith_ofArity_pi (β := fun _ : Fin 2 => Bool) (fun _ b => if b then 1 else 0)
    (fun _ b => if b then (3 : ℕ) else 2)]
  simp only [countWith_ofArity, Fintype.sum_bool, Fin.prod_univ_two, add_mul, mul_add,
    monomial_mul_monomial, coeff_add, coeff_monomial]
  norm_num

-- An empty family has exactly one empty outcome of weight one and zero cost.
example :
    (ofArity (fun x : Fin 0 → Bool => ∑ i, if x i then 1 else 0)).countWith
        (fun x => ∏ i, if x i then (3 : ℕ) else 2) = 1 := by
  exact (countWith_ofArity_pi (β := fun _ : Fin 0 => Bool) (fun _ b => if b then 1 else 0)
    (fun _ b => if b then (3 : ℕ) else 2)).trans (by simp)

end PolyFunTest.Moments

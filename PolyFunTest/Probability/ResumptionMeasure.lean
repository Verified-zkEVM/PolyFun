/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, XC0R
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import PolyFun.PFunctor.Resumption.Measure
public import ToCslib.MeasureTheory.MeasurableSpace.Instances
public import ToCslib.MeasureTheory.Measure.Monotone

/-!
# Measure semantics of resumptions

Regression tests for `PolyFun.PFunctor.Resumption.Measure` and the staged lemmas of
`ToCslib.MeasureTheory.Measure.Monotone`. They cover finite observations of a resumption that
returns after one query, and the finite and limiting laws of a rejection sampler that may never
return. They also cover the returned measure of an embedded finite program and its query bound, and
a resumption that never returns. The last groups show why the supremum lemma asks for a monotone
sequence, and test generalized congruence through a Giry bind and the universes of the results.

The result type has a universe of its own, independent of the universes of the operations and
answers. The universe tests instantiate results above and below the answer universe.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PFunctor
open scoped ENNReal

namespace PolyFunTest.Probability.ResumptionMeasure

/-- One operation whose answer is a bit. -/
@[reducible] def coinSpec : PFunctor.{0, 0} := ⟨PUnit, fun _ => Bool⟩

/-- A fair coin: uniform answers on the two-point type. -/
noncomputable instance : coinSpec.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty _

/-! ## Finite observations of possible nontermination

A resumption that returns after one query has no output mass at fuel `0`, which `simp` closes
alone, returns `true` at fuel `1`, and has returned mass one. These fail on an off-by-one fuel
count, on cutoff mass counted as output, or if `outputMeasure_query_zero` leaves the simp set. -/

/-- A resumption that needs one visible query before returning. -/
def delayedTrue : Resumption coinSpec Bool :=
  Resumption.query PUnit.unit fun _ => pure true

/-- At zero fuel the computation has no returned-output mass. -/
example : Resumption.outputMeasure 0 delayedTrue = 0 := by
  simp [delayedTrue]

-- The control for the zero-fuel example: without `outputMeasure_query_zero` in the simp set,
-- `simp` leaves the goal open, so that example checks the lemma's simp attribute.
attribute [-simp] Resumption.outputMeasure_query_zero in
example : Resumption.outputMeasure 0 delayedTrue = 0 := by
  fail_if_success (simp [delayedTrue]; done)
  rw [delayedTrue, Resumption.outputMeasure_query_zero (P := coinSpec)]

/-- At one unit of fuel it has returned `true`. The cutoff marker has not been conflated with a
failure result. -/
theorem outputMeasure_one_delayedTrue :
    Resumption.outputMeasure 1 delayedTrue = Measure.dirac true := by
  rw [delayedTrue, Resumption.outputMeasure_query_succ (P := coinSpec)]
  rw [Measure.bind_const,
    (AnswerMeasure.isProbabilityMeasure (P := coinSpec) PUnit.unit).measure_univ, one_smul]
  exact Resumption.outputMeasure_pure (P := coinSpec) 0 true

/-- The fuel-free returned-output semantics sees the delayed return with total mass one. -/
example : Resumption.returnedMeasure delayedTrue Set.univ = 1 := by
  apply le_antisymm (Resumption.returnedMeasure_apply_univ_le_one delayedTrue)
  calc
    1 = Resumption.outputMeasure 1 delayedTrue Set.univ := by
      rw [outputMeasure_one_delayedTrue]
      simp
    _ ≤ Resumption.returnedMeasure delayedTrue Set.univ :=
      (Resumption.outputMeasure_le_returnedMeasure 1 delayedTrue) Set.univ

/-! ## A rejection sampler that may never return

A continuing rejection sampler draws one of four outcomes and repeats on the fourth. Its cutoff
mass after `k` queries is `4⁻¹ ^ k`, its returned measure is uniform on the three accepted values,
and it returns almost surely. The proofs unfold `truncateMeasure` to the denotation of a finite
truncation, so they fail if that definition stops being exposed. The computed values fail on an
off-by-one fuel count, on cutoff mass counted as output, or on a supremum that is not taken
pointwise. -/

namespace Rejection

/-- A request for one of four equiprobable outcomes. -/
abbrev four : PFunctor.{0, 0} := ⟨Unit, fun _ => Fin 4⟩

noncomputable instance : four.AnswerMeasure where
  toMeasure _ := uniformOn Set.univ
  isProbabilityMeasure _ := inferInstance

/-- Accept the first three outcomes and reject the fourth. -/
def accept (x : Fin 4) : Option (Fin 3) :=
  if h : x.val < 3 then some ⟨x.val, h⟩ else none

/-- Return an accepted value or request another uniform sample. -/
def step : Option (Fin 3) → Fin 3 ⊕ four.Obj (Option (Fin 3))
  | some x => .inl x
  | none => .inr ⟨(), accept⟩

/-- Repeat the four-outcome request until one of the three accepted values is drawn. -/
def sample : Resumption four (Fin 3) := Resumption.corec step none

theorem corec_some (x : Fin 3) :
    Resumption.corec step (some x) = Resumption.pure x := by
  apply Resumption.eq_of_dest_eq
  simp [step]

theorem sample_unfold : sample = Resumption.query () (fun x =>
    match accept x with
    | some y => Resumption.pure y
    | none => sample) := by
  apply Resumption.eq_of_dest_eq
  rw [sample, Resumption.dest_corec, Resumption.dest_query]
  change (Sum.inr (⟨(), fun x => Resumption.corec step (accept x)⟩ :
    four.Obj (Resumption four (Fin 3))) : Fin 3 ⊕ _) = _
  apply congrArg Sum.inr
  congr 1
  funext x
  cases h : accept x with
  | none => rfl
  | some y => exact corec_some y

theorem truncate_zero : Resumption.truncateMeasure 0 sample = Measure.dirac none := by
  rw [sample_unfold, Resumption.truncateMeasure_query_zero (P := four)]

theorem truncate_succ (k : ℕ) :
    Resumption.truncateMeasure (k + 1) sample =
      Measure.bind (uniformOn (Set.univ : Set (Fin 4))) (fun x =>
        match accept x with
        | some y => Measure.dirac (some y)
        | none => Resumption.truncateMeasure k sample) := by
  conv_lhs => rw [sample_unfold]
  unfold Resumption.truncateMeasure
  rw [Resumption.truncate_query_succ,
    FreeM.denote_liftBind (P := four) _ _ Measurable.of_discrete.aemeasurable]
  apply Measure.bind_congr_right
  exact Filter.Eventually.of_forall fun x => by
    cases h : accept x <;> simp [h]

theorem truncate_succ_apply (k : ℕ) (E : Set (Option (Fin 3))) :
    Resumption.truncateMeasure (k + 1) sample E =
      (Measure.dirac (some (0 : Fin 3)) E + Measure.dirac (some (1 : Fin 3)) E +
        Measure.dirac (some (2 : Fin 3)) E + Resumption.truncateMeasure k sample E) *
        (4 : ℝ≥0∞)⁻¹ := by
  rw [truncate_succ, Measure.bind_apply (Set.to_countable E).measurableSet
    Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp [Fin.sum_univ_succ, accept, uniformOn_univ, ← add_mul, add_assoc]

theorem cutoff_mass (k : ℕ) :
    Resumption.truncateMeasure k sample {none} = (4 : ℝ≥0∞)⁻¹ ^ k := by
  induction k with
  | zero => simp [truncate_zero]
  | succ k ih => rw [truncate_succ_apply]; simp [ih, pow_succ]

theorem returned_singleton_succ (k : ℕ) (x : Fin 3) :
    Resumption.outputMeasure (k + 1) sample {x} =
      (1 + Resumption.outputMeasure k sample {x}) * (4 : ℝ≥0∞)⁻¹ := by
  simp only [Resumption.outputMeasure, Measure.dropNone_apply_singleton]
  rw [truncate_succ_apply]
  fin_cases x <;> simp

theorem returned_singleton_finite (k : ℕ) (x : Fin 3) :
    Resumption.outputMeasure k sample {x} =
      ∑ j ∈ Finset.range k, (4 : ℝ≥0∞)⁻¹ ^ (j + 1) := by
  induction k with
  | zero => simp [Resumption.outputMeasure, truncate_zero]
  | succ k ih =>
      rw [returned_singleton_succ, ih, add_mul, one_mul]
      rw [Finset.sum_range_succ']
      simp only [pow_succ, Finset.sum_mul, pow_zero, one_mul]
      exact add_comm _ _

theorem returned_uniform : Resumption.returnedMeasure sample =
    uniformOn (Set.univ : Set (Fin 3)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Resumption.returnedMeasure_apply (P := four) _ _ (measurableSet_singleton _)]
  simp_rw [returned_singleton_finite]
  rw [← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_geometric_add_one, uniformOn_univ]
  norm_num
  change ((4 : NNReal) : ℝ≥0∞)⁻¹ *
    ((1 : NNReal) - ((4 : NNReal) : ℝ≥0∞)⁻¹)⁻¹ = ((3 : NNReal) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv, ← ENNReal.coe_sub, ← ENNReal.coe_inv,
    ← ENNReal.coe_mul, ← ENNReal.coe_inv]
  · apply congrArg (fun r : NNReal => (r : ℝ≥0∞))
    apply NNReal.eq
    norm_num [NNReal.sub_def]
  all_goals norm_num [NNReal.sub_def]

theorem almost_sure_return : Resumption.returnedMeasure sample Set.univ = 1 := by
  rw [returned_uniform]
  exact measure_univ

end Rejection

/-! ## Embedded finite programs and their query bound

The returned measure of a one-query program embedded as a resumption is computed to a value: mass
`2⁻¹` at `true`. With fuel below the query bound the output measure is zero, not the program's
measure, so `outputMeasure_toResumption` needs its bound. These fail if the embedding, the bound
or the fuel count is off by one, or if cutoff mass is counted as output. -/

/-- One flip of the coin, as a finite program. -/
def coinFlip : FreeM coinSpec Bool := FreeM.lift (P := coinSpec) PUnit.unit

example : Resumption.returnedMeasure (FreeM.toResumption coinFlip) {true} = 2⁻¹ := by
  have hbound : coinFlip.IsTotalRollBound 1 := by
    rw [coinFlip, FreeM.lift]
    exact (FreeM.isTotalRollBound_liftBind_iff _ _ _).2 ⟨Nat.one_pos, fun _ => trivial⟩
  rw [Resumption.returnedMeasure_toResumption coinFlip hbound, coinFlip,
    FreeM.denote_lift (P := coinSpec)]
  change (uniformOn Set.univ : Measure Bool) {true} = 2⁻¹
  rw [uniformOn_univ]
  simp

/-- Below the query bound the output measure has not reached the program's measure. -/
example : Resumption.outputMeasure 0 (FreeM.toResumption coinFlip) = 0 := by
  rw [coinFlip, FreeM.lift, FreeM.toResumption_liftBind,
    Resumption.outputMeasure_query_zero (P := coinSpec)]

/-! ## A computation that never returns

A resumption that queries forever has no output mass at any fuel, so its returned measure is zero
and all of its mass is missing. These fail if a finite observation of a computation that never
returns has positive mass. -/

/-- A resumption that asks for a coin forever and never returns. -/
def spin : Resumption coinSpec Bool :=
  Resumption.corec (fun _ : Unit => .inr ⟨PUnit.unit, fun _ => ()⟩) ()

theorem spin_unfold : spin = Resumption.query PUnit.unit fun _ => spin := by
  apply Resumption.eq_of_dest_eq
  rw [spin, Resumption.dest_corec, Resumption.dest_query]
  rfl

theorem outputMeasure_spin (k : ℕ) : Resumption.outputMeasure k spin = 0 := by
  induction k with
  | zero => rw [spin_unfold, Resumption.outputMeasure_query_zero (P := coinSpec)]
  | succ k ih =>
      rw [spin_unfold, Resumption.outputMeasure_query_succ (P := coinSpec), ih]
      exact Measure.bind_zero_right _

example : Resumption.returnedMeasure spin = 0 := by
  ext s hs
  rw [Resumption.returnedMeasure_apply spin s hs]
  simp [outputMeasure_spin]

/-! ## The supremum of a sequence that is not monotone

Dirac masses alternating between `true` and `false` have pointwise supremum one on `univ`, while
their lattice supremum lies above both and has mass two. This group is the counterexample showing
why `iSup_apply_of_monotone` needs its monotonicity hypothesis. It fails if Mathlib's lattice of
measures changes so that the supremum is pointwise. -/

/-- Dirac masses alternating between `true` and `false`. -/
noncomputable def alternating (n : ℕ) : Measure Bool := Measure.dirac (decide (Even n))

example : ¬Monotone alternating := fun h => by
  simpa [alternating] using h (Nat.zero_le 1) {true}

example : ⨆ n, alternating n Set.univ = 1 := by
  simp_rw [alternating, measure_univ, ciSup_const]

example : (⨆ n, alternating n) Set.univ = 2 := by
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b
    cases b <;> simp
  apply le_antisymm
  · have hle : ⨆ n, alternating n ≤ Measure.dirac true + Measure.dirac false :=
      iSup_le fun n => by
        unfold alternating
        cases decide (Even n)
        · exact Measure.le_add_left le_rfl
        · exact Measure.le_add_right le_rfl
    refine (hle Set.univ).trans_eq ?_
    simp [one_add_one_eq_two]
  · have h0 : alternating 0 ≤ ⨆ n, alternating n := le_iSup alternating 0
    have h1 : alternating 1 ≤ ⨆ n, alternating n := le_iSup alternating 1
    rw [huniv, measure_union (by simp) (measurableSet_singleton false), ← one_add_one_eq_two]
    gcongr
    · exact le_trans (by simp [alternating]) (h0 {true})
    · exact le_trans (by simp [alternating]) (h1 {false})

/-! ## Generalized congruence through a Giry bind

`gcongr` descends into the continuations of a bind through `bind_mono_right_of_forall`, which no
library proof reaches by `gcongr`. This fails if that lemma loses its `@[gcongr]` attribute. -/

example (μ ν : Measure Bool) (f g : Bool → Measure Bool) (h : ∀ x, f x ≤ g x) :
    μ.bind f + ν ≤ μ.bind g + ν := by
  gcongr with x
  · exact Measurable.of_discrete.aemeasurable
  · exact Measurable.of_discrete.aemeasurable
  · exact h x

/-! ## Universes of the results

The measures and laws take results in a universe of their own. These fail if the result universe
is tied to the universe of the answers: results in `Type 1` over answers in `Type`, and results in
`Type` over answers in `Type 1`. -/

example {β : Type 1} [MeasurableSpace β] (computation : Resumption coinSpec β) :
    Resumption.returnedMeasure computation Set.univ ≤ 1 :=
  Resumption.returnedMeasure_apply_univ_le_one computation

example {α : Type 1} [MeasurableSpace α] (c : FreeM coinSpec α) {k : ℕ}
    (h : c.IsTotalRollBound k) :
    Resumption.returnedMeasure (FreeM.toResumption c) = FreeM.denote c :=
  Resumption.returnedMeasure_toResumption c h

example {P : PFunctor.{0, 1}} [∀ a, MeasurableSpace (P.B a)]
    [∀ a, DiscreteMeasurableSpace (P.B a)] [P.AnswerMeasure] (computation : Resumption P Bool) :
    Resumption.returnedMeasure computation Set.univ ≤ 1 :=
  Resumption.returnedMeasure_apply_univ_le_one computation

end PolyFunTest.Probability.ResumptionMeasure

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.EvalDist
public import PolyFun.Control.Monad.Measure.WithFailure
public import PolyFunTest.Probability.MeasurabilityBoundary

/-!
# Measure semantics of free programs

Regression tests for the `EvalDistSemantics` instance of `PFunctor.FreeM P`, over a fair coin and
across universes, and for a program whose missing mass is not failure.

The instances name the universe of the results, so they apply at results in any universe,
independently of the universes of the operations and answers. The tests instantiate them at
results below and above the answer universe. An instance whose result universe were tied to the
answer universe would fail the tests at results in `Type` over answers in `Type 1`, which is where
`prEvent` lives.
-/

public section

open MeasureTheory ProbabilityTheory PFunctor

namespace PolyFunTest.Probability.FreeEvalDist

/-! ## A fair coin -/

/-- One operation whose answer is a bit. -/
@[expose, reducible] def Coin : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- A fair coin: uniform answers on the two-point type. -/
noncomputable instance : Coin.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty Coin

/-- One flip. -/
@[expose] def flip : FreeM Coin Bool := FreeM.lift (P := Coin) ()

/-- Independent flips denote the product measure. -/
example :
    evalDist (do let x ← flip; let y ← flip; return (x, y)) =
      (uniformOn Set.univ : Measure Bool).prod (uniformOn Set.univ) := by
  rw [evalDist_pair, flip, FreeM.evalDist_lift (P := Coin)]
  rfl

/-! ## Universes -/

section Universes

variable {P : PFunctor.{0, 1}} [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure]

variable [∀ a, DiscreteMeasurableSpace (P.B a)]

example : LawfulEvalDistSemantics (FreeM.{0, 0, 1} P) := inferInstance

example : LawfulEvalDistSemantics (FreeM.{2, 0, 1} P) := inferInstance

example : LosslessEvalDistSemantics (FreeM.{0, 0, 1} P) := inferInstance

example {α : Type 2} (program : FreeM P α) : prFail program = 0 :=
  prFail_eq_zero_of_lossless program

end Universes

/-! ## Missing mass that is not failure -/

section MissingMass

open PolyFunTest.Probability.MeasurabilityBoundary

/-- `reveal` neither fails nor diverges, so its failure probability is zero. Its output measure is
zero, because its continuation is not measurable, so the failure completion puts all its mass on
`none`. -/
example : prFail reveal = 0 ∧ evalDistWithFailure reveal {none} = 1 := by
  have herase : FreeM.denote ((fun _ ↦ PUnit.unit.{1}) <$> reveal) = Measure.dirac PUnit.unit := by
    change FreeM.denote (FreeM.liftBind (P := coarseSpec) () fun _ ↦ pure PUnit.unit) = _
    rw [FreeM.denote_liftBind (P := coarseSpec) _ _ measurable_const.aemeasurable]
    simp only [FreeM.denote_pure, Measure.bind_const,
      (AnswerMeasure.isProbabilityMeasure (P := coarseSpec) ()).measure_univ, one_smul]
  constructor
  · change (FreeM.denote ((fun _ ↦ PUnit.unit.{1}) <$> reveal)).defect = 0
    simp [herase, Measure.defect]
  · rw [evalDistWithFailure_none]
    change 1 - FreeM.denote reveal Set.univ = 1
    simp [denote_reveal]

end MissingMass

end PolyFunTest.Probability.FreeEvalDist

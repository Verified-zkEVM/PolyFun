/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure.Relational
public import PolyFun.PFunctor.Free.Measure.EvalDist
public import PolyFun.PFunctor.Free.Measure.Lintegral
public import PolyFun.PFunctor.Free.Parallel.WP
public import ToCslib.MeasureTheory.Measure.Coupling

/-!
# Couplings from lockstep runs

`PFunctor.FreeM.parallel oa ob` runs two programs in lockstep over the parallel sum `P ∥ Q`. This
file gives the parallel sum answer measures. Left calls draw from `ν`, right calls from `μ`, and
joint calls from joint measures `κ a b` on `P.B a × Q.B b` (`PFunctor.parallelAnswerMeasure`).
When each `κ a b` couples `ν a` and `μ b`, and all answer measures are probability measures, the
measure fold of the lockstep run couples the measure folds of `oa` and `ob`
(`FreeM.isCoupling_measureFold_parallel`). The proof reads the marginal laws of
`PolyFun/PFunctor/Free/Parallel/WP.lean` for the integration spec.

Integrating a postcondition along the lockstep run therefore bounds the supremum over couplings of
the two output measures from below (`FreeM.wpFold_parallel_le_eRelWP`). This reading of a
relational judgment fixes one strategy: lockstep, with joint measures that depend only on the two
operations. A coupling that synchronizes calls differently, or that depends on earlier answers,
is not of this form. The regression tests exhibit two programs whose outputs have a coupling of
mass one on a relation while every lockstep coupling gives at most one half.

All answer types are taken countable with discrete measurable structures, so the measure fold
composes by `Measure.bind` at every call (`FreeM.lintegral_measureFold_eq_wpFold`), and so do the
answers of the joint calls.

## Main definitions

* `PFunctor.parallelAnswerMeasure`: answer measures of `P ∥ Q` from left, right and joint answer
  measures.

## Main statements

* `PFunctor.FreeM.map_fst_measureFold_parallel`, `PFunctor.FreeM.map_snd_measureFold_parallel`:
  the marginals of the measure fold of a lockstep run.
* `PFunctor.FreeM.isCoupling_measureFold_parallel`: that measure fold is a coupling.
* `PFunctor.FreeM.wpFold_parallel_le_eRelWP`: the fold along a lockstep run is a lower bound for
  `ExpectationWP.eRelWP`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe uA₁ uA₂ uB uE uF

namespace PFunctor

variable {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}}
variable [∀ a, MeasurableSpace (P.B a)] [∀ b, MeasurableSpace (Q.B b)]

/-! ## Answers of the parallel sum -/

/-- The measurable structure on the answers of `P ∥ Q`: that of `P` at a left call, that of `Q`
at a right call, and the product structure at a joint call. -/
instance instMeasurableSpaceParallelSumB : ∀ c : (P ∥ Q).A, MeasurableSpace ((P ∥ Q).B c)
  | .left a => inferInstanceAs (MeasurableSpace (P.B a))
  | .right b => inferInstanceAs (MeasurableSpace (Q.B b))
  | .both a b => inferInstanceAs (MeasurableSpace (P.B a × Q.B b))

/-- Countable discrete answers of `P` and `Q` give discrete answers of `P ∥ Q`. -/
instance instDiscreteMeasurableSpaceParallelSumB [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ b, DiscreteMeasurableSpace (Q.B b)] [∀ a, Countable (P.B a)] [∀ b, Countable (Q.B b)] :
    ∀ c : (P ∥ Q).A, DiscreteMeasurableSpace ((P ∥ Q).B c)
  | .left a => inferInstanceAs (DiscreteMeasurableSpace (P.B a))
  | .right b => inferInstanceAs (DiscreteMeasurableSpace (Q.B b))
  | .both a b => inferInstanceAs (DiscreteMeasurableSpace (P.B a × Q.B b))

/-- Answer measures of `P ∥ Q`: a left call draws from `ν`, a right call from `μ`, and a joint call
from the joint measure `κ`. -/
noncomputable def parallelAnswerMeasure (ν : (a : P.A) → Measure (P.B a))
    (μ : (b : Q.A) → Measure (Q.B b)) (κ : (a : P.A) → (b : Q.A) → Measure (P.B a × Q.B b)) :
    (c : (P ∥ Q).A) → Measure ((P ∥ Q).B c)
  | .left a => ν a
  | .right b => μ b
  | .both a b => κ a b

/-- The integration spec of the parallel answer measures is the parallel spec of the two
integration specs, with joint calls integrated against `κ`. -/
theorem OpSpec.lintegral_parallelAnswerMeasure (ν : (a : P.A) → Measure (P.B a))
    (μ : (b : Q.A) → Measure (Q.B b)) (κ : (a : P.A) → (b : Q.A) → Measure (P.B a × Q.B b)) :
    OpSpec.lintegral (parallelAnswerMeasure ν μ κ) =
      (OpSpec.lintegral ν).parallel (OpSpec.lintegral μ) fun a b k => ∫⁻ z, k z ∂κ a b := by
  funext c k
  cases c <;> rfl

namespace FreeM

variable [∀ a, DiscreteMeasurableSpace (P.B a)] [∀ b, DiscreteMeasurableSpace (Q.B b)]
  [∀ a, Countable (P.B a)] [∀ b, Countable (Q.B b)]
variable {E : Type uE} {F : Type uF} [MeasurableSpace E] [MeasurableSpace F]
variable (ν : (a : P.A) → Measure (P.B a)) (μ : (b : Q.A) → Measure (Q.B b))
  (κ : (a : P.A) → (b : Q.A) → Measure (P.B a × Q.B b))

/-! ## Marginals of a lockstep run -/

/-- **First marginal.** If every joint measure has first marginal `ν a` and the right answer
measures are probability measures, then the first marginal of the measure fold of the lockstep
run of `oa` and `ob` is the measure fold of `oa`. -/
theorem map_fst_measureFold_parallel [∀ b, IsProbabilityMeasure (μ b)]
    (hκ : ∀ a b, (κ a b).fst = ν a) (oa : FreeM P E) (ob : FreeM Q F) :
    (measureFold (parallelAnswerMeasure ν μ κ) (parallel oa ob)).map Prod.fst =
      measureFold ν oa := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    measureFold_apply_eq_wpFold _ _ (measurable_fst hs), measureFold_apply_eq_wpFold _ _ hs,
    OpSpec.lintegral_parallelAnswerMeasure]
  have hind : (Prod.fst ⁻¹' s).indicator (1 : E × F → ℝ≥0∞) = fun z => s.indicator 1 z.1 :=
    rfl
  rw [hind]
  refine wpFold_parallel_fst _ _ _ (fun a b k => ?_) (fun b t => ?_) oa ob _
  · change ∫⁻ z, k z.1 ∂κ a b = ∫⁻ u, k u ∂ν a
    rw [← hκ a b, Measure.fst, lintegral_map Measurable.of_discrete measurable_fst]
  · change ∫⁻ _, t ∂μ b = t
    simp

/-- **Second marginal.** If every joint measure has second marginal `μ b` and the left answer
measures are probability measures, then the second marginal of the measure fold of the lockstep
run of `oa` and `ob` is the measure fold of `ob`. -/
theorem map_snd_measureFold_parallel [∀ a, IsProbabilityMeasure (ν a)]
    (hκ : ∀ a b, (κ a b).snd = μ b) (oa : FreeM P E) (ob : FreeM Q F) :
    (measureFold (parallelAnswerMeasure ν μ κ) (parallel oa ob)).map Prod.snd =
      measureFold μ ob := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    measureFold_apply_eq_wpFold _ _ (measurable_snd hs), measureFold_apply_eq_wpFold _ _ hs,
    OpSpec.lintegral_parallelAnswerMeasure]
  have hind : (Prod.snd ⁻¹' s).indicator (1 : E × F → ℝ≥0∞) = fun z => s.indicator 1 z.2 :=
    rfl
  rw [hind]
  refine wpFold_parallel_snd _ _ _ (fun a b k => ?_) (fun a t => ?_) oa ob _
  · change ∫⁻ z, k z.2 ∂κ a b = ∫⁻ u, k u ∂μ b
    rw [← hκ a b, Measure.snd, lintegral_map Measurable.of_discrete measurable_snd]
  · change ∫⁻ _, t ∂ν a = t
    simp

/-- **A lockstep run is a coupling.** If every joint measure couples `ν a` and `μ b`, and all
answer measures are probability measures, then the measure fold of the lockstep run of `oa` and
`ob` couples the measure folds of `oa` and `ob`. -/
theorem isCoupling_measureFold_parallel [∀ a, IsProbabilityMeasure (ν a)]
    [∀ b, IsProbabilityMeasure (μ b)] (hκ : ∀ a b, (κ a b).IsCoupling (ν a) (μ b))
    (oa : FreeM P E) (ob : FreeM Q F) :
    (measureFold (parallelAnswerMeasure ν μ κ) (parallel oa ob)).IsCoupling
      (measureFold ν oa) (measureFold μ ob) :=
  ⟨map_fst_measureFold_parallel ν μ κ (fun a b => (hκ a b).fst_eq) oa ob,
    map_snd_measureFold_parallel ν μ κ (fun a b => (hκ a b).snd_eq) oa ob⟩

/-! ## Lower bounds on the relational expectation -/

/-- **Soundness of lockstep couplings.** Take the answer measures of `PFunctor.AnswerMeasure` on
both sides, and joint measures `κ a b` that couple them. Then for a measurable postcondition, the
fold along the lockstep run of `oa` and `ob` is at most the supremum over couplings of the two
output measures, `ExpectationWP.eRelWP oa ob post`. -/
theorem wpFold_parallel_le_eRelWP [P.AnswerMeasure] [Q.AnswerMeasure]
    (κ : (a : P.A) → (b : Q.A) → Measure (P.B a × Q.B b))
    (hκ : ∀ a b, (κ a b).IsCoupling (AnswerMeasure.toMeasure a) (AnswerMeasure.toMeasure b))
    (oa : FreeM P E) (ob : FreeM Q F) {post : E → F → ℝ≥0∞}
    (hpost : Measurable (Function.uncurry post)) :
    wpFold (OpSpec.lintegral (parallelAnswerMeasure AnswerMeasure.toMeasure
        AnswerMeasure.toMeasure κ)) (parallel oa ob) (fun z => post z.1 z.2) ≤
      ExpectationWP.eRelWP oa ob post := by
  exact (lintegral_measureFold_eq_wpFold _ (parallel oa ob) hpost).symm.le.trans
    (ExpectationWP.le_eRelWP_of_isCoupling oa ob post
      ⟨_, isCoupling_measureFold_parallel _ _ κ hκ oa ob⟩)

end FreeM

end PFunctor

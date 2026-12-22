/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.WP
public import PolyFun.PFunctor.Free.Measure

/-!
# Expectations of free programs through the fold

`PFunctor.OpSpec.lintegral ν` specifies a call at `a` by the integral of its continuation under
the answer measure `ν a`. Its fold, `wpFold (OpSpec.lintegral ν) x post`, is the expectation of
`post` over the results of `x`, taken one call at a time. The fold places no measurable space on
the results and no measurability condition on `post`, and the results may lie in any universe.
This file compares the fold with integration against the output measure `measureFold ν x`
(defined in `PolyFun/PFunctor/Free/Measure.lean`).

At a call, `measureFold` binds the measures of the continuations and gives the zero measure
if that family is not almost everywhere measurable. Discrete answers make every such family
measurable. At a leaf `pure r`, the fold evaluates `post r` directly. The output integral uses
the Dirac measure at `r` and can give a smaller value when `post` distinguishes results that
the measurable sets cannot distinguish.

Over discrete answers, the mass of a measurable event is the fold of its indicator
(`measureFold_apply_eq_wpFold`). For source and target interfaces with discrete answers, pulling the
integration spec back along a free handler integrates against the measure folds of the
implementations (`OpSpec.lintegral_pullback`).

The laws of the integral at one call pass to the fold by fusion (see
`PolyFun/PFunctor/Free/WP.lean`). Over discrete answers the fold is additive
(`wpFold_lintegral_add`) and commutes with scaling by a constant (`wpFold_lintegral_const_mul`). For
all answer measures it is superadditive (`le_wpFold_lintegral_add`) and commutes with scaling by a
finite constant (`wpFold_lintegral_const_mul'`). Under subprobability answers a constant
postcondition folds to at most itself (`wpFold_lintegral_const_le`). Under probability answers it
folds to itself (`wpFold_lintegral_const`), and a constant added to a postcondition passes through
the fold (`wpFold_lintegral_const_add`).

## Main definitions

* `PFunctor.OpSpec.lintegral`: the integration spec of answer measures.

## Main statements

* `PFunctor.FreeM.lintegral_measureFold_le_wpFold`: the integral of any postcondition is at most
  its fold, for all answer measures.
* `PFunctor.FreeM.lintegral_measureFold_eq_wpFold`: over discrete answers, the integral of a
  measurable postcondition equals its fold.
* `PFunctor.FreeM.measureFold_apply_eq_wpFold`: over discrete answers, the mass of a measurable
  event is the fold of its indicator.
* `PFunctor.FreeM.wpFold_lintegral_add`, `PFunctor.FreeM.wpFold_lintegral_const_mul`: over discrete
  answers, the fold is additive and homogeneous in the postcondition.
* `PFunctor.FreeM.le_wpFold_lintegral_add`, `PFunctor.FreeM.wpFold_lintegral_const_mul'`: for all
  answer measures, the fold is superadditive and commutes with scaling by a finite constant.
* `PFunctor.FreeM.wpFold_lintegral_indicator_of_notMem_support`: for all answer measures, a result
  that is not a possible output has probability zero.
* `PFunctor.OpSpec.lintegral_pullback`: pulling the integration spec back along a free handler
  integrates against the measure folds of the implementations when both answer spaces are
  discrete.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe uA uB uA₂ uB₂ v

namespace PFunctor

variable {P : PFunctor.{uA, uB}} [∀ a, MeasurableSpace (P.B a)]

/-! ## The integration spec -/

/-- The integration spec of answer measures `ν`: a call at `a` is specified by the integral of its
continuation under `ν a`. -/
noncomputable def OpSpec.lintegral (ν : (a : P.A) → Measure (P.B a)) : OpSpec P ℝ≥0∞ :=
  fun a k => ∫⁻ b, k b ∂ν a

@[simp]
theorem OpSpec.lintegral_apply (ν : (a : P.A) → Measure (P.B a)) (a : P.A) (k : P.B a → ℝ≥0∞) :
    OpSpec.lintegral ν a k = ∫⁻ b, k b ∂ν a :=
  rfl

/-- The integration spec is monotone in the continuation. -/
theorem OpSpec.lintegral_mono (ν : (a : P.A) → Measure (P.B a)) : (OpSpec.lintegral ν).Monotone :=
  fun _ _ _ hk => MeasureTheory.lintegral_mono hk

namespace FreeM

variable (ν : (a : P.A) → Measure (P.B a)) {α : Type v}

/-! ## Integration against the measure fold -/

/-- The integral of a measurable postcondition is at most its fold. This is the inductive core of
`lintegral_measureFold_le_wpFold`. -/
private theorem lintegral_measureFold_le_wpFold_of_measurable [MeasurableSpace α]
    (x : FreeM P α) {post : α → ℝ≥0∞} (hpost : Measurable post) :
    ∫⁻ r, post r ∂measureFold ν x ≤ wpFold (OpSpec.lintegral ν) x post := by
  induction x with
  | pure x => exact (lintegral_dirac' x hpost).le
  | lift_bind a cont ih =>
      change ∫⁻ r, post r ∂measureFold ν (FreeM.liftBind a cont) ≤
        ∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) post ∂ν a
      by_cases h : AEMeasurable (fun b => measureFold ν (cont b)) (ν a)
      · rw [measureFold_liftBind ν a cont h, Measure.lintegral_bind h hpost.aemeasurable]
        exact lintegral_mono ih
      · rw [measureFold_liftBind_of_not_aemeasurable ν a cont h, lintegral_zero_measure]
        exact zero_le

/-- **The fold bounds the integral.** For all answer measures `ν`, the integral of a
postcondition against the measure fold is at most the fold of the integration spec.

This bound holds for every postcondition. Its lower integral is the supremum of the integrals
of its measurable minorants. Over discrete answers, `lintegral_measureFold_eq_wpFold` gives
equality for a measurable postcondition. -/
theorem lintegral_measureFold_le_wpFold [MeasurableSpace α] (x : FreeM P α) (post : α → ℝ≥0∞) :
    ∫⁻ r, post r ∂measureFold ν x ≤ wpFold (OpSpec.lintegral ν) x post := by
  obtain ⟨g, hg, hgpost, heq⟩ := exists_measurable_le_lintegral_eq (measureFold ν x) post
  rw [heq]
  exact (lintegral_measureFold_le_wpFold_of_measurable ν x hg).trans
    (wpFold_mono (OpSpec.lintegral_mono ν) x hgpost)

/-- **The fold is the integral.** Over discrete answers, the integral of a measurable
postcondition against the measure fold is the fold of the integration spec.

Discrete answers make the continuation family of every call measurable, so the measure fold
composes by `Measure.bind` at every call. Countable answer types with measurable singletons are
discrete (`MeasurableSingletonClass.toDiscreteMeasurableSpace`). Measurability of `post` gives the
Dirac evaluation at a leaf and the tower law of `Measure.bind` at a call. -/
theorem lintegral_measureFold_eq_wpFold [∀ a, DiscreteMeasurableSpace (P.B a)] [MeasurableSpace α]
    (x : FreeM P α) {post : α → ℝ≥0∞} (hpost : Measurable post) :
    ∫⁻ r, post r ∂measureFold ν x = wpFold (OpSpec.lintegral ν) x post := by
  induction x with
  | pure x => exact lintegral_dirac' x hpost
  | lift_bind a cont ih =>
      change ∫⁻ r, post r ∂measureFold ν (FreeM.liftBind a cont) =
        ∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) post ∂ν a
      rw [measureFold_liftBind ν a cont Measurable.of_discrete.aemeasurable,
        Measure.lintegral_bind Measurable.of_discrete.aemeasurable hpost.aemeasurable]
      exact lintegral_congr ih

/-- Over discrete answers, the measure-fold mass of a measurable event is the fold of its
indicator. -/
theorem measureFold_apply_eq_wpFold [∀ a, DiscreteMeasurableSpace (P.B a)] [MeasurableSpace α]
    (x : FreeM P α) {s : Set α} (hs : MeasurableSet s) :
    measureFold ν x s = wpFold (OpSpec.lintegral ν) x (s.indicator 1) := by
  rw [← lintegral_indicator_one hs]
  exact lintegral_measureFold_eq_wpFold ν x (measurable_one.indicator hs)

/-! ## Laws of the fold

Each law of the integral at one call passes to the fold (see `PolyFun/PFunctor/Free/WP.lean`).
The integral is additive and homogeneous on measurable integrands, and discrete answers make every
continuation measurable. For all answer measures the lower integral is superadditive, and it
commutes with scaling by a finite constant. -/

/-- Over discrete answers, the fold of the integration spec is additive in the postcondition. -/
theorem wpFold_lintegral_add [∀ a, DiscreteMeasurableSpace (P.B a)] (x : FreeM P α)
    (f g : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x (fun r => f r + g r) =
      wpFold (OpSpec.lintegral ν) x f + wpFold (OpSpec.lintegral ν) x g :=
  wpFold_add (fun _ _ _ => lintegral_add_left Measurable.of_discrete _) x f g

/-- For all answer measures, the fold of the integration spec is superadditive in the
postcondition, as the lower integral is. `wpFold_lintegral_add` gives equality over discrete
answers. -/
theorem le_wpFold_lintegral_add (x : FreeM P α) (f g : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x f + wpFold (OpSpec.lintegral ν) x g ≤
      wpFold (OpSpec.lintegral ν) x fun r => f r + g r :=
  le_wpFold_add (OpSpec.lintegral_mono ν) (fun _ f g => le_lintegral_add f g) x f g

/-- Over discrete answers, the fold of the integration spec commutes with a finite sum of
postconditions. -/
theorem wpFold_lintegral_finset_sum [∀ a, DiscreteMeasurableSpace (P.B a)] {ι : Type*}
    (s : Finset ι) (x : FreeM P α) (f : ι → α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x (fun r => ∑ i ∈ s, f i r) =
      ∑ i ∈ s, wpFold (OpSpec.lintegral ν) x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact wpFold_const (fun a => by rw [OpSpec.lintegral_apply, lintegral_zero]) x
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [wpFold_lintegral_add, ih]

/-- Over discrete answers, scaling the postcondition by a constant scales the fold of the
integration spec. -/
theorem wpFold_lintegral_const_mul [∀ a, DiscreteMeasurableSpace (P.B a)] (x : FreeM P α)
    (c : ℝ≥0∞) (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x (fun r => c * post r) = c * wpFold (OpSpec.lintegral ν) x post :=
  wpFold_smul (M := ℝ≥0∞) (fun _ _ => lintegral_const_mul c Measurable.of_discrete) x post

/-- For all answer measures, scaling the postcondition by a finite constant scales the fold of the
integration spec. -/
theorem wpFold_lintegral_const_mul' (x : FreeM P α) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x (fun r => c * post r) = c * wpFold (OpSpec.lintegral ν) x post :=
  wpFold_smul (M := ℝ≥0∞) (fun _ k => lintegral_const_mul' c k hc) x post

/-- Under subprobability answers, a constant postcondition folds to at most itself. -/
theorem wpFold_lintegral_const_le [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α)
    (t : ℝ≥0∞) : wpFold (OpSpec.lintegral ν) x (fun _ => t) ≤ t :=
  wpFold_const_le (OpSpec.lintegral_mono ν) (fun a => by
    rw [OpSpec.lintegral_apply, lintegral_const]
    exact mul_le_of_le_one_right' (measure_univ_le (ν a))) x

/-- The zero postcondition folds to zero, for all answer measures. -/
@[simp]
theorem wpFold_lintegral_zero (x : FreeM P α) :
    wpFold (OpSpec.lintegral ν) x (fun _ => 0) = 0 := by
  induction x with
  | pure x => rfl
  | lift_bind a cont ih =>
    change ∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) (fun _ => 0) ∂ν a = 0
    simp [ih]

/-- A result that is not a possible output has probability zero, for all answer measures. The
probability is the fold of the indicator of the result, so the statement needs no measurable
structure on the results. -/
theorem wpFold_lintegral_indicator_of_notMem_support {x : FreeM P α} {r : α}
    (h : r ∉ MonadAttach.support x) :
    wpFold (OpSpec.lintegral ν) x (({r} : Set α).indicator 1) = 0 :=
  (wpFold_congr_of_forall_mem_support _ fun s hs =>
    Set.indicator_of_notMem (fun hr : s = r => h (hr ▸ hs)) _).trans (wpFold_lintegral_zero ν x)

/-- Under probability answers, a constant postcondition folds to itself. -/
theorem wpFold_lintegral_const [∀ a, IsProbabilityMeasure (ν a)] (x : FreeM P α) (t : ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x (fun _ => t) = t :=
  wpFold_const (fun _ => by rw [OpSpec.lintegral_apply, lintegral_const, measure_univ, mul_one]) x

/-- Under probability answers, a constant added to a postcondition passes through the fold. -/
theorem wpFold_lintegral_const_add [∀ a, IsProbabilityMeasure (ν a)] (x : FreeM P α) (t : ℝ≥0∞)
    (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x (fun r => t + post r) =
      t + wpFold (OpSpec.lintegral ν) x post :=
  wpFold_const_add (fun _ _ => by
    rw [OpSpec.lintegral_apply, OpSpec.lintegral_apply, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one]) x post

end FreeM

/-! ## Substitution -/

/-- **Substitution is pullback.** Over discrete answers, the integration spec pulled back along a
free handler is the integration spec of the measures its implementations fold to. Folding the
integration spec over a simulated program therefore integrates against those measures
(`FreeM.wpFold_liftM`). -/
theorem OpSpec.lintegral_pullback [∀ a, DiscreteMeasurableSpace (P.B a)]
    {Q : PFunctor.{uA₂, uB₂}} [∀ b, MeasurableSpace (Q.B b)] [∀ b, DiscreteMeasurableSpace (Q.B b)]
    (ν : (b : Q.A) → Measure (Q.B b)) (handler : (a : P.A) → FreeM Q (P.B a)) :
    (OpSpec.lintegral ν).pullback handler =
      OpSpec.lintegral fun a => FreeM.measureFold ν (handler a) := by
  funext a k
  exact (FreeM.lintegral_measureFold_eq_wpFold ν (handler a) Measurable.of_discrete).symm

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Lintegral
public import PolyFun.PFunctor.Free.WP.Selected
public import ToCslib.Probability.Distributions.SetBernoulli

/-!
# The finder inequality for selected trees

A display `S` over `P` marks directions, and `PFunctor.Display.Selected` is the type of the
selected trees of a program: at each request a configuration, with a subtree below each marked
answer. This module bounds the weight of a postcondition under answer measures `ν` by the
probability that a finder returns a selected tree whose leaves satisfy the postcondition. The
answers are finite.

Four specifications of one request are folded over the program with `PFunctor.FreeM.wpFold`.

* `PFunctor.OpSpec.lintegral ν`: the weight of the postcondition.
* `PFunctor.Display.toOpSpec S`, on `Prop`: a selected tree exists.
* `PFunctor.OpSpec.slack obs`: a request at `a` keeps the factor `1 - obs a` of the least slack
  below it. `PFunctor.FreeM.slack obs t` is its fold with slack one at each output.
* `PFunctor.OpSpec.finder S ν`: the finder runs once below every answer, and these runs are
  independent. If the answers below which a run succeeded contain every marked answer of some
  configuration, the finder draws an answer and succeeds when a run succeeded below it.
  `PFunctor.OpSpec.finder_apply_eq_sum_mul` gives the same probability for the finder that draws
  an answer first, and runs below the other answers only if the run below that answer succeeded.

The family of marks enters through one hypothesis: `obs a` bounds the measure of every set of
answers to `a` that contains no marked set (`PFunctor.Display.ContainsMarked`).

## Main definitions

* `PFunctor.OpSpec.slack`, `PFunctor.FreeM.slack`: the slack of one request and of a program.
* `PFunctor.OpSpec.finder`: the finder at one request.

## Main statements

* `PFunctor.FreeM.finder_bound`: the finder inequality. The weight is at most
  `(1 - slack) + slack * p`, with `p` the probability that the finder succeeds.
* `PFunctor.FreeM.wpFold_finder_eq_zero`: without a selected tree whose leaves have nonzero
  weight, the finder never succeeds.
* `PFunctor.FreeM.wpFold_lintegral_le_one_sub_slack`: without such a selected tree, the weight is
  at most one minus the slack.
* `PFunctor.FreeM.nonempty_selected_of_one_sub_slack_lt`: a program that satisfies a
  postcondition with probability above one minus its slack has a selected tree whose leaves
  satisfy it.
* `PFunctor.OpSpec.finder_single`, `PFunctor.OpSpec.finder_all`: with one mark the finder is the
  integration spec, and with every answer marked it is the product of the runs.
* `PFunctor.FreeM.measure_le_of_not_containsMarked_subsetsOfCard`: for the family of sets of
  `k a` answers, `obs a` is `k a - 1` times a bound on the measure of one answer.

## Implementation notes

The statements are in `ℝ≥0∞`. Its subtraction is truncated, so the finder inequality is stated
with `1 - slack` and `slack` as the two coefficients, and it needs no bound on `obs`.

`PFunctor.OpSpec.finder` sums over the finite sets of answers and takes decidable equality on
answers as an instance argument.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB uC uD v

namespace PFunctor

variable {P : PFunctor.{uA, uB}}

/-! ## The specifications of one request -/

namespace OpSpec

/-- The slack spec: a request at `a` keeps the factor `1 - obs a` of the least slack below
it. -/
@[expose]
noncomputable def slack (obs : P.A → ℝ≥0∞) : OpSpec P ℝ≥0∞ :=
  fun a k => (1 - obs a) * ⨅ b, k b

theorem slack_apply (obs : P.A → ℝ≥0∞) (a : P.A) (k : P.B a → ℝ≥0∞) :
    slack obs a k = (1 - obs a) * ⨅ b, k b :=
  rfl

/-- The slack spec is monotone in the continuation. -/
theorem slack_mono (obs : P.A → ℝ≥0∞) : (slack obs).Monotone :=
  fun _ _ _ hk => mul_le_mul_right (iInf_mono hk) _

variable [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSpace (P.B a)]

/-- The finder spec of a display `S` and answer measures `ν`. With `k b` the probability that the
finder succeeds below the answer `b`, the finder runs once below every answer, and these runs are
independent. If the set `R` of the answers below which a run succeeded contains every marked
answer of some configuration, the finder draws an answer and succeeds when it is in `R`. -/
@[expose]
noncomputable def finder (S : Display.{uA, uB, uC, uD} P) (ν : (a : P.A) → Measure (P.B a)) :
    OpSpec P ℝ≥0∞ :=
  fun a k => ∑ R : Finset (P.B a), (∏ b ∈ R, k b) * (∏ b ∈ Rᶜ, (1 - k b)) *
    {R : Finset (P.B a) | S.ContainsMarked a R}.indicator (fun R => ν a R) R

theorem finder_apply (S : Display.{uA, uB, uC, uD} P) (ν : (a : P.A) → Measure (P.B a))
    (a : P.A) (k : P.B a → ℝ≥0∞) :
    finder S ν a k = ∑ R : Finset (P.B a), (∏ b ∈ R, k b) * (∏ b ∈ Rᶜ, (1 - k b)) *
      {R : Finset (P.B a) | S.ContainsMarked a R}.indicator (fun R => ν a R) R :=
  rfl

variable (S : Display.{uA, uB, uC, uD} P) (ν : (a : P.A) → Measure (P.B a))

/-- The finder that draws an answer first succeeds with the same probability. It draws an answer
`b` and runs below it. If that run succeeds, it runs once below every other answer, and it
succeeds when the answers below which a run succeeded contain every marked answer of some
configuration. -/
theorem finder_apply_eq_sum_mul [∀ a, MeasurableSingletonClass (P.B a)] (a : P.A)
    (k : P.B a → ℝ≥0∞) :
    finder S ν a k = ∑ b, ν a {b} * (k b * ∑ T ∈ (Finset.univ.erase b).powerset,
      (∏ b' ∈ T, k b') * (∏ b' ∈ Finset.univ.erase b \ T, (1 - k b')) *
        {R : Finset (P.B a) | S.ContainsMarked a R}.indicator 1 (insert b T)) := by
  have hterm : ∀ R : Finset (P.B a),
      {R : Finset (P.B a) | S.ContainsMarked a R}.indicator (fun R => ν a R) R =
        ∑ b ∈ R, {R : Finset (P.B a) | S.ContainsMarked a R}.indicator 1 R * ν a {b} := by
    intro R
    rw [← Finset.mul_sum, sum_measure_singleton]
    by_cases hR : R ∈ {R : Finset (P.B a) | S.ContainsMarked a R}
    · rw [Set.indicator_of_mem hR, Set.indicator_of_mem hR, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem hR, zero_mul]
  have hpoint := Finset.sum_powerset_prod_mul_prod_sdiff_mul_sum k (fun b => 1 - k b)
    Finset.univ fun R b => {R : Finset (P.B a) | S.ContainsMarked a R}.indicator 1 R * ν a {b}
  simp only [Finset.powerset_univ, ← Finset.compl_eq_univ_sdiff] at hpoint
  simp only [finder_apply, hterm]
  rw [hpoint]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- Under probability answers, the finder at one request succeeds with probability at most
one. -/
theorem finder_le_one [∀ a, IsProbabilityMeasure (ν a)] (a : P.A) {k : P.B a → ℝ≥0∞}
    (hk : ∀ b, k b ≤ 1) : finder S ν a k ≤ 1 := by
  calc finder S ν a k ≤ ∑ R : Finset (P.B a), (∏ b ∈ R, k b) * ∏ b ∈ Rᶜ, (1 - k b) :=
        Finset.sum_le_sum fun R _ =>
          mul_le_of_le_one_right' ((Set.indicator_le_self _ _ R).trans prob_le_one)
    _ = 1 := ENNReal.sum_prod_mul_prod_compl_one_sub k hk

/-- With one mark, the finder succeeds with the weight of its runs: it is the integration
spec. -/
theorem finder_single [∀ a, MeasurableSingletonClass (P.B a)] (a : P.A) {k : P.B a → ℝ≥0∞}
    (hk : ∀ b, k b ≤ 1) : finder (Display.single P) ν a k = OpSpec.lintegral ν a k := by
  have hterm : ∀ R : Finset (P.B a),
      {R : Finset (P.B a) | (Display.single P).ContainsMarked a R}.indicator
        (fun R => ν a R) R = ∑ b ∈ R, ν a {b} := by
    intro R
    rw [sum_measure_singleton]
    by_cases hR : R ∈ {R : Finset (P.B a) | (Display.single P).ContainsMarked a R}
    · rw [Set.indicator_of_mem hR]
    · rw [Set.indicator_of_notMem hR]
      rw [Set.mem_ofPred_eq, Display.containsMarked_single_iff, Set.not_nonempty_iff_eq_empty] at hR
      rw [hR, measure_empty]
  simp only [finder_apply, hterm]
  rw [ENNReal.sum_prod_mul_prod_compl_one_sub_mul_sum k hk, OpSpec.lintegral_apply,
    lintegral_fintype]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- With every answer marked, the finder succeeds when the runs below all the answers succeed. -/
theorem finder_all [∀ a, IsProbabilityMeasure (ν a)] (a : P.A) (k : P.B a → ℝ≥0∞) :
    finder (Display.all P) ν a k = ∏ b, k b := by
  rw [finder_apply, Finset.sum_eq_single Finset.univ]
  · rw [Set.indicator_of_mem
      (show Finset.univ ∈ {R : Finset (P.B a) | (Display.all P).ContainsMarked a R} from
        (Display.containsMarked_all_iff a _).2 Finset.coe_univ),
      Finset.compl_univ, Finset.prod_empty, mul_one, Finset.coe_univ, measure_univ, mul_one]
  · intro R _ hR
    rw [Set.indicator_of_notMem, mul_zero]
    rw [Set.mem_ofPred_eq, Display.containsMarked_all_iff, Finset.coe_eq_univ]
    exact hR
  · exact fun h => absurd (Finset.mem_univ _) h

end OpSpec

namespace FreeM

variable {α : Type v}

/-! ## The slack of a program -/

/-- The slack of a program: the fold of `PFunctor.OpSpec.slack obs` with slack one at each
output. On a program that asks the same requests on every path it is the product of the factors
`1 - obs a`. -/
@[expose]
noncomputable def slack (obs : P.A → ℝ≥0∞) (t : FreeM P α) : ℝ≥0∞ :=
  t.wpFold (OpSpec.slack obs) fun _ => 1

theorem slack_eq_wpFold (obs : P.A → ℝ≥0∞) (t : FreeM P α) :
    slack obs t = t.wpFold (OpSpec.slack obs) fun _ => 1 :=
  rfl

@[simp]
theorem slack_pure (obs : P.A → ℝ≥0∞) (x : α) : slack obs (pure x : FreeM P α) = 1 :=
  rfl

theorem slack_liftBind (obs : P.A → ℝ≥0∞) (a : P.A) (r : P.B a → FreeM P α) :
    slack obs (FreeM.liftBind a r) = (1 - obs a) * ⨅ b, slack obs (r b) :=
  rfl

/-- The slack of a program does not depend on its outputs. -/
@[simp]
theorem slack_map {β : Type v} (obs : P.A → ℝ≥0∞) (f : α → β) (t : FreeM P α) :
    slack obs (f <$> t) = slack obs t :=
  wpFold_map _ f t _

/-- A request whose continuations all have the same slack multiplies it by its factor. -/
theorem slack_liftBind_of_forall_eq [∀ a, Nonempty (P.B a)] (obs : P.A → ℝ≥0∞) (a : P.A)
    {r : P.B a → FreeM P α} {c : ℝ≥0∞} (h : ∀ b, slack obs (r b) = c) :
    slack obs (FreeM.liftBind a r) = (1 - obs a) * c := by
  rw [slack_liftBind]
  simp only [h, ciInf_const]

/-- With no obstruction the slack is one. -/
@[simp]
theorem slack_zero [∀ a, Nonempty (P.B a)] : (t : FreeM P α) → slack (fun _ => 0) t = 1
  | .pure _ => rfl
  | .liftBind a r => by
    rw [slack_liftBind_of_forall_eq (fun _ => 0) a fun b => slack_zero (r b), tsub_zero, one_mul]

theorem slack_le_one [∀ a, Nonempty (P.B a)] (obs : P.A → ℝ≥0∞) :
    (t : FreeM P α) → slack obs t ≤ 1
  | .pure _ => le_rfl
  | .liftBind a r => by
    rw [slack_liftBind]
    exact mul_le_one' tsub_le_self
      (iInf_le_of_le (Classical.arbitrary (P.B a)) (slack_le_one obs (r _)))

/-! ## The finder inequality -/

/-- The finder inequality at one request, in the form the induction uses. The answers have
weights `w` with total one. Below the answer `b` the weight is `v b`, the slack is `s b` and the
finder succeeds with probability `f b`. -/
private theorem sum_mul_le_of_forall_le {B : Type*} [Fintype B] (w v s f : B → ℝ≥0∞)
    (hw : ∑ b, w b = 1) (hs : ∀ b, s b ≤ 1) (hf : ∀ b, f b ≤ 1)
    (hv : ∀ b, v b ≤ (1 - s b) + s b * f b) {o F : ℝ≥0∞}
    (hF : ∑ b, w b * f b ≤ o + (1 - o) * F) :
    ∑ b, w b * v b ≤ (1 - (1 - o) * ⨅ b, s b) + (1 - o) * (⨅ b, s b) * F := by
  have hB : Nonempty B := by
    by_contra hB
    rw [not_nonempty_iff] at hB
    simp at hw
  set m : ℝ≥0∞ := ⨅ b, s b with hm_def
  have hm : ∀ b, m ≤ s b := fun b => iInf_le s b
  have hm1 : m ≤ 1 := (hm (Classical.arbitrary B)).trans (hs _)
  rcases le_total o 1 with ho | ho
  · -- Below each answer, the least slack.
    have hsub : ∀ b, v b ≤ (1 - m) + m * f b := fun b =>
      calc v b ≤ (1 - s b) + s b * f b := hv b
        _ = (1 - s b) + (m + (s b - m)) * f b := by rw [add_tsub_cancel_of_le (hm b)]
        _ = (1 - s b) + (s b - m) * f b + m * f b := by ring
        _ ≤ (1 - s b) + (s b - m) + m * f b := by
            gcongr
            exact mul_le_of_le_one_right' (hf b)
        _ = (1 - m) + m * f b := by rw [tsub_add_tsub_cancel (hs b) (hm b)]
    have hcoef : (1 - m) + m * o = 1 - (1 - o) * m := by
      refine ENNReal.eq_sub_of_add_eq ?_ ?_
      · exact ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
          (ne_top_of_le_ne_top ENNReal.one_ne_top hm1)
      · calc (1 - m) + m * o + (1 - o) * m = (1 - m) + m * (o + (1 - o)) := by ring
          _ = 1 := by rw [add_tsub_cancel_of_le ho, mul_one, tsub_add_cancel_of_le hm1]
    calc ∑ b, w b * v b ≤ ∑ b, w b * ((1 - m) + m * f b) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_right (hsub b) _
      _ = (∑ b, w b) * (1 - m) + m * ∑ b, w b * f b := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ (1 - m) + m * (o + (1 - o) * F) := by
          rw [hw, one_mul]
          gcongr
      _ = ((1 - m) + m * o) + (1 - o) * m * F := by ring
      _ = (1 - (1 - o) * m) + (1 - o) * m * F := by rw [hcoef]
  · -- The factor of the request is zero, and the weight is at most one.
    have hv1 : ∀ b, v b ≤ 1 := fun b =>
      calc v b ≤ (1 - s b) + s b * f b := hv b
        _ ≤ (1 - s b) + s b := by
            gcongr
            exact mul_le_of_le_one_right' (hf b)
        _ = 1 := tsub_add_cancel_of_le (hs b)
    rw [tsub_eq_zero_of_le ho, zero_mul, zero_mul, tsub_zero, add_zero]
    calc ∑ b, w b * v b ≤ ∑ b, w b := Finset.sum_le_sum fun b _ => mul_le_of_le_one_right' (hv1 b)
      _ = 1 := hw

section Finder

variable [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSpace (P.B a)]
  (S : Display.{uA, uB, uC, uD} P) (ν : (a : P.A) → Measure (P.B a))

/-- Under probability answers, the finder succeeds with probability at most one. -/
theorem wpFold_finder_le_one [∀ a, IsProbabilityMeasure (ν a)] {f : α → ℝ≥0∞}
    (hf : ∀ x, f x ≤ 1) : (t : FreeM P α) → t.wpFold (OpSpec.finder S ν) f ≤ 1
  | .pure x => hf x
  | .liftBind a r => OpSpec.finder_le_one S ν a fun b => wpFold_finder_le_one hf (r b)

/-- Without a selected tree whose leaves have nonzero weight, the finder never succeeds. -/
theorem wpFold_finder_eq_zero {f : α → ℝ≥0∞} :
    (t : FreeM P α) → ¬ t.wpFold S.toOpSpec (fun x => f x ≠ 0) →
      t.wpFold (OpSpec.finder S ν) f = 0
  | .pure _, h => not_not.1 h
  | .liftBind a r, h => by
    rw [wpFold_liftBind, OpSpec.finder_apply]
    refine Finset.sum_eq_zero fun R _ => ?_
    by_cases hR : R ∈ {R : Finset (P.B a) | S.ContainsMarked a R}
    · obtain ⟨c, hc⟩ := hR
      -- Some marked answer has no selected tree below it.
      have hex : ∃ b, Nonempty (S.direction a c b) ∧
          ¬ (r b).wpFold S.toOpSpec (fun x => f x ≠ 0) := by
        by_contra hne
        push Not at hne
        exact h ⟨c, hne⟩
      obtain ⟨b, hb, hno⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_coe.1 (hc b hb)) (wpFold_finder_eq_zero (r b) hno),
        zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hR, mul_zero]

/-- **The finder inequality.** `obs a` bounds the measure of every set of answers to `a` that
contains no marked set. The weight of a postcondition with values at most one is at most
`(1 - slack) + slack * p`, where `p` is the probability that the finder returns a selected tree
whose leaves satisfy the postcondition. -/
theorem finder_bound [∀ a, MeasurableSingletonClass (P.B a)] [∀ a, IsProbabilityMeasure (ν a)]
    {obs : P.A → ℝ≥0∞}
    (hobs : ∀ a (G : Set (P.B a)), ¬ S.ContainsMarked a G → ν a G ≤ obs a)
    {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    (t : FreeM P α) → t.wpFold (OpSpec.lintegral ν) f ≤
      (1 - slack obs t) + slack obs t * t.wpFold (OpSpec.finder S ν) f
  | .pure x => by simp [wpFold_pure]
  | .liftBind a r => by
    have : ∀ a, Nonempty (P.B a) := fun a => (ν a).nonempty_of_neZero
    have hsum : ∀ R : Finset (P.B a), ∑ b ∈ R, ν a {b} = ν a R := fun R =>
      sum_measure_singleton
    have hw : ∑ b, ν a {b} = 1 := by rw [hsum, Finset.coe_univ, measure_univ]
    -- The request itself.
    have hone := ENNReal.sum_mul_le_add_mul_sum_indicator (fun b => ν a {b})
      (fun b => (r b).wpFold (OpSpec.finder S ν) f) hw.le
      (fun b => wpFold_finder_le_one S ν hf (r b))
      {R : Finset (P.B a) | S.ContainsMarked a R} (obs := obs a)
      fun R hR => (hsum R).trans_le (hobs a R hR)
    simp only [hsum] at hone
    have hnode := sum_mul_le_of_forall_le (fun b => ν a {b})
      (fun b => (r b).wpFold (OpSpec.lintegral ν) f) (fun b => slack obs (r b))
      (fun b => (r b).wpFold (OpSpec.finder S ν) f) hw (fun b => slack_le_one obs (r b))
      (fun b => wpFold_finder_le_one S ν hf (r b)) (fun b => finder_bound hobs hf (r b)) hone
    rw [wpFold_liftBind, OpSpec.lintegral_apply, lintegral_fintype, slack_liftBind,
      wpFold_liftBind, OpSpec.finder_apply]
    simpa only [mul_comm] using hnode

end Finder

/-! ## The threshold -/

section Threshold

variable [∀ a, Finite (P.B a)] [∀ a, MeasurableSpace (P.B a)]
  [∀ a, MeasurableSingletonClass (P.B a)] (S : Display.{uA, uB, uC, uD} P)
  (ν : (a : P.A) → Measure (P.B a)) {obs : P.A → ℝ≥0∞}

/-- **The threshold.** Without a selected tree whose leaves have nonzero weight, the weight of a
postcondition with values at most one is at most one minus the slack. -/
theorem wpFold_lintegral_le_one_sub_slack [∀ a, IsProbabilityMeasure (ν a)]
    (hobs : ∀ a (G : Set (P.B a)), ¬ S.ContainsMarked a G → ν a G ≤ obs a)
    {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (t : FreeM P α)
    (h : ¬ t.wpFold S.toOpSpec fun x => f x ≠ 0) :
    t.wpFold (OpSpec.lintegral ν) f ≤ 1 - slack obs t := by
  classical
  have : ∀ a, Fintype (P.B a) := fun a => Fintype.ofFinite _
  have hbound := finder_bound S ν hobs hf t
  rwa [wpFold_finder_eq_zero S ν t h, mul_zero, add_zero] at hbound

/-- A postcondition whose weight is above one minus the slack holds in the game reading, at the
outputs of nonzero weight. -/
theorem wpFold_toOpSpec_ne_zero_of_one_sub_slack_lt [∀ a, IsProbabilityMeasure (ν a)]
    (hobs : ∀ a (G : Set (P.B a)), ¬ S.ContainsMarked a G → ν a G ≤ obs a)
    {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (t : FreeM P α)
    (h : 1 - slack obs t < t.wpFold (OpSpec.lintegral ν) f) :
    t.wpFold S.toOpSpec fun x => f x ≠ 0 := by
  by_contra hno
  exact not_le_of_gt h (wpFold_lintegral_le_one_sub_slack S ν hobs hf t hno)

/-- A program that satisfies a postcondition with probability above one minus its slack
satisfies it in the game reading. -/
theorem wpFold_toOpSpec_of_one_sub_slack_lt [∀ a, IsProbabilityMeasure (ν a)]
    (hobs : ∀ a (G : Set (P.B a)), ¬ S.ContainsMarked a G → ν a G ≤ obs a)
    (post : α → Prop) [DecidablePred post] (t : FreeM P α)
    (h : 1 - slack obs t < t.wpFold (OpSpec.lintegral ν) fun x => if post x then 1 else 0) :
    t.wpFold S.toOpSpec post := by
  have hgame := wpFold_toOpSpec_ne_zero_of_one_sub_slack_lt S ν hobs
    (f := fun x => if post x then 1 else 0) (fun x => by split <;> simp) t h
  have hpost : (fun x => (if post x then (1 : ℝ≥0∞) else 0) ≠ 0) = post :=
    funext fun x => by by_cases hx : post x <;> simp [hx]
  rwa [hpost] at hgame

/-- **The existence threshold.** A program that satisfies a postcondition with probability above
one minus its slack has a selected tree whose leaves satisfy the postcondition. -/
theorem nonempty_selected_of_one_sub_slack_lt [∀ a, IsProbabilityMeasure (ν a)]
    (hobs : ∀ a (G : Set (P.B a)), ¬ S.ContainsMarked a G → ν a G ≤ obs a)
    (post : α → Prop) [DecidablePred post] (t : FreeM P α)
    (h : 1 - slack obs t < t.wpFold (OpSpec.lintegral ν) fun x => if post x then 1 else 0) :
    Nonempty (Display.Selected S (fun x => PLift (post x)) t) :=
  (wpFold_toOpSpec_iff S post t).1 (wpFold_toOpSpec_of_one_sub_slack_lt S ν hobs post t h)

/-- For the family of sets of `k a` answers, a set that contains no marked set has fewer than
`k a` answers. If each answer to `a` has measure at most `c`, the set has measure at most
`(k a - 1) * c`. -/
theorem measure_le_of_not_containsMarked_subsetsOfCard (k : P.A → ℕ) (a : P.A) {c : ℝ≥0∞}
    (hc : ∀ b, ν a {b} ≤ c) (G : Set (P.B a))
    (hG : ¬ (Display.subsetsOfCard k).ContainsMarked a G) :
    ν a G ≤ (k a - 1 : ℕ) * c := by
  have hfin : G.Finite := Set.toFinite G
  have hcard : hfin.toFinset.card ≤ k a - 1 := by
    by_contra hlt
    obtain ⟨s, hsG, hs⟩ := Finset.exists_subset_card_eq (show k a ≤ hfin.toFinset.card by omega)
    exact hG ((Display.containsMarked_subsetsOfCard_iff k a G).2
      ⟨s, hs, fun b hb => hfin.mem_toFinset.1 (hsG hb)⟩)
  calc ν a G = ν a (hfin.toFinset : Set (P.B a)) := by rw [hfin.coe_toFinset]
    _ = ∑ b ∈ hfin.toFinset, ν a {b} := sum_measure_singleton.symm
    _ ≤ ∑ _b ∈ hfin.toFinset, c := Finset.sum_le_sum fun b _ => hc b
    _ = hfin.toFinset.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k a - 1 : ℕ) * c := by gcongr

end Threshold

end FreeM

end PFunctor

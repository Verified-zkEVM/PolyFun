/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Sum
public import PolyFun.PFunctor.Free.Measure.Context
public import PolyFun.PFunctor.Free.Measure.ExpectedCharge
public import PolyFun.PFunctor.Bound
public import ToCslib.Algebra.BigOperators.Intervals

/-!
# Expected sums over the positions of a run

Under answer measures `ν`, the sum `PFunctor.FreeM.cursorSum (OpSpec.lintegral ν) x c` of a charge
`c` over the cursors of a program is the expected sum of the charges at the cursors that a run
passes. This file states that reading and the bounds that follow from it.

## Main statements

* `PFunctor.FreeM.cursorSum_lintegral_eq_tsum`: over countable answers, the expected sum is the
  sum over all cursors of the reach of the cursor times its charge.
* `PFunctor.FreeM.cursorSum_lintegral_headCharge`: a charge for each request sums to the fold of
  `OpSpec.expectedCharge`.
* `PFunctor.FreeM.cursorSum_lintegral_le_sum_range`: if the charge at a request after `i` answers
  is at most `f i`, and leaves are free, a program with at most `q` requests on every run has
  expected sum at most `∑ i < q, f i`.
* `PFunctor.FreeM.wpFold_lintegral_takeUntil_le_sum_range`: a union bound along the run. If
  after `i` answers the next answer leads to a cursor where `bad` holds with probability at most
  `f i`, the run meets such a cursor with probability at most `∑ i < q, f i`.
  `PFunctor.FreeM.wpFold_lintegral_withPath_le_sum_range` states it for the end of a run.
* `PFunctor.FreeM.wpFold_lintegral_takeUntil_le_choose_two_mul`: the union bound when each
  earlier answer makes the next one bad with probability at most `p`, with sum `q.choose 2 * p`.
* `PFunctor.FreeM.wpFold_lintegral_le_add_expectedCharge` and
  `PFunctor.FreeM.wpFold_lintegral_le_add_mul`: two families of answer measures. If the integrals
  of functions bounded by one differ by at most `ε a` at each request `a`, the values of a program
  differ by at most the expected sum of `ε` along the run, and by at most `q * ε` for a constant
  `ε`.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v

namespace PFunctor

variable {P : PFunctor.{uA, uB}} [∀ a, MeasurableSpace (P.B a)]

/-- Over discrete answers, the integration specification is additive. -/
theorem OpSpec.lintegral_additive [∀ a, DiscreteMeasurableSpace (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) : (OpSpec.lintegral ν).Additive :=
  fun _ _ _ => lintegral_add_left Measurable.of_discrete _

namespace FreeM

variable (ν : (a : P.A) → Measure (P.B a)) {α : Type v}

/-! ## Readings of the expected sum -/

/-- A charge for each request sums to the expected charge of the program. -/
theorem cursorSum_lintegral_headCharge (c : P.A → ℝ≥0∞) :
    (x : FreeM P α) →
    cursorSum (OpSpec.lintegral ν) x (fun cursor => headCharge c cursor.residual) =
      wpFold (OpSpec.expectedCharge ν c) x fun _ => 0
  | .pure _ => rfl
  | .liftBind a next => by
    rw [cursorSum_liftBind, wpFold_liftBind]
    exact congrArg (fun k : P.B a → ℝ≥0∞ => c a + ∫⁻ b, k b ∂ν a)
      (funext fun b => cursorSum_lintegral_headCharge c (next b))

/-- A sum over an option type is the term at `none` plus the sum over `some`. -/
private theorem tsum_option_eq_add {β : Type*} (f : Option β → ℝ≥0∞) :
    ∑' o, f o = f none + ∑' b, f (some b) := by
  classical
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  rw [← (Option.some_injective β).tsum_eq]
  · simp
  · intro o ho
    cases o with
    | none => simp at ho
    | some b => exact ⟨b, rfl⟩

/-- Over countable answers, the expected sum of a charge is the sum over all cursors of the reach
of the cursor times its charge. -/
theorem cursorSum_lintegral_eq_tsum [∀ a, Countable (P.B a)]
    [∀ a, MeasurableSingletonClass (P.B a)] :
    (x : FreeM P α) → (c : Cursor x → ℝ≥0∞) →
    cursorSum (OpSpec.lintegral ν) x c =
      ∑' cursor : Cursor x, Context.reach ν cursor.spine.toContext * c cursor
  | .pure x, c => by
    change c (Cursor.root _) = _
    rw [← (Cursor.pureEquiv x).symm.tsum_eq, tsum_fintype]
    change _ = ∑ _u : PUnit.{1}, Context.reach ν ([] : Context P α) * c (Cursor.root _)
    simp
  | .liftBind a next, c => by
    rw [cursorSum_liftBind, ← (Cursor.liftBindEquiv a next).symm.tsum_eq, tsum_option_eq_add]
    change c (Cursor.root _) + ∫⁻ b, _ ∂ν a =
      Context.reach ν ([] : Context P α) * c (Cursor.root _) +
        ∑' p : (Σ b, Cursor (next b)),
          Context.reach ν (Cursor.Spine.down p.1 p.2.spine).toContext * c (Cursor.down p.1 p.2)
    rw [Context.reach_nil, one_mul, tsum_sigma', lintegral_countable']
    congr 1
    refine tsum_congr fun b => ?_
    rw [cursorSum_lintegral_eq_tsum (next b), mul_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun cursor => ?_
    rw [Cursor.Spine.toContext_down, Context.reach_cons, mul_assoc]
    rfl

/-! ## Bounds for programs with a bounded number of requests -/

/-- If the charge at a request reached after `i` answers is at most `f i`, and the charge at a
leaf is zero, then the expected sum over a program with at most `q` requests on every run is at
most `∑ i < q, f i`. -/
theorem cursorSum_lintegral_le_sum_range [∀ a, IsSubprobabilityMeasure (ν a)] :
    (x : FreeM P α) → (c : Cursor x → ℝ≥0∞) → (f : ℕ → ℝ≥0∞) → (q : ℕ) →
    IsTotalRollBound x q →
    (∀ cursor : Cursor x, c cursor ≤ headCharge (fun _ => f cursor.length) cursor.residual) →
    cursorSum (OpSpec.lintegral ν) x c ≤ ∑ i ∈ Finset.range q, f i
  | .pure _, _, _, _, _, h => (h _).trans zero_le
  | .liftBind a next, c, f, q, hq, h => by
    obtain ⟨hpos, hnext⟩ := (isTotalRollBound_liftBind_iff a next q).1 hq
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [cursorSum_liftBind, Finset.sum_range_succ', add_comm]
    refine add_le_add ?_ (h (Cursor.root _))
    calc ∫⁻ b, cursorSum (OpSpec.lintegral ν) (next b) (fun cursor => c (Cursor.down b cursor)) ∂ν a
        ≤ ∫⁻ _, ∑ i ∈ Finset.range q, f (i + 1) ∂ν a :=
          lintegral_mono fun b =>
            cursorSum_lintegral_le_sum_range (next b) _ (fun i => f (i + 1)) q (hnext b)
              fun cursor => h (Cursor.down b cursor)
      _ ≤ ∑ i ∈ Finset.range q, f (i + 1) := by
          rw [lintegral_const]
          exact mul_le_of_le_one_right' (measure_univ_le (ν a))

/-- A union bound along the run. Suppose `bad` fails at the root, and at every request reached
after `i` answers where `bad` fails, the next answer leads to a cursor where `bad` holds with
probability at most `f i`. Then a program with at most `q` requests on every run meets a cursor
where `bad` holds with probability at most `∑ i < q, f i`. -/
theorem wpFold_lintegral_takeUntil_le_sum_range [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] :
    (x : FreeM P α) → (bad : Cursor x → Bool) → (f : ℕ → ℝ≥0∞) → (q : ℕ) →
    IsTotalRollBound x q → bad (Cursor.root x) = false →
    (∀ (a : P.A) (next : P.B a → FreeM P α) (spine : Cursor.Spine x (FreeM.liftBind a next)),
      bad ⟨_, spine⟩ = false →
      ∫⁻ b, (if bad (spine.snoc b) then 1 else 0) ∂ν a ≤ f spine.length) →
    wpFold (OpSpec.lintegral ν) (takeUntil x bad) (fun cursor => if bad cursor then 1 else 0) ≤
      ∑ i ∈ Finset.range q, f i
  | .pure _, bad, _, _, _, hroot, _ => by
    change (if bad (Cursor.root _) then (1 : ℝ≥0∞) else 0) ≤ _
    rw [hroot]
    exact zero_le
  | .liftBind a next, bad, f, q, hq, hroot, hstep => by
    obtain ⟨hpos, hnext⟩ := (isTotalRollBound_liftBind_iff a next q).1 hq
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [takeUntil_liftBind_of_not_stop hroot, wpFold_liftBind, Finset.sum_range_succ',
      OpSpec.lintegral_apply]
    calc ∫⁻ b, wpFold (OpSpec.lintegral ν)
            (FreeM.map (Cursor.down b) (takeUntil (next b) fun c => bad (Cursor.down b c)))
            (fun cursor => if bad cursor then 1 else 0) ∂ν a
        ≤ ∫⁻ b, ((if bad (Cursor.down b (Cursor.root (next b))) then 1 else 0) +
            ∑ i ∈ Finset.range q, f (i + 1)) ∂ν a := by
          refine lintegral_mono fun b => ?_
          rw [wpFold_map']
          cases hb : bad (Cursor.down b (Cursor.root (next b)))
          · exact (wpFold_lintegral_takeUntil_le_sum_range (next b) _ (fun i => f (i + 1)) q
              (hnext b) hb fun a' next' spine => hstep a' next' (Cursor.Spine.down b spine)).trans
              le_add_self
          · rw [takeUntil_of_stop_root (next b) hb]
            change (if bad (Cursor.down b (Cursor.root (next b))) then (1 : ℝ≥0∞) else 0) ≤ _
            rw [hb]
            exact le_self_add
      _ = ∫⁻ b, (if bad (Cursor.down b (Cursor.root (next b))) then 1 else 0) ∂ν a +
            ∫⁻ _, ∑ i ∈ Finset.range q, f (i + 1) ∂ν a :=
          lintegral_add_left Measurable.of_discrete _
      _ ≤ f 0 + ∑ i ∈ Finset.range q, f (i + 1) := by
          refine add_le_add (hstep a next (Cursor.Spine.root _) hroot) ?_
          rw [lintegral_const]
          exact mul_le_of_le_one_right' (measure_univ_le (ν a))
      _ = _ := add_comm _ _

/-- A union bound over the complete runs of a program. Under the hypotheses of
`wpFold_lintegral_takeUntil_le_sum_range`, the cursor at the end of a run satisfies `bad` with
probability at most `∑ i < q, f i`. -/
theorem wpFold_lintegral_withPath_le_sum_range [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α) (bad : Cursor x → Bool)
    (f : ℕ → ℝ≥0∞) {q : ℕ} (hq : IsTotalRollBound x q) (hroot : bad (Cursor.root x) = false)
    (hstep : ∀ (a : P.A) (next : P.B a → FreeM P α)
      (spine : Cursor.Spine x (FreeM.liftBind a next)), bad ⟨_, spine⟩ = false →
      ∫⁻ b, (if bad (spine.snoc b) then 1 else 0) ∂ν a ≤ f spine.length) :
    wpFold (OpSpec.lintegral ν) (withPath x)
        (fun path => if bad (Cursor.ofPath x path) then 1 else 0) ≤
      ∑ i ∈ Finset.range q, f i := by
  refine le_trans ?_ (wpFold_lintegral_takeUntil_le_sum_range ν x bad f q hq hroot hstep)
  calc wpFold (OpSpec.lintegral ν) (withPath x)
          (fun path => if bad (Cursor.ofPath x path) then 1 else 0)
      ≤ wpFold (OpSpec.lintegral ν) (withPath x)
          (fun path => if bad (Path.cut x bad path).1 then 1 else 0) := by
        refine wpFold_mono (OpSpec.lintegral_mono ν) _ fun path => ?_
        by_cases h : bad (Cursor.ofPath x path) = true
        · rw [ite_eq_left h, ite_eq_left (Path.stop_cut_of_stop_ofPath x bad path h)]
        · rw [ite_eq_right h]
          exact zero_le
    _ = wpFold (OpSpec.lintegral ν) (takeUntil x bad) fun cursor =>
          wpFold (OpSpec.lintegral ν) (withPath cursor.residual) fun _ =>
            if bad cursor then 1 else 0 :=
        wpFold_withPath_cut (OpSpec.lintegral ν) x bad fun pointed =>
          if bad pointed.1 then 1 else 0
    _ ≤ _ := wpFold_mono (OpSpec.lintegral_mono ν) _ fun cursor =>
        wpFold_lintegral_const_le ν _ _

/-- The union bound when each earlier answer makes the next answer bad with probability at most
`p`: if after `i` answers the next answer leads to a cursor where `bad` holds with probability at
most `i * p`, a program with at most `q` requests on every run meets such a cursor with
probability at most `q.choose 2 * p`. -/
theorem wpFold_lintegral_takeUntil_le_choose_two_mul [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α) (bad : Cursor x → Bool) (p : ℝ≥0∞)
    (q : ℕ) (hq : IsTotalRollBound x q) (hroot : bad (Cursor.root x) = false)
    (hstep : ∀ (a : P.A) (next : P.B a → FreeM P α)
      (spine : Cursor.Spine x (FreeM.liftBind a next)), bad ⟨_, spine⟩ = false →
      ∫⁻ b, (if bad (spine.snoc b) then 1 else 0) ∂ν a ≤ spine.length * p) :
    wpFold (OpSpec.lintegral ν) (takeUntil x bad) (fun cursor => if bad cursor then 1 else 0) ≤
      q.choose 2 * p := by
  refine (wpFold_lintegral_takeUntil_le_sum_range ν x bad (fun i => i * p) q hq hroot
    hstep).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_range_natCast_eq_choose_two]

/-! ## Two families of answer measures -/

/-- Two families of answer measures differ by a sum over cursors. At each cursor the run so far
is integrated against `ν₀` and the rest against `ν₁`; on the left the answer at the cursor is
drawn from `ν₀`, and on the right from `ν₁`. -/
theorem wpFold_lintegral_add_cursorSum_stepThen [∀ a, DiscreteMeasurableSpace (P.B a)]
    (ν₀ ν₁ : (a : P.A) → Measure (P.B a)) (x : FreeM P α) (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν₁) x post +
        cursorSum (OpSpec.lintegral ν₀) x (fun cursor =>
          stepThen (OpSpec.lintegral ν₀) (OpSpec.lintegral ν₁) post cursor.residual) =
      wpFold (OpSpec.lintegral ν₀) x post +
        cursorSum (OpSpec.lintegral ν₀) x (fun cursor =>
          stepThen (OpSpec.lintegral ν₁) (OpSpec.lintegral ν₁) post cursor.residual) :=
  wpFold_add_cursorSum_stepThen (OpSpec.lintegral_additive ν₀) (OpSpec.lintegral ν₁) post x

/-- If at each request `a` the integrals of functions bounded by one under `ν₁ a` exceed those
under `ν₀ a` by at most `ε a`, then the value of a program under `ν₁` exceeds its value under
`ν₀` by at most the expected sum of `ε` along the run under `ν₀`. -/
theorem wpFold_lintegral_le_add_expectedCharge [∀ a, DiscreteMeasurableSpace (P.B a)]
    (ν₀ ν₁ : (a : P.A) → Measure (P.B a)) [∀ a, IsSubprobabilityMeasure (ν₁ a)]
    (ε : P.A → ℝ≥0∞)
    (hε : ∀ (a : P.A) (k : P.B a → ℝ≥0∞), (∀ b, k b ≤ 1) →
      ∫⁻ b, k b ∂ν₁ a ≤ ∫⁻ b, k b ∂ν₀ a + ε a)
    (x : FreeM P α) {post : α → ℝ≥0∞} (hpost : ∀ r, post r ≤ 1) :
    wpFold (OpSpec.lintegral ν₁) x post ≤
      wpFold (OpSpec.lintegral ν₀) x post + wpFold (OpSpec.expectedCharge ν₀ ε) x fun _ => 0 := by
  rw [← cursorSum_lintegral_headCharge]
  refine wpFold_le_wpFold_add_cursorSum (OpSpec.lintegral_mono ν₀) (OpSpec.lintegral_additive ν₀)
    (OpSpec.lintegral ν₁) post x _ fun cursor => ?_
  obtain ⟨residual, spine⟩ := cursor
  match residual, spine with
  | .pure _, _ => exact le_self_add
  | .liftBind a next, _ =>
    exact hε a _ fun b => (wpFold_mono (OpSpec.lintegral_mono ν₁) (next b) hpost).trans
      (wpFold_lintegral_const_le ν₁ (next b) 1)

/-- If at each request the integrals of functions bounded by one under `ν₁` exceed those under
`ν₀` by at most `ε`, then over a program with at most `q` requests on every run the value under
`ν₁` exceeds the value under `ν₀` by at most `q * ε`. -/
theorem wpFold_lintegral_le_add_mul [∀ a, DiscreteMeasurableSpace (P.B a)]
    (ν₀ ν₁ : (a : P.A) → Measure (P.B a)) [∀ a, IsSubprobabilityMeasure (ν₀ a)]
    [∀ a, IsSubprobabilityMeasure (ν₁ a)] (ε : ℝ≥0∞)
    (hε : ∀ (a : P.A) (k : P.B a → ℝ≥0∞), (∀ b, k b ≤ 1) →
      ∫⁻ b, k b ∂ν₁ a ≤ ∫⁻ b, k b ∂ν₀ a + ε)
    (x : FreeM P α) {q : ℕ} (hq : IsTotalRollBound x q) {post : α → ℝ≥0∞}
    (hpost : ∀ r, post r ≤ 1) :
    wpFold (OpSpec.lintegral ν₁) x post ≤ wpFold (OpSpec.lintegral ν₀) x post + q * ε := by
  refine (wpFold_lintegral_le_add_expectedCharge ν₀ ν₁ (fun _ => ε) hε x hpost).trans ?_
  rw [← cursorSum_lintegral_headCharge]
  refine add_le_add_right
    ((cursorSum_lintegral_le_sum_range ν₀ x _ (fun _ => ε) q hq fun _ => le_rfl).trans ?_) _
  simp

end FreeM

end PFunctor

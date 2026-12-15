/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Measure.Positions
public import PolyFun.PFunctor.Free.Cursor.Calls

/-!
# Pairs of calls

Fix two sets of operations, `first` and `second`. At each call of `second`, count the calls of
`first` made before it, and the calls of `second` made before it. Summed along a run, the first
count is the number of pairs of a call of `first` followed by a call of `second`, and the second
count is the number of pairs of calls of `second`. A run with at most `q₁` calls of `first` and
`q₂` calls of `second` has at most `q₂ * q₁` pairs of the first kind and `q₂.choose 2` of the
second (`cursorSum_pairCharge_le`).

This is the count behind a collision bound. If, at each call of `second`, the next answer collides
with each earlier call with probability at most `β`, then a run meets a collision with
probability at most `β * (q₂ * q₁ + q₂.choose 2)` (`wpFold_lintegral_takeUntil_le_pairs`). In
the reading of the derivative, a charge at a call of `second` is a charge on cursors whose hole is
at a request of `second`, and the calls it counts are the frames of its context at requests of
`first`: a pair is a context with two holes.

## Main definitions

* `PFunctor.FreeM.pairCharge`: the charge at a call of `second`, counting the earlier calls.

## Main statements

* `PFunctor.FreeM.cursorSum_pairCharge_le`: the expected number of pairs is at most
  `q₂ * q₁ + q₂.choose 2`, with a constant and a weight.
* `PFunctor.FreeM.wpFold_lintegral_takeUntil_le_pairs`: the collision bound.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}
variable (first second : P.A → Prop) [DecidablePred first] [DecidablePred second]

/-- The charge at a call of `second`: `r`, plus the number of calls of `first` before it, plus
`g` times the number of calls of `second` before it, where `m₁` and `m₂` calls were made before
the program started. It is zero at a call outside `second` and at a leaf. -/
@[expose] noncomputable def pairCharge (r g : ℝ≥0∞) (m₁ m₂ : ℕ) {x : FreeM P α}
    (cursor : Cursor x) : ℝ≥0∞ :=
  headCharge (fun a => if second a then (1 : ℝ≥0∞) else 0) cursor.residual *
    (r + ((m₁ + TraceList.occurrencesOf first cursor.trace : ℕ) : ℝ≥0∞) +
      g * ((m₂ + TraceList.occurrencesOf second cursor.trace : ℕ) : ℝ≥0∞))

theorem pairCharge_root (r g : ℝ≥0∞) (m₁ m₂ : ℕ) (a : P.A) (next : P.B a → FreeM P α) :
    pairCharge first second r g m₁ m₂ (Cursor.root (FreeM.liftBind a next)) =
      (if second a then 1 else 0) * (r + m₁ + g * m₂) := by
  unfold pairCharge
  rw [Cursor.trace_root, TraceList.occurrencesOf_one, TraceList.occurrencesOf_one, Nat.add_zero,
    Nat.add_zero]
  rfl

/-- Below an answer, the charge counts the call just made among the earlier calls. -/
theorem pairCharge_down (r g : ℝ≥0∞) (m₁ m₂ : ℕ) {a : P.A} {next : P.B a → FreeM P α}
    (b : P.B a) (cursor : Cursor (next b)) :
    pairCharge first second r g m₁ m₂ (Cursor.down b cursor) =
      pairCharge first second r g (m₁ + if first a then 1 else 0)
        (m₂ + if second a then 1 else 0) cursor := by
  have h₁ : m₁ + TraceList.occurrencesOf first (Cursor.down b cursor).trace =
      (m₁ + if first a then 1 else 0) + TraceList.occurrencesOf first cursor.trace := by
    by_cases h : first a
    · rw [Cursor.occurrencesOf_trace_down_of_pos first h]
      simp only [h, ↓reduceIte]
      omega
    · rw [Cursor.occurrencesOf_trace_down_of_not first h]
      simp only [h, ↓reduceIte]
      omega
  have h₂ : m₂ + TraceList.occurrencesOf second (Cursor.down b cursor).trace =
      (m₂ + if second a then 1 else 0) + TraceList.occurrencesOf second cursor.trace := by
    by_cases h : second a
    · rw [Cursor.occurrencesOf_trace_down_of_pos second h]
      simp only [h, ↓reduceIte]
      omega
    · rw [Cursor.occurrencesOf_trace_down_of_not second h]
      simp only [h, ↓reduceIte]
      omega
  unfold pairCharge
  rw [h₁, h₂]
  rfl

/-- The arithmetic of one step of `cursorSum_pairCharge_le`. -/
private theorem pairs_step (r g : ℝ≥0∞) (m₁ m₂ q₁ q₂ : ℕ) (f s : Prop) [Decidable f]
    [Decidable s] (hf : ¬ f ∨ 0 < q₁) (hs : ¬ s ∨ 0 < q₂) :
    (if s then 1 else 0) * (r + m₁ + g * m₂) +
        (((if s then q₂ - 1 else q₂ : ℕ) : ℝ≥0∞) *
            (r + ((m₁ + if f then 1 else 0 : ℕ) : ℝ≥0∞) +
              g * ((m₂ + if s then 1 else 0 : ℕ) : ℝ≥0∞)) +
          ((if s then q₂ - 1 else q₂ : ℕ) : ℝ≥0∞) * ((if f then q₁ - 1 else q₁ : ℕ) : ℝ≥0∞) +
          g * (((if s then q₂ - 1 else q₂ : ℕ).choose 2 : ℕ) : ℝ≥0∞)) ≤
      q₂ * (r + m₁ + g * m₂) + q₂ * q₁ + g * ((q₂.choose 2 : ℕ) : ℝ≥0∞) := by
  by_cases hsa : s <;> by_cases hfa : f <;> simp only [hsa, hfa, ↓reduceIte]
  all_goals
    have hq₂ : s → 0 < q₂ := fun h => hs.resolve_left (not_not.2 h)
    have hq₁ : f → 0 < q₁ := fun h => hf.resolve_left (not_not.2 h)
  · obtain ⟨n, rfl⟩ : ∃ n, q₂ = n + 1 := ⟨q₂ - 1, by have := hq₂ hsa; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, q₁ = k + 1 := ⟨q₁ - 1, by have := hq₁ hfa; omega⟩
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.add_sub_cancel]
    push_cast
    calc _ ≤ _ + ((k : ℝ≥0∞) + 1) := le_self_add
      _ = _ := by ring
  · obtain ⟨n, rfl⟩ : ∃ n, q₂ = n + 1 := ⟨q₂ - 1, by have := hq₂ hsa; omega⟩
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.add_sub_cancel, Nat.add_zero]
    push_cast
    calc _ ≤ _ + (q₁ : ℝ≥0∞) := le_self_add
      _ = _ := by ring
  · obtain ⟨k, rfl⟩ : ∃ k, q₁ = k + 1 := ⟨q₁ - 1, by have := hq₁ hfa; omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_zero]
    push_cast
    exact le_of_eq (by ring)
  · simp

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))
  [∀ a, IsSubprobabilityMeasure (ν a)]

/-- **The expected number of pairs of calls.** On a program with at most `q₁` calls of `first`
and `q₂` calls of `second` on every run, the expected sum of `β` times the charge at each call of
`second` is at most `β * (q₂ * (r + m₁ + g * m₂) + q₂ * q₁ + g * q₂.choose 2)`: each call of
`second` pays `r` and the calls before the program, and the pairs are at most `q₂ * q₁` of a call
of `first` followed by a call of `second` and `q₂.choose 2` of two calls of `second`. -/
theorem cursorSum_pairCharge_le (β r g : ℝ≥0∞) :
    (x : FreeM P α) → (m₁ m₂ q₁ q₂ : ℕ) →
    IsRollBound x q₁ (fun a budget => ¬ first a ∨ 0 < budget)
      (fun a budget => if first a then budget - 1 else budget) →
    IsRollBound x q₂ (fun a budget => ¬ second a ∨ 0 < budget)
      (fun a budget => if second a then budget - 1 else budget) →
    cursorSum (OpSpec.lintegral ν) x (fun cursor => β * pairCharge first second r g m₁ m₂ cursor) ≤
      β * (q₂ * (r + m₁ + g * m₂) + q₂ * q₁ + g * ((q₂.choose 2 : ℕ) : ℝ≥0∞))
  | .pure _, _, _, _, _, _, _ => by
    change β * (headCharge _ (FreeM.pure _) * _) ≤ _
    rw [headCharge, zero_mul, mul_zero]
    exact zero_le
  | .liftBind a next, m₁, m₂, q₁, q₂, ⟨hc₁, hn₁⟩, ⟨hc₂, hn₂⟩ => by
    rw [cursorSum_liftBind, OpSpec.lintegral_apply, pairCharge_root]
    simp only [pairCharge_down]
    refine (add_le_add le_rfl ((lintegral_mono fun b =>
      cursorSum_pairCharge_le β r g (next b) _ _ _ _ (hn₁ b) (hn₂ b)).trans ?_)).trans
      ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_right (pairs_step r g m₁ m₂ q₁ q₂ (first a) (second a) hc₁ hc₂) β))
    rw [lintegral_const]
    exact mul_le_of_le_one_right' (measure_univ_le (ν a))

/-- **The collision bound.** Suppose `bad` fails at the root, and at each cursor where it fails,
the next answer makes it hold with probability at most `β` times the charge of
`pairCharge first second r g 0 0` there: `β` for each earlier call of `first`, `β * g` for each
earlier call of `second`, and `β * r`, at a call of `second`, and zero elsewhere. Then a program
with at most `q₁` calls of `first` and `q₂` calls of `second` on every run meets `bad` with
probability at most `β * (q₂ * r + q₂ * q₁ + g * q₂.choose 2)`. -/
theorem wpFold_lintegral_takeUntil_le_pairs [∀ a, DiscreteMeasurableSpace (P.B a)]
    (β r g : ℝ≥0∞) (x : FreeM P α) (q₁ q₂ : ℕ)
    (h₁ : IsRollBound x q₁ (fun a budget => ¬ first a ∨ 0 < budget)
      (fun a budget => if first a then budget - 1 else budget))
    (h₂ : IsRollBound x q₂ (fun a budget => ¬ second a ∨ 0 < budget)
      (fun a budget => if second a then budget - 1 else budget))
    (bad : Cursor x → Bool) (hroot : bad (Cursor.root x) = false)
    (hstep : ∀ cursor, bad cursor = false →
      Cursor.ahead (OpSpec.lintegral ν) (fun c => if bad c then 1 else 0) cursor ≤
        β * pairCharge first second r g 0 0 cursor) :
    wpFold (OpSpec.lintegral ν) (takeUntil x bad) (fun c => if bad c then 1 else 0) ≤
      β * (q₂ * r + q₂ * q₁ + g * ((q₂.choose 2 : ℕ) : ℝ≥0∞)) := by
  refine (wpFold_takeUntil_le_add_cursorSum_ahead (OpSpec.lintegral_mono ν)
    (OpSpec.lintegral_additive ν).subadditive x bad _).trans ?_
  rw [hroot]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  refine (cursorSum_mono (OpSpec.lintegral_mono ν) x fun cursor => ?_).trans
    ((cursorSum_pairCharge_le first second ν β r g x 0 0 q₁ q₂ h₁ h₂).trans (le_of_eq ?_))
  · cases hb : bad cursor
    · exact hstep cursor hb
    · exact zero_le
  · simp

end PFunctor.FreeM

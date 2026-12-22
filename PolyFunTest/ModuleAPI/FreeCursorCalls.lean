/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Cursor.Counts
import PolyFun.PFunctor.Free.Measure.Pairs

/-!
# Calls of a set of operations through ordinary imports

The bodies of `PFunctor.TraceList.occurrencesOf`, `PFunctor.FreeM.Cursor.atCallOf`,
`PFunctor.FreeM.wpFoldHead`, `PFunctor.FreeM.wpFoldCut`, `PFunctor.FreeM.cutAt` and
`PFunctor.FreeM.pairCharge` are public, and the first examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type`: a bound on the calls
of a set of operations, stated as a charge bound, feeds the sum over cuts; an exact count is
such a bound; and the pairs bound applies to a program with discrete answers.
-/

universe uA uB v w

namespace PolyFunTest.ModuleAPI.FreeCursorCalls

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}
  (charged : P.A → Prop) [DecidablePred charged]

example (events : TraceList P) :
    TraceList.occurrencesOf charged events =
      events.toList.countP fun (event : P.Idx) => decide (charged event.1) :=
  rfl

example (n : ℕ) {program : FreeM P α} (cursor : Cursor program) :
    Cursor.atCallOf charged n cursor =
      ((head? cursor.residual).any (fun a => decide (charged a)) &&
        decide (TraceList.occurrencesOf charged cursor.trace = n)) :=
  rfl

example (Ψ Φ : OpSpec P l) (a : P.A) (next : P.B a → FreeM P α) (post : α → l) :
    wpFoldHead Ψ Φ (FreeM.liftBind a next) post = Ψ a fun b => wpFold Φ (next b) post :=
  rfl

example (Φ₀ Ψ Φ₁ : OpSpec P l) (k : ℕ) (x : FreeM P α) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k x post =
      wpFold Φ₀ (takeUntil x (Cursor.atCallOf charged k)) fun cursor =>
        wpFoldHead Ψ Φ₁ cursor.residual post :=
  rfl

example (k : ℕ) (x : FreeM P α) :
    cutAt charged k x = FreeM.map Cursor.residual (takeUntil x (Cursor.atCallOf charged k)) :=
  rfl

example (second : P.A → Prop) [DecidablePred second] (r g : ℝ≥0∞) (m₁ m₂ : ℕ)
    {x : FreeM P α} (cursor : Cursor x) :
    pairCharge charged second r g m₁ m₂ cursor =
      headCharge (fun a => if second a then (1 : ℝ≥0∞) else 0) cursor.residual *
        (r + ((m₁ + TraceList.occurrencesOf charged cursor.trace : ℕ) : ℝ≥0∞) +
          g * ((m₂ + TraceList.occurrencesOf second cursor.trace : ℕ) : ℝ≥0∞)) :=
  rfl

end Bodies

/-! ## Programs in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} {α : Type} (charged : P.A → Prop) [DecidablePred charged]

/-- A charge bound at one per call of `charged` is the budget that the sum over cuts takes. -/
example {Φ₀ : OpSpec P ℝ≥0∞} (hΦ₀ : Φ₀.Additive) (Φ₁ : OpSpec P ℝ≥0∞)
    (hagree : ∀ a, ¬charged a → Φ₁ a = Φ₀ a) (post : α → ℝ≥0∞) (x : FreeM P α) (q : ℕ)
    (hq : x.IsChargeBound (fun a => if charged a then 1 else 0) q) :
    wpFold Φ₁ x post + ∑ k ∈ Finset.range q, wpFoldCut Φ₀ Φ₀ Φ₁ charged k x post =
      wpFold Φ₀ x post + ∑ k ∈ Finset.range q, wpFoldCut Φ₀ Φ₁ Φ₁ charged k x post :=
  wpFold_add_sum_wpFoldCut hΦ₀ Φ₁ charged hagree post x q
    ((isChargeBound_ite_iff_isRollBound charged x q).1 hq)

example {x : FreeM P α} {n : ℕ} (h : CallsExactly charged x n) :
    x.IsChargeBound (fun a => if charged a then 1 else 0) n :=
  h.isChargeBound

example [∀ a, Nonempty (P.B a)] {x : FreeM P α} {n : ℕ} :
    CallsExactly charged x n ↔
      ∀ path : x.Path, Path.charge (fun a => if charged a then 1 else 0) x path = n :=
  callsExactly_iff_forall_charge_eq

example [∀ a, MeasurableSpace (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsSubprobabilityMeasure (ν a)]
    (second : P.A → Prop) [DecidablePred second]
    (β r g : ℝ≥0∞) (x : FreeM P α) (q₁ q₂ : ℕ)
    (h₁ : IsRollBound x q₁ (fun a budget => ¬charged a ∨ 0 < budget)
      (fun a budget => if charged a then budget - 1 else budget))
    (h₂ : IsRollBound x q₂ (fun a budget => ¬second a ∨ 0 < budget)
      (fun a budget => if second a then budget - 1 else budget))
    (bad : Cursor x → Bool) (hroot : bad (Cursor.root x) = false)
    (hstep : ∀ cursor, bad cursor = false →
      Cursor.ahead (OpSpec.lintegral ν) (fun c => if bad c then 1 else 0) cursor ≤
        β * pairCharge charged second r g 0 0 cursor) :
    wpFold (OpSpec.lintegral ν) (takeUntil x bad) (fun c => if bad c then 1 else 0) ≤
      β * (q₂ * r + q₂ * q₁ + g * ((q₂.choose 2 : ℕ) : ℝ≥0∞)) :=
  wpFold_lintegral_takeUntil_le_pairs charged second ν β r g x q₁ q₂ h₁ h₂ bad hroot hstep

end Consumer

end PolyFunTest.ModuleAPI.FreeCursorCalls

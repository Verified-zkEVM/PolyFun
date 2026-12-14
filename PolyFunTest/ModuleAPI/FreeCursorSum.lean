/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Leaves
import PolyFun.PFunctor.Free.WP.StatePullback

/-!
# Sums over cursors through ordinary imports

The bodies of `PFunctor.FreeM.cursorSum`, `PFunctor.FreeM.leafCharge`,
`PFunctor.FreeM.headCharge`, `PFunctor.FreeM.stepThen`, `PFunctor.FreeM.cursorSumUntil` and
`PFunctor.OpSpec.statePullback` are public, and the first examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type` and whose answers are
countable: the expected sum over cursors as a sum of reach times charge, the union bound along a
run with at most `q` requests, with a constant bound and in the birthday form, the bound by
`q * ε` between two families of answer measures, and the comparison of leaf weights.
-/

universe uA uB v w

namespace PolyFunTest.ModuleAPI.FreeCursorSum

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}

example [Add l] (Φ : OpSpec P l) (x : α) (c : Cursor (pure x : FreeM P α) → l) :
    cursorSum Φ (pure x) c = c (Cursor.root (pure x)) :=
  rfl

example [Add l] (Φ : OpSpec P l) (a : P.A) (next : P.B a → FreeM P α)
    (c : Cursor (FreeM.liftBind a next) → l) :
    cursorSum Φ (FreeM.liftBind a next) c =
      c (Cursor.root _) + Φ a fun b => cursorSum Φ (next b) fun k => c (Cursor.down b k) :=
  rfl

example [Zero l] (post : α → l) (x : α) : leafCharge post (pure x : FreeM P α) = post x :=
  rfl

example [Zero l] (c : P.A → l) (a : P.A) (next : P.B a → FreeM P α) :
    headCharge c (FreeM.liftBind a next) = c a :=
  rfl

example [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) (a : P.A) (next : P.B a → FreeM P α) :
    stepThen Ψ Φ post (FreeM.liftBind a next) = Ψ a fun b => wpFold Φ (next b) post :=
  rfl

example {S : Type*} [Add l] (Φ : OpSpec P (S → l)) (x : α)
    (stop : Cursor (pure x : FreeM P α) → S → Bool) (c v : Cursor (pure x : FreeM P α) → S → l)
    (s : S) :
    cursorSumUntil Φ (pure x) stop c v s =
      if stop (Cursor.root _) s then v (Cursor.root _) s else c (Cursor.root _) s :=
  rfl

example {Q : PFunctor.{uA, uB}} {σ : Type uB} (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a))
    (Ψ : OpSpec Q l) (a : P.A) (k : P.B a → σ → l) (s : σ) :
    Ψ.statePullback handler a k s = wpFold Ψ ((handler a).run s) fun z => k z.1 z.2 :=
  rfl

end Bodies

/-! ## Countable answers in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [∀ a, MeasurableSpace (P.B a)] [∀ a, Countable (P.B a)]
  [∀ a, MeasurableSingletonClass (P.B a)] {α : Type}

example (ν : (a : P.A) → Measure (P.B a)) (x : FreeM P α) (c : Cursor x → ℝ≥0∞) :
    cursorSum (OpSpec.lintegral ν) x c =
      ∑' cursor : Cursor x, Context.reach ν cursor.spine.toContext * c cursor :=
  cursorSum_lintegral_eq_tsum ν x c

example [∀ a, DiscreteMeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))
    [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α) (bad : Cursor x → Bool) (p : ℝ≥0∞)
    {q : ℕ} (hq : IsTotalRollBound x q) (hroot : bad (Cursor.root x) = false)
    (hstep : ∀ (a : P.A) (next : P.B a → FreeM P α) (spine : Cursor.Spine x (.liftBind a next)),
      bad ⟨_, spine⟩ = false → ∫⁻ b, (if bad (spine.snoc b) then 1 else 0) ∂ν a ≤ p) :
    wpFold (OpSpec.lintegral ν) (takeUntil x bad) (fun cursor => if bad cursor then 1 else 0) ≤
      ∑ _i ∈ Finset.range q, p :=
  wpFold_lintegral_takeUntil_le_sum_range ν x bad (fun _ => p) q hq hroot hstep

/-- The birthday form: after `i` answers the next one is bad with probability at most `i * p`. -/
example [∀ a, DiscreteMeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))
    [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α) (bad : Cursor x → Bool) (p : ℝ≥0∞)
    {q : ℕ} (hq : IsTotalRollBound x q) (hroot : bad (Cursor.root x) = false)
    (hstep : ∀ (a : P.A) (next : P.B a → FreeM P α) (spine : Cursor.Spine x (.liftBind a next)),
      bad ⟨_, spine⟩ = false →
        ∫⁻ b, (if bad (spine.snoc b) then 1 else 0) ∂ν a ≤ spine.length * p) :
    wpFold (OpSpec.lintegral ν) (takeUntil x bad) (fun cursor => if bad cursor then 1 else 0) ≤
      q.choose 2 * p :=
  wpFold_lintegral_takeUntil_le_choose_two_mul ν x bad p q hq hroot hstep

example [∀ a, DiscreteMeasurableSpace (P.B a)] (ν₀ ν₁ : (a : P.A) → Measure (P.B a))
    [∀ a, IsSubprobabilityMeasure (ν₀ a)] [∀ a, IsSubprobabilityMeasure (ν₁ a)] (ε : ℝ≥0∞)
    (hε : ∀ (a : P.A) (k : P.B a → ℝ≥0∞), (∀ b, k b ≤ 1) →
      ∫⁻ b, k b ∂ν₁ a ≤ ∫⁻ b, k b ∂ν₀ a + ε)
    (x : FreeM P α) {q : ℕ} (hq : IsTotalRollBound x q) (post : α → ℝ≥0∞)
    (hpost : ∀ r, post r ≤ 1) :
    wpFold (OpSpec.lintegral ν₁) x post ≤ wpFold (OpSpec.lintegral ν₀) x post + q * ε :=
  wpFold_lintegral_le_add_mul ν₀ ν₁ ε hε x hq hpost

example (ν₀ ν₁ : (a : P.A) → Measure (P.B a)) (x : FreeM P α) (bad : Cursor x → Prop)
    [DecidablePred bad] (ε : ℝ≥0∞)
    (hgood : ∀ cursor : Cursor x, cursor.IsTerminal → ¬bad cursor →
      Context.reach ν₀ cursor.spine.toContext ≤
        Context.reach ν₁ cursor.spine.toContext + ε * Context.reach ν₀ cursor.spine.toContext)
    (post : α → ℝ≥0∞) (hpost : ∀ r, post r ≤ 1) :
    wpFold (OpSpec.lintegral ν₀) x post ≤
      wpFold (OpSpec.lintegral ν₁) x post + ε * wpFold (OpSpec.lintegral ν₀) x post +
        cursorSum (OpSpec.lintegral ν₀) x
          (fun cursor => if bad cursor then leafCharge (fun _ => 1) cursor.residual else 0) :=
  wpFold_lintegral_le_add_of_reach_le ν₀ ν₁ x bad ε hgood post hpost

end Consumer

end PolyFunTest.ModuleAPI.FreeCursorSum

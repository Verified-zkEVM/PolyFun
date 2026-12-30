/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Counts
public import PolyFun.PFunctor.Free.Measure.Fork

/-!
# Where a run stops: regression tests

The fixture flips a coin twice and returns both answers. An answer is `true` with mass `p` and
`false` with mass `q`.

A run to the second flip stops below the first answer, so the two stopping points have
probabilities `p` and `q`. A run to the end stops at a leaf, with the product of two masses. The
rule that always holds stops a run at the root. It also holds at the cursor below the answer
`true`, whose reach is `p`, but no run stops there: the probability of a cursor is its reach only
at a possible stopping point.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PFunctor.FreeM.MeasureStoppingExamples

/-- One request, answered by a bit. -/
abbrev Coin : PFunctor.{0, 0} := ⟨PUnit, fun _ => Bool⟩

/-- Flip twice and return both answers. -/
def flips : FreeM Coin (Bool × Bool) :=
  .liftBind ⟨⟩ fun b => .liftBind ⟨⟩ fun b' => .pure (b, b')

/-- The cursor below the first answer. -/
def afterOne (b : Bool) : Cursor flips :=
  .down b (.root _)

/-- The cursor below both answers. -/
def afterTwo (b b' : Bool) : Cursor flips :=
  .down b (.down b' (.root _))

/-- The coin with mass `p` at `true` and `q` at `false`. -/
noncomputable def coin (p q : ℝ≥0∞) (_ : Coin.A) : Measure Bool :=
  p • Measure.dirac true + q • Measure.dirac false

variable (p q : ℝ≥0∞)

theorem reach_afterOne (b : Bool) :
    Context.reach (coin p q) (afterOne b).spine.toContext = if b then p else q := by
  have h : (afterOne b).spine.toContext =
      [⟨⟨⟨⟩, b⟩, fun b => .liftBind ⟨⟩ fun b' => .pure (b.val, b')⟩] := rfl
  rw [h, Context.reach_cons (P := Coin), Context.reach_nil (P := Coin), mul_one]
  change coin p q ⟨⟩ {b} = _
  cases b <;> simp [coin]

theorem reach_afterTwo (b b' : Bool) :
    Context.reach (coin p q) (afterTwo b b').spine.toContext =
      (if b then p else q) * if b' then p else q := by
  have h : (afterTwo b b').spine.toContext =
      [⟨⟨⟨⟩, b⟩, fun b => .liftBind ⟨⟩ fun b' => .pure (b.val, b')⟩,
        ⟨⟨⟨⟩, b'⟩, fun b' => .pure (b, b'.val)⟩] := rfl
  rw [h, Context.reach_cons (P := Coin), Context.reach_cons (P := Coin),
    Context.reach_nil (P := Coin), mul_one]
  change coin p q ⟨⟩ {b} * coin p q ⟨⟩ {b'} = _
  cases b <;> cases b' <;> simp [coin]

/-! ## The second flip -/

/-- The rule that stops before the second flip. -/
def secondFlip : Cursor flips → Bool :=
  Cursor.atCallOf (fun _ => True) 1

example (b : Bool) : wpFold (OpSpec.lintegral (coin p q)) (takeUntil flips secondFlip)
    (({afterOne b} : Set (Cursor flips)).indicator 1) = if b then p else q :=
  (wpFold_lintegral_takeUntil_indicator (coin p q)
    (Cursor.mem_support_takeUntil_atCallOf _ rfl)).trans (reach_afterOne p q b)

/-- The rule for one operation is the rule for the set that holds only it, so the same
probability holds before a call named by its operation. -/
example (b : Bool) : wpFold (OpSpec.lintegral (coin p q))
    (takeUntil flips (Cursor.atCall (P := Coin) PUnit.unit 1))
    (({afterOne b} : Set (Cursor flips)).indicator 1) = if b then p else q := by
  rw [Cursor.atCall_eq_atCallOf]
  exact (wpFold_lintegral_takeUntil_indicator (coin p q)
    (Cursor.mem_support_takeUntil_atCallOf _ rfl)).trans (reach_afterOne p q b)

/-! ## The end of the run -/

example (b b' : Bool) : wpFold (OpSpec.lintegral (coin p q)) (takeUntil flips fun _ => false)
    (({afterTwo b b'} : Set (Cursor flips)).indicator 1) =
      (if b then p else q) * if b' then p else q :=
  (wpFold_lintegral_takeUntil_indicator (coin p q) (mem_support_takeUntil_iff.2
    ⟨Or.inr rfl, fun _ _ _ h => absurd h Bool.false_ne_true⟩)).trans (reach_afterTwo p q b b')

/-! ## A cursor where the rule holds and no run stops -/

theorem afterOne_notMem_support :
    afterOne true ∉ MonadAttach.support (takeUntil flips fun _ => true) := fun h =>
  absurd (congrArg Cursor.length
    ((mem_support_takeUntil_iff.1 h).2 (Cursor.root _) (afterOne true) rfl rfl)) Nat.zero_ne_one

example : wpFold (OpSpec.lintegral (coin p q)) (takeUntil flips fun _ => true)
    (({afterOne true} : Set (Cursor flips)).indicator 1) = 0 :=
  wpFold_lintegral_indicator_of_notMem_support _ afterOne_notMem_support

example : Context.reach (coin p q) (afterOne true).spine.toContext = p :=
  reach_afterOne p q true

/-! ## Equal replies at a biased request -/

private noncomputable def biased := coin (3 / 4) (1 / 4)

private def oneFlip : FreeM Coin Bool := .liftBind ⟨⟩ fun b => .pure b

-- At a leaf, the two completions return the same value without answering any request.
example : replyAgreement biased (.pure true) (fun _ => true) (fun _ => 1) = 0 := by
  simp [replyAgreement]
  rfl

example : replyAgreement biased oneFlip (fun _ => true) (fun _ => 1) = 5 / 8 := by
  unfold replyAgreement oneFlip
  rw [takeUntil_liftBind_of_stop (by rfl)]
  change (∫⁻ b, biased ⟨⟩ {b} * (1 : ℝ≥0∞) ^ 2 ∂biased ⟨⟩) = _
  suffices (3 / 4 : ℝ≥0∞) * (3 / 4) + 1 / 4 * (1 / 4) = 5 / 8 by
    simpa [biased, coin, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac] using this
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

example : (∫⁻ b, ∫⁻ _ in {b}ᶜ, (1 : ℝ≥0∞) ∂biased ⟨⟩ ∂biased ⟨⟩) = 3 / 8 := by
  suffices (3 / 4 : ℝ≥0∞) * (1 / 4) + 1 / 4 * (3 / 4) = 3 / 8 by
    simpa [biased, coin, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac] using this
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

end PFunctor.FreeM.MeasureStoppingExamples

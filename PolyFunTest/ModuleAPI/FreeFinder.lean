/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Selected

/-!
# The finder inequality through ordinary imports

The bodies of `PFunctor.OpSpec.slack`, `PFunctor.OpSpec.finder` and `PFunctor.FreeM.slack` are
public, and the first examples evaluate them by `rfl`. The module proves its own equations for
them by `rfl`, so with a body hidden the module itself does not build.

The last examples are the uses of a consumer whose programs and results live in `Type`, when the
answers to a request are equally likely: the finder inequality and the existence threshold for
sets of `k a` answers.
-/

universe uA uB uC uD v

namespace PolyFunTest.ModuleAPI.FreeFinder

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v}

example (obs : P.A → ℝ≥0∞) (a : P.A) (k : P.B a → ℝ≥0∞) :
    OpSpec.slack obs a k = (1 - obs a) * ⨅ b, k b :=
  rfl

example (obs : P.A → ℝ≥0∞) (x : α) : slack obs (pure x : FreeM P α) = 1 :=
  rfl

example (obs : P.A → ℝ≥0∞) (a : P.A) (r : P.B a → FreeM P α) :
    slack obs (FreeM.liftBind a r) = (1 - obs a) * ⨅ b, slack obs (r b) :=
  rfl

example [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSpace (P.B a)]
    (S : Display.{uA, uB, uC, uD} P) (ν : (a : P.A) → Measure (P.B a)) (a : P.A)
    (k : P.B a → ℝ≥0∞) :
    OpSpec.finder S ν a k = ∑ R : Finset (P.B a), (∏ b ∈ R, k b) * (∏ b ∈ Rᶜ, (1 - k b)) *
      {R : Finset (P.B a) | S.ContainsMarked a R}.indicator (fun R => ν a R) R :=
  rfl

end Bodies

/-! ## Sets of `k a` answers, equally likely -/

section Consumer

variable {P : PFunctor.{0, 0}} [∀ a, Fintype (P.B a)] [∀ a, MeasurableSpace (P.B a)]
  [∀ a, MeasurableSingletonClass (P.B a)] (ν : (a : P.A) → Measure (P.B a))
  [∀ a, IsProbabilityMeasure (ν a)]
  (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) (k : P.A → ℕ) {α : Type}

include hν

-- The finder inequality with the factor `1 - (k a - 1) / card` at each request.
example [∀ a, DecidableEq (P.B a)] (post : α → Prop) [DecidablePred post] (t : FreeM P α) :
    t.wpFold (OpSpec.lintegral ν) (fun x => if post x then 1 else 0) ≤
      (1 - slack (fun a => (k a - 1 : ℕ) * (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) t) +
        slack (fun a => (k a - 1 : ℕ) * (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) t *
          t.wpFold (OpSpec.finder (Display.subsetsOfCard k) ν)
            (fun x => if post x then 1 else 0) :=
  finder_bound (Display.subsetsOfCard k) ν
    (fun a G hG =>
      measure_le_of_not_containsMarked_subsetsOfCard ν k a (fun b => (hν a b).le) G hG)
    (fun x => by split <;> simp) t

-- Above the threshold there is a tree with `k a` answers at each request `a` whose leaves
-- satisfy the postcondition.
example (post : α → Prop) [DecidablePred post] (t : FreeM P α)
    (h : 1 - slack (fun a => (k a - 1 : ℕ) * (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) t <
      t.wpFold (OpSpec.lintegral ν) fun x => if post x then 1 else 0) :
    Nonempty (Display.Selected (Display.subsetsOfCard k) (fun x => PLift (post x)) t) :=
  nonempty_selected_of_one_sub_slack_lt (Display.subsetsOfCard k) ν
    (fun a G hG =>
      measure_le_of_not_containsMarked_subsetsOfCard ν k a (fun b => (hν a b).le) G hG)
    post t h

end Consumer

end PolyFunTest.ModuleAPI.FreeFinder

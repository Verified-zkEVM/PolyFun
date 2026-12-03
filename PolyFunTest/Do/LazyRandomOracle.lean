/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Tutorials.LazyRandomOracle
public import PolyFun.Control.Do.Spec

/-!
# `vcgen` through a lazily sampled random oracle

Checks for `PFunctor.OpSpec.ofStateful` and `PFunctor.FreeM.wp_run_liftM_eq_wpFold_ofStateful`, on
the lazy oracle of `Examples/Tutorials/LazyRandomOracle.lean`, under
`open scoped PFunctor.FreeM.Expectation`:

* `vcgen` steps the oracle's body for one query. It reads the cache, splits on a hit and a miss,
  and on a miss stops at the integral of the coin flip. The precondition it proves is the right
  side of the tutorial's rule for one query, `ofStateful_lazy`. The triple fails if `vcgen` stops
  stepping the body: core's `StateT` rules, the `match` on the cache, or the call rule under the
  scoped expectation reading.
* The theorem and `PFunctor.OpSpec.ofStateful_mono` fold that rule into a lower bound on the
  probability that two queries at different points agree, which fails if the theorem's run or
  postcondition shape changes.
* Over a free base monad whose reading is installed with `let`, the theorem and
  `PFunctor.OpSpec.ofStateful_mono` give the conclusion of `PFunctor.FreeM.wpFold_run_liftM_le`.
  This fails if the theorem stops accepting a reading that is not an instance.
-/

@[expose] public section

open MeasureTheory Std.WP PFunctor PFunctor.FreeM PolyFunExamples.LazyRandomOracle
open scoped ENNReal

set_option experimental.vcgen true

namespace PolyFunTest.Do.LazyRandomOracle

/-! ## One query, and a whole run -/

section Expectation

open scoped PFunctor.FreeM.Expectation

/-- **One query.** `vcgen` reads the cache and splits on its entry at `i`. On a hit it closes the
condition; on a miss it stops at the integral of the coin flip, which `lintegral_coin` computes. -/
theorem lazy_triple (i : ℕ) (k : Bool → Cache → ℝ≥0∞) :
    ⦃ fun c => match c i with
      | some b => k b c
      | none => 2⁻¹ * k true (Function.update c i (some true)) +
          2⁻¹ * k false (Function.update c i (some false)) ⦄
      lazy i ⦃ k ⦄ := by
  vcgen [lazy_apply]
  case vc1 hit => simp only [hit, Lean.Order.rel_eq_le, le_refl]
  case vc2 miss =>
    simp only [miss, binderNameHint, Lean.Order.rel_eq_le, StateT.wp_apply_eq, StateT.run_bind,
      StateT.run_modify, StateT.run_pure, ExactWPMonad.wp_bind, ExactWPMonad.wp_pure]
    rw [lintegral_coin]

/-- The precondition that `vcgen` proves for one query, as a spec. -/
noncomputable def lazyRule : OpSpec Oracle (Cache → ℝ≥0∞) := fun i k c =>
  match c i with
  | some b => k b c
  | none => 2⁻¹ * k true (Function.update c i (some true)) +
      2⁻¹ * k false (Function.update c i (some false))

/-- The triple bounds the spec of the lazy oracle from below at every query. -/
theorem lazyRule_le (i : ℕ) (k : Bool → Cache → ℝ≥0∞) (c : Cache) :
    lazyRule i k c ≤ OpSpec.ofStateful lazy i k c := by
  rw [OpSpec.ofStateful_apply, ← StateT.wp_apply_eq]
  exact (lazy_triple i k).le_wp c

/- **The expectation of a run, from `vcgen`.** The rule that `vcgen` proves for one query folds,
through `wp_run_liftM_eq_wpFold_ofStateful` and the monotonicity of the lazy oracle's spec, into a
lower bound on the probability that two queries at different points agree. The tutorial's
`wp_run_agree_of_ne` shows that the bound is attained. -/
example {i j : ℕ} (hij : i ≠ j) :
    2⁻¹ ≤ wp (((agree i j).liftM lazy).run Cache.empty) (fun z => ind z.1) Lean.Order.bot := by
  rw [wp_run_liftM_eq_wpFold_ofStateful (post := fun r _ => ind r)]
  refine le_trans ?_ (wpFold_le_wpFold_of_le (OpSpec.ofStateful_mono lazy)
    (fun i k c => lazyRule_le i k c) (agree i j) _ Cache.empty)
  simp only [agree, wpFold_bind, wpFold_lift, wpFold_pure, lazyRule, Cache.empty,
    Function.update_of_ne hij.symm]
  simp [ind, ← mul_add, ENNReal.inv_two_add_inv_two]

end Expectation

/-! ## The inequality over a free base monad -/

/- Under the reading `OpSpec.toWPMonad Ψ` of a free base monad, installed locally, the hypothesis
of `wpFold_run_liftM_le` bounds `OpSpec.ofStateful h` above by `Φ`, and the theorem gives its
conclusion. -/
example {P Q : PFunctor.{0, 0}} {σ l α : Type} [CompleteLattice l]
    (h : Handler.Stateful (FreeM Q) σ P) {Ψ : OpSpec Q l} (hΨ : Ψ.Monotone)
    {Φ : OpSpec P (σ → l)}
    (hcall : ∀ a (k : P.B a → σ → l) s, wpFold Ψ ((h a).run s) (fun z => k z.1 z.2) ≤ Φ a k s)
    (x : FreeM P α) (post : α → σ → l) (s : σ) :
    wpFold Ψ ((x.liftM h).run s) (fun z => post z.1 z.2) ≤ wpFold Φ x post s := by
  let _ := Ψ.toWPMonad hΨ
  rw [← OpSpec.toWPMonad_wp Ψ hΨ _ _ Lean.Order.bot, wp_run_liftM_eq_wpFold_ofStateful]
  refine wpFold_le_wpFold_of_le_of_monotone_left (OpSpec.ofStateful_mono h)
    (fun a k s => ?_) x post s
  rw [OpSpec.ofStateful_apply, OpSpec.toWPMonad_wp]
  exact hcall a k s

end PolyFunTest.Do.LazyRandomOracle

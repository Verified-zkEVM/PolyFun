/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import PolyFun.Control.Do.Normalization.Attr
public import PolyFun.Control.Monad.Algebra.WP
public import PolyFun.Control.Monad.Measure.Expectation

/-!
# Expectation weakest preconditions for measure semantics

This file defines the expectation reading of a monad `m` with a lawful measure semantics
(`EvalDistSemantics m` and `LawfulEvalDistSemantics m`). In this reading, `wp mx post` is the
integral of the postcondition `post : α → ℝ≥0∞` against `evalDist mx`. The measure
has mass at most one. The missing mass is the probability that `mx` fails or
does not terminate. Failure contributes zero, and the integral is not divided by the success mass:
a constant postcondition `c` has weakest precondition `c * (evalDist mx) Set.univ`
(`ExpectationWP.Lower.wp_const`). A core triple `⦃ r ⦄ mx ⦃ post ⦄` states `r ≤ wp mx post`. Enable
the reading with `open scoped ExpectationWP.Lower`. It needs neither uniform sampling nor
losslessness.

The reading comes from PolyFun's expectation algebra `ExpectationWP.algebra` (in
`PolyFun.Control.Monad.Measure.Expectation`), which sends `mx : m ℝ≥0∞` to `∫⁻ x, x ∂(evalDist mx)`.

## Main definitions

* `ExpectationWP.Lower.instMAlgOrdered`: the expectation algebra, as a scoped instance.
* `ExpectationWP.Lower.instWP`: the expectation reading, as a scoped `Std.WP.WPMonad` instance.
* `ExpectationWP.Lower.wpInst`: the same reading as a `WP (m α)` instance, which takes priority
  over core's direct instances for concrete monads while the scope is open.

## Main statements

* `ExpectationWP.Lower.wp_eq_lintegral`: for measurable `post`, `wp mx post` is
  `∫⁻ x, post x ∂(evalDist mx)`.
* `ExpectationWP.Lower.wp_eq_lintegral_top` and `ExpectationWP.Lower.wp_eq_lintegral_map`: for any
  `post`, `wp mx post` is its integral against the output measure in the discrete measurable space,
  and the integral of the identity against the output measure of `post <$> mx`.
* `ExpectationWP.Lower.wp_add`, `ExpectationWP.Lower.wp_const_mul`,
  `ExpectationWP.Lower.wp_finsetSum` and `ExpectationWP.Lower.wp_iSup`: the expectation is linear
  and continuous in the postcondition.
* `ExpectationWP.Lower.wp_const`: a constant `c` gives `c * (evalDist mx) Set.univ`, which is `c`
  under a lossless semantics (`ExpectationWP.Lower.wp_const_of_lossless`).
* `ExpectationWP.Lower.wp_mono_ae` and `ExpectationWP.Lower.wp_le_const`: comparisons that hold at
  almost every output bound the expectation.
* `ExpectationWP.Lower.le_prEvent_iff_triple` and `ExpectationWP.Lower.prEvent_eq_one_iff_triple`
  put event bounds into triple form through `wp_goal`. `ExpectationWP.Lower.prEvent_eq_wp`, in
  `wp_eval`, states the probability of an event as the expectation of its indicator.

## Implementation notes

`wp mx post` does not mention a measurable space on the outputs, so no law about `wp` alone asks
for one or for measurability of the postcondition. The proofs read `mx` in the discrete measurable
space, whose measure `evalDist_trim` relates to every other. `ExpectationWP.Lower.wp_eq_lintegral`
does ask for a measurable postcondition, because its integral is against the output measure in the
space the caller chose.

Continuous effects require their own measurable program interface rather than a blanket lawful
interpretation of arbitrary bind continuations.
-/

public section

open MeasureTheory Std.WP
open scoped ENNReal

universe v

namespace ExpectationWP

variable (m : Type → Type v) [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]

namespace Lower

/-- The expectation algebra as a scoped instance: it sends `mx : m ℝ≥0∞` to
`∫⁻ x, x ∂(evalDist mx)`. -/
noncomputable scoped instance (priority := 1100) instMAlgOrdered : MAlgOrdered m ENNReal :=
  algebra m

/-- The expectation reading of `m`: `wp mx post` is the integral of `post : α → ℝ≥0∞` against
`evalDist mx`, and a triple `⦃ r ⦄ mx ⦃ post ⦄` states `r ≤ wp mx post`. There is no
exception postcondition (`EStack⟨⟩`).

Opening this scope selects this reading, with values in `ℝ≥0∞`, over core instances whose values
are `Prop`. It also reads `OptionT m` and `ExceptT ε m` directly, with a failure contributing zero,
in place of core's lift through `m`. `vcgen` then steps such a program itself, but not its run. -/
noncomputable scoped instance (priority := 1100) instWP [LawfulMonad m] :
    Std.WP.WPMonad m ENNReal EStack⟨⟩ :=
  MAlgOrdered.toWPMonad

/-- The expectation reading as a `WP (m α)` instance. While the scope is open, it takes priority
over core's direct `WP` instances for concrete monads. -/
noncomputable scoped instance (priority := 1100) wpInst {α : Type} :
    WP (m α) α ENNReal EStack⟨⟩ :=
  MAlgOrdered.toWP α

variable {m} {α : Type}

/-- The expectation algebra sends `mx : m ℝ≥0∞` to the integral of its output value. -/
@[simp]
theorem μ_eq_lintegral (mx : m ENNReal) :
    MAlgOrdered.μ mx = ∫⁻ x, x ∂(evalDist mx) := rfl

/-- The weakest precondition of `post` is the integral of the identity against the output measure
of `post <$> mx`. This form needs no measurable space on `α`. -/
theorem wp_eq_lintegral_map [LawfulMonad m] (mx : m α) (post : α → ENNReal) :
    wp mx post Lean.Order.bot = ∫⁻ y, y ∂(evalDist (post <$> mx)) := by
  rw [MAlgOrdered.toWP_wp, μ_eq_lintegral, bind_pure_comp]

/-- Pointwise comparison of postconditions is understood by generalized congruence. -/
@[gcongr low]
theorem wp_mono (mx : m α) {f g : α → ENNReal} (hfg : ∀ x, f x ≤ g x) :
    wp mx f Lean.Order.bot ≤ wp mx g Lean.Order.bot := by
  simpa only [MAlgOrdered.toWP_wp] using MAlgOrdered.μ_bind_pure_mono mx hfg

/-- The weakest precondition of a measurable postcondition is its integral against the output
measure. -/
theorem wp_eq_lintegral [MeasurableSpace α] (mx : m α) (post : α → ENNReal)
    (hpost : Measurable post) : wp mx post Lean.Order.bot = ∫⁻ x, post x ∂(evalDist mx) := by
  have hf : Measurable (fun x ↦ (evalDist (pure (post x) : m ENNReal))) := by
    simpa only [evalDist_pure, Function.comp_def] using Measure.measurable_dirac.comp hpost
  rw [MAlgOrdered.toWP_wp, μ_eq_lintegral,
    lintegral_evalDist_bind mx (fun x ↦ pure (post x)) hf (g := fun y ↦ y) measurable_id]
  simp

/-- The weakest precondition of any postcondition is its integral against the output measure in
the discrete measurable space, where every function is measurable. -/
theorem wp_eq_lintegral_top (mx : m α) (post : α → ENNReal) :
    wp mx post Lean.Order.bot = ∫⁻ x, post x ∂(@evalDist m _ α ⊤ mx) :=
  @wp_eq_lintegral m _ _ _ α ⊤ mx post measurable_from_top

/-- A constant postcondition `c` has weakest precondition `c` times the success mass of `mx`. -/
@[simp]
theorem wp_const [MeasurableSpace α] (mx : m α) (c : ENNReal)
    (epost : EStack⟨⟩ := Lean.Order.bot) :
    wp mx (fun _ ↦ c) epost = c * (evalDist mx) Set.univ := by
  change wp mx (fun _ ↦ c) Lean.Order.bot = _
  rw [wp_eq_lintegral mx _ measurable_const, lintegral_const]

/-- When no computation of `m` loses mass, a constant postcondition is its own weakest
precondition. -/
@[simp]
theorem wp_const_of_lossless [LosslessEvalDistSemantics m] (mx : m α) (c : ENNReal)
    (epost : EStack⟨⟩ := Lean.Order.bot) : wp mx (fun _ ↦ c) epost = c := by
  let _ : MeasurableSpace α := ⊤
  rw [wp_const, evalDist_apply_univ_of_lossless, mul_one]

/-- Expectation is additive in the postcondition. -/
theorem wp_add (mx : m α) (f g : α → ENNReal) :
    wp mx (fun x ↦ f x + g x) Lean.Order.bot = wp mx f Lean.Order.bot + wp mx g Lean.Order.bot := by
  simp only [wp_eq_lintegral_top]
  exact @lintegral_add_left α ⊤ _ f measurable_from_top g

/-- Scaling the postcondition scales its expectation. -/
theorem wp_const_mul (mx : m α) (c : ENNReal) (f : α → ENNReal) :
    wp mx (fun x ↦ c * f x) Lean.Order.bot = c * wp mx f Lean.Order.bot := by
  simp only [wp_eq_lintegral_top]
  exact @lintegral_const_mul α ⊤ _ c f measurable_from_top

/-- The expectation of a finite sum of postconditions is the sum of their expectations. -/
theorem wp_finsetSum {κ : Type*} (mx : m α) (s : Finset κ) (f : κ → α → ENNReal) :
    wp mx (fun x ↦ ∑ i ∈ s, f i x) Lean.Order.bot = ∑ i ∈ s, wp mx (f i) Lean.Order.bot := by
  simp only [wp_eq_lintegral_top]
  exact @lintegral_finsetSum α _ ⊤ _ s f fun _ _ ↦ measurable_from_top

/-- Monotone convergence for weakest preconditions. -/
theorem wp_iSup (mx : m α) (f : ℕ → α → ENNReal) (hf : Monotone f) :
    wp mx (fun x ↦ ⨆ n, f n x) Lean.Order.bot = ⨆ n, wp mx (f n) Lean.Order.bot := by
  simp only [wp_eq_lintegral_top]
  exact @lintegral_iSup α ⊤ _ f (fun _ ↦ measurable_from_top) hf

/-- Postconditions compared at almost every output, in any measurable space on the outputs, have
comparable weakest preconditions. -/
theorem wp_mono_ae [MeasurableSpace α] (mx : m α) {f g : α → ENNReal}
    (hfg : ∀ᵐ x ∂(evalDist mx), f x ≤ g x) : wp mx f Lean.Order.bot ≤ wp mx g Lean.Order.bot := by
  rw [← evalDist_trim le_top] at hfg
  simp only [wp_eq_lintegral_top]
  exact @lintegral_mono_ae α ⊤ _ _ _ (ae_of_ae_trim le_top hfg)

/-- A postcondition bounded by `c` at almost every output has weakest precondition at most `c`
times the success mass. -/
theorem wp_le_mul_mass [MeasurableSpace α] (mx : m α) {post : α → ENNReal} {c : ENNReal}
    (hpost : ∀ᵐ x ∂(evalDist mx), post x ≤ c) :
    wp mx post Lean.Order.bot ≤ c * (evalDist mx) Set.univ :=
  (wp_mono_ae mx hpost).trans_eq (wp_const mx c)

/-- A postcondition bounded by `c` at almost every output has weakest precondition at most `c`. -/
theorem wp_le_const [MeasurableSpace α] (mx : m α) {post : α → ENNReal} {c : ENNReal}
    (hpost : ∀ᵐ x ∂(evalDist mx), post x ≤ c) : wp mx post Lean.Order.bot ≤ c :=
  (wp_le_mul_mass mx hpost).trans <|
    (mul_le_mul' le_rfl (evalDist_apply_univ_le_one mx)).trans_eq (mul_one c)

/-- An a.e. bound `f ≤ c + g` gives `wp mx f ≤ c * (evalDist mx) Set.univ + wp mx g`. The
constant is scaled by the success mass, which is below one when `mx` fails with positive
probability. -/
theorem wp_le_const_mul_mass_add [MeasurableSpace α] (mx : m α) {f g : α → ENNReal} {c : ENNReal}
    (hfg : ∀ᵐ x ∂(evalDist mx), f x ≤ c + g x) :
    wp mx f Lean.Order.bot ≤ c * (evalDist mx) Set.univ + wp mx g Lean.Order.bot :=
  (wp_mono_ae mx hfg).trans_eq <| by rw [wp_add, wp_const]

/-! ## Events -/

/-- The probability of an event is the expectation of its indicator. -/
@[wp_eval low]
theorem prEvent_eq_wp (mx : m Prop) :
    prEvent mx = wp mx (Set.indicator {True} 1) Lean.Order.bot := by
  rw [prEvent_def, wp_eq_lintegral mx _ (measurable_one.indicator (measurableSet_singleton True)),
    lintegral_indicator_one (measurableSet_singleton True)]

/-- A lower bound on the probability of an event is a core triple. -/
@[wp_goal low]
theorem le_prEvent_iff_triple (mx : m Prop) (r : ℝ≥0∞) :
    r ≤ prEvent mx ↔ Triple mx r (Set.indicator {True} 1) Lean.Order.bot := by
  rw [prEvent_eq_wp, Triple.iff]
  rfl

/-- An event is certain exactly when a core triple holds with precondition `1`. A computation that
fails with positive probability satisfies neither side. -/
@[wp_goal low]
theorem prEvent_eq_one_iff_triple (mx : m Prop) :
    prEvent mx = 1 ↔ Triple mx 1 (Set.indicator {True} 1) Lean.Order.bot := by
  rw [← le_prEvent_iff_triple]
  exact ⟨fun h => h.ge, fun h => le_antisymm (prEvent_le_one _) h⟩

end Lower
end ExpectationWP

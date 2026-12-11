/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.WP

/-!
# Expectations through a lazily sampled random oracle

A random oracle answers each query with a uniform bit, independently at each point, and gives the
same answer when a point is queried again. A lazy implementation flips a coin the first time a
point is queried, records the bit in a cache, and replays the bit afterwards. Its answers depend on
the cache, so a second query at a point is not a fresh coin flip.

This tutorial computes expectations of programs run through the lazy oracle, under the expectation
reading of free programs (`open scoped PFunctor.FreeM.Expectation`). The oracle is a handler into
`StateT Cache (FreeM Coin)`, which core reads over assertions on the cache.
`PFunctor.FreeM.wp_run_liftM_eq_wpFold` turns the expectation of a run into a fold of the oracle's
spec `PFunctor.OpSpec.ofHandler lazy` over the source program. The fold uses one rule per query,
read at the cache before that query. A query that hits the cache replays its bit, and a query that
misses averages over both bits, recording each one. Two queries at the same point agree with
probability one, and two queries at different points agree with probability one half.

## Main definitions

* `PolyFunExamples.LazyRandomOracle.lazy`: the lazy oracle, a stateful handler that replays cached
  bits and flips a coin on a miss.
* `PolyFunExamples.LazyRandomOracle.agree`: two queries, returning whether their answers agree.

## Main statements

* `PolyFunExamples.LazyRandomOracle.ofHandler_lazy`: the rule for one query, read at the cache
  before it.
* `PolyFunExamples.LazyRandomOracle.wp_run_agree_self`,
  `PolyFunExamples.LazyRandomOracle.wp_run_agree_of_ne`: the probabilities that two queries agree.
-/

@[expose] public section

namespace PolyFunExamples.LazyRandomOracle

open MeasureTheory ProbabilityTheory Std.WP PFunctor FreeM
open scoped ENNReal PFunctor.FreeM.Expectation

/-! ## The oracle -/

/-- The oracle's interface: a query at a natural number, answered by a bit. -/
abbrev Oracle : PFunctor.{0, 0} := ⟨ℕ, fun _ => Bool⟩

/-- The sampler's interface: one coin flip, answered by a bit. -/
abbrev Coin : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Fair coin flips: the uniform answer measure on bits. The expectation reading of `FreeM Coin`
uses it. -/
noncomputable instance : Coin.AnswerMeasure := .uniformOfFiniteNonempty Coin

/-- The expectation of a fair coin flip is the average over both bits. -/
theorem lintegral_coin (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂AnswerMeasure.toMeasure (P := Coin) () = 2⁻¹ * f true + 2⁻¹ * f false := by
  change ∫⁻ b, f b ∂uniformOn Set.univ = _
  rw [lintegral_fintype, Fintype.sum_bool, uniformOn_univ, uniformOn_univ]
  simp [mul_comm]

/-- The oracle's state: the bit recorded at each point, or `none` at a point not yet queried. -/
abbrev Cache := ℕ → Option Bool

/-- The cache before any query. -/
def Cache.empty : Cache := fun _ => none

/-- The lazy oracle. A query at `i` reads the cache. If it holds a bit at `i`, the query returns
that bit and leaves the cache unchanged. Otherwise the query flips a coin, records the bit at `i`,
and returns it. -/
@[simps]
def lazy : Handler.Stateful (FreeM Coin) Cache Oracle where
  toFun i := do
    match (← get) i with
    | some b => pure b
    | none =>
      let b ← StateT.lift (FreeM.lift (P := Coin) ())
      modify (Function.update · i (some b))
      pure b

/-! ## The rule for one query

The oracle's spec at a query is core's weakest precondition of its step (`OpSpec.ofHandler_apply`).
Under core's `StateT` reading of the expectation reading of `FreeM Coin`, `wp (lazy i) k ⊥ c` is
the expectation of the continuation `k` after a query at `i` from the cache `c`. The continuation
reads the answer and the next cache. The rule follows from core's `StateT.wp_apply_eq`, its
equations for `StateT.run`, and the exact `wp` equations of the expectation reading. -/

/-- **The rule for one query.** If the cache holds `b` at `i`, a query at `i` continues at `b` with
the cache unchanged. If it holds nothing at `i`, the query averages its continuation over both
bits, each recorded at `i`. -/
theorem ofHandler_lazy (i : ℕ) (k : Bool → Cache → ℝ≥0∞) (c : Cache) :
    OpSpec.ofHandler lazy i k c =
      match c i with
      | some b => k b c
      | none => 2⁻¹ * k true (Function.update c i (some true)) +
          2⁻¹ * k false (Function.update c i (some false)) := by
  cases hc : c i with
  | some b => simp [lazy, hc, ExactWPMonad.wp_pure]
  | none =>
    simp only [OpSpec.ofHandler_apply, StateT.wp_apply_eq, lazy, hc, StateT.run_bind,
      StateT.run_get, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
      ExactWPMonad.wp_bind, ExactWPMonad.wp_pure, Expectation.wp_lift (P := Coin)]
    exact lintegral_coin _

/-! ## Two queries -/

/-- Query the oracle at `i`, then at `j`, and return whether the two answers agree. -/
def agree (i j : ℕ) : FreeM Oracle Bool := do
  let b ← FreeM.lift (P := Oracle) i
  let c ← FreeM.lift (P := Oracle) j
  pure (b == c)

/-- The indicator of `true`, so that its expectation is the probability of `true`. -/
def ind (b : Bool) : ℝ≥0∞ := if b then 1 else 0

/-- **Repeated queries agree.** Run from the empty cache, two queries at the same point agree with
probability one: the first misses, and the second replays its bit. -/
theorem wp_run_agree_self (i : ℕ) :
    wp (((agree i i).liftM lazy).run Cache.empty) (fun z => ind z.1) Lean.Order.bot = 1 := by
  rw [wp_run_liftM_eq_wpFold (post := fun r _ => ind r)]
  simp only [agree, wpFold_bind, wpFold_lift, wpFold_pure, ofHandler_lazy,
    Cache.empty, Function.update_self]
  simp [ind, ENNReal.inv_two_add_inv_two]

/-- **Queries at different points are independent.** Run from the empty cache, two queries at
different points agree with probability one half: both miss, and their coin flips are
independent. -/
theorem wp_run_agree_of_ne {i j : ℕ} (hij : i ≠ j) :
    wp (((agree i j).liftM lazy).run Cache.empty) (fun z => ind z.1) Lean.Order.bot = 2⁻¹ := by
  rw [wp_run_liftM_eq_wpFold (post := fun r _ => ind r)]
  simp only [agree, wpFold_bind, wpFold_lift, wpFold_pure, ofHandler_lazy,
    Cache.empty, Function.update_of_ne hij.symm]
  simp [ind, ← mul_add, ENNReal.inv_two_add_inv_two]

end PolyFunExamples.LazyRandomOracle

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Domain.Measure.EvalDist

/-!
# Measure semantics of monads

Regression tests for `EvalDistSemantics` and its laws over an abstract lawful monad, over the
deterministic carriers `Id`, `Option` and `Except`, and over partial results read through
`Option`. They cover event and failure probabilities, the lossless mixin, and instances at
universes above `Type`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PolyFunTest.Probability.EvalDist

/-!
## Deterministic carriers

`simp` computes the output measure of `pure`, `failure` and `Except.error` on `Id`, `Option` and
`Except`: a Dirac measure or zero. These checks fail if a carrier's `evalDist` lemmas leave the
simp set.
-/

example (x : ℕ) : evalDist (pure x : Id ℕ) = Measure.dirac x := by simp

example (x : ℕ) : evalDist (pure x : Option ℕ) = Measure.dirac x := by simp

example : evalDist (failure : Option ℕ) = 0 := by simp

example : evalDist (Except.error "boom" : Except String ℕ) = 0 := by simp

/-! ## A lawful monad

Over an abstract lawful semantics, `simp` closes the structural failure and event laws. -/

section generic

variable {m : Type → Type} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {α β : Type}

example (x : α) : prFail (pure x : m α) = 0 := by simp

example (f : α → β) (mx : m α) : prFail (f <$> mx) = prFail mx := by simp

example (mx : m α) : prEvent ((fun _ ↦ True) <$> mx) + prFail mx = 1 := by simp

example (mx : m α) : prEvent ((fun _ ↦ False) <$> mx) = 0 := by simp

example (mx : m α) (p : α → Prop) : prEvent (p <$> mx) ≤ 1 := by simp

end generic

/-!
## Events

`simp` evaluates true and false events on concrete `Option` and `Except` programs. On an abstract
`Option` program it must apply `prEvent_false` before it rewrites `<$>` to `Option.map`, so that
check fails if `prEvent_false` loses its `simp↓ high` form.
-/

example : prEvent ((fun n ↦ n = 2) <$> (some 2 : Option ℕ)) = 1 := by simp

example : prEvent ((fun n ↦ n = 2) <$> (Except.ok 3 : Except String ℕ)) = 0 := by simp

example (mx : Option ℕ) : prEvent ((fun _ ↦ False) <$> mx) = 0 := by simp

-- Control: after `<$>` is rewritten to `Option.map`, `prEvent_false` does not match as a `simp`
-- lemma. `exact` still closes the goal, because the two spellings are defeq.
example (mx : Option ℕ) : prEvent ((fun _ ↦ False) <$> mx) = 0 := by
  simp only [Option.map_eq_map]
  fail_if_success simp only [prEvent_false]
  exact prEvent_false mx

/-!
## Partial results

Read through `toOption`, a partial value has a Dirac output measure and bottom has zero mass. These
checks fail if the `DomainResult` simp lemmas stop firing.
-/

example : evalDist (DomainResult.value 3 : DomainResult String ℕ).toOption = Measure.dirac 3 := by
  simp

example : evalDist (⊥ : DomainResult String ℕ).toOption = 0 := by simp

/-! ## Universes

The deterministic instances name the universe of their results, so they apply above `Type`. -/

example : LawfulEvalDistSemantics Option.{1} := inferInstance

example : LawfulEvalDistSemantics (Except.{0, 1} String) := inferInstance

example : LawfulEvalDistSemantics (Except.{1, 0} (ULift.{1} String)) := inferInstance

example {α : Type 1} [MeasurableSpace α] (x : α) : evalDist (some x) = Measure.dirac x :=
  Option.evalDist_some x

example {α : Type 1} (x : α) : prFail (pure x : Id α) = 0 := prFail_eq_zero_of_lossless _

end PolyFunTest.Probability.EvalDist

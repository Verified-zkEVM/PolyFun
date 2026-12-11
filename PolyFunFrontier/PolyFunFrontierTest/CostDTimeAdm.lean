/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.IPFunctor.Scoped.CostD.Realization
public import PolyFunFrontierTest.CostDLoop
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
import PolyFun.IPFunctor.Scoped.CostD.Unfold
import CslibFrontier.Tactic.PolyTime

/-!
# Arrows admissible at a constant time are strict PPT

Words with one primitive, the first bit of a word (`List.take 1`), priced at one unit, with free
steps and no calls. The arrow `fun x => pure (x.take 1)` is realized by the term `firstBit x` at
time `1` (`firstBitRealizer`). The length of the result is at most the price, so the price
hypothesis holds at the constant `0`, and `TimeRealizer.isPPTOn` makes the arrow strict PPT, with
words in `encBits` (`firstBit_isPPTOn`). The realizer that `TimeRealizer.bind` builds for `pure`
followed by the first bit, a `letE` whose body is renamed under its binder, is strict PPT too
(`pure_bind_firstBit_isPPTOn`).

The examples fail if `TimeRealizer.isPPTOn` gains a hypothesis that an arrow applying a primitive at
a constant time cannot meet, such as a step price of at least one, or if a realizer built by the
graded laws leaves the fragment that the theorem accepts.

The loops `iter k (λ s. s) x` with literal counts `k` and a step at one unit are realizers at the
times `k`, with no single time for all of them
(`PolyFunTest.CostDTimeAdm.not_exists_grade_loopLit`). The one loop `iter n (λ s. s) x` that reads
`n` as its counter costs `n` (`costUnder_eval_loopCounter`) and is strict PPT with unary counters,
by `isPPTOn_den_of_costUnder_le` with the bound `n` (`loopCounter_isPPTOn`). This example fails if
that theorem stops accepting a bound that grows with the counter, or if the cost of a loop stops
counting its rounds.
-/

public section

namespace PolyFunFrontierTest.CostDTimeAdm

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor PFunctor.StepClass
  Turing.MultiTapeTM PolyFunFrontierTest.CostDLoop
open Cslib.Probability (IsPPTOn)

/-- The first bit of a word, as a word. -/
@[expose] def firstBit (x : List Bool) : List Bool := x.take 1

/-- Words, with the first bit as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => firstBit x

/-- Free steps, and the first bit at one unit. -/
@[expose] def price : Price words ℕ∞ := Price.ofBase 0 fun _ _ => 1

/-- The term `firstBit x`, in the context of one word. -/
@[expose] def firstBitTerm : Tm (noCalls words) [.base ()] (.base ()) :=
  Tm.prim (E := noCalls words) (a := .base ()) (b := .base ()) () (Tm.var .zero)

/-- The term `firstBit x` realizes the first bit at time `1`. -/
@[expose] def firstBitRealizer :
    TimeRealizer (E := noCalls words) price (fun _ => 0) (fun _ _ => True)
      (a := .base ()) (b := .base ()) 1 fun x => pure (firstBit x) where
  body := firstBitTerm
  firstOrder := by unfold firstBitTerm; exact .prim _ (.var _)
  cost_le x := by
    rw [firstBitTerm, Tm.eval_prim, Tm.eval_var, pure_bind, costUnder_tick_bind,
      FreeM.costUnder_pure, add_zero]
    rfl
  den_eq _ := rfl

/-- The first bit is polynomial-time. -/
theorem firstBit_polyTime : ComputableInPolyTime firstBit encBits encBits := by
  unfold firstBit
  polytime

theorem length_firstBit_le (x : List Bool) :
    ((encBits (firstBit x)).length : ℕ∞) ≤ price.prim (a := .base ()) (b := .base ()) () x + 0 := by
  change (((x.take 1).length : ℕ) : ℕ∞) ≤ 1 + 0
  rw [add_zero, Nat.cast_le_one, List.length_take]
  exact min_le_left _ _

theorem firstBit_isPPTOn :
    IsPPTOn encBits encBits fun x =>
      (pure (firstBit x) : PFunctor.FreeM (noCalls words).toPFunctor _).liftM (noHandler words) :=
  firstBitRealizer.isPPTOn (fun _ => encBits) (noHandler words) (fun _ _ _ => trivial)
    (fun e => e.elim) (fun p _ => Ground.BasePrim.elim (fun _ _ _ => firstBit_polyTime) p)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, length_firstBit_le⟩) p) fun e => e.elim

theorem pure_bind_firstBit_isPPTOn :
    IsPPTOn encBits encBits fun x =>
      (pure x >>= fun y => pure (firstBit y) :
        PFunctor.FreeM (noCalls words).toPFunctor _).liftM (noHandler words) :=
  ((TimeRealizer.pure price (fun _ => 0) (fun _ _ => True) (.base ())).bind firstBitRealizer
    (k := 0) le_rfl).isPPTOn (fun _ => encBits) (noHandler words) (fun _ _ _ => trivial)
    (fun e => e.elim) (fun p _ => Ground.BasePrim.elim (fun _ _ _ => firstBit_polyTime) p)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, length_firstBit_le⟩) p) fun e => e.elim

/-! ## One loop over its counter -/

/-- A step at one unit, and the first bit at one unit. -/
@[expose] def unitPrice : Price words ℕ∞ := Price.ofBase 1 fun _ _ => 1

/-- `iter n (λ s. s) x`, with the count `n` read from the counter. -/
@[expose] def loopCounter : Tm (noCalls words) [.nat, .base ()] (.base ()) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.var .zero)) (Tm.var (.succ .zero))

theorem costUnder_iterT_pure {c : Ty words.G}
    (i : Val words (Ticked (noCalls words).toPFunctor ℕ∞) c) (n : ℕ) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft fun _ _ => True)
      (iterT (Runner.timed (noCalls words) ℕ∞) unitPrice (fun s => pure s) i n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterT_succ', Runner.timed_step, bind_assoc, costUnder_tick_bind]
    simp only [pure_bind, ih]
    push_cast
    exact add_comm _ _

theorem costUnder_eval_loopCounter (n : ℕ) (x : List Bool) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft fun _ _ => True)
      (loopCounter.eval unitPrice (counterEnv n x)) = n := by
  rw [loopCounter, Tm.eval_iterLam]
  exact costUnder_iterT_pure _ n

theorem loopCounter_isPPTOn :
    IsPPTOn (encPair encUnary encBits) encBits fun p : ℕ × List Bool =>
      (loopCounter.den (counterEnv p.1 p.2)).liftM (noHandler words) :=
  isPPTOn_den_of_costUnder_le (fun _ => encBits) isNatRep_encUnary (noHandler words) loopCounter
    (.iterLam trivial (.var _) (.var _) (.var _)) (fun e => e.elim)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => firstBit_polyTime) p) unitPrice (fun _ => 0)
    (.inr fun n => (size_encUnary n).ge)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, length_firstBit_le⟩) p) (fun e => e.elim)
    (bound := fun p => p.1) (PolyBounded.self.mono fun p => by simp; omega)
    fun p => (FreeM.costUnder_mono_allows (fun a _ _ => by cases a <;> trivial) _).trans
      (costUnder_eval_loopCounter p.1 p.2).le

end PolyFunFrontierTest.CostDTimeAdm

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
# Arrows admissible at a polynomial grade are strict PPT

Words with one primitive, doubling (`dup x = x ++ x`), priced at the length of its result, with a
step at one unit and no calls. Words are encoded by `encBits`, so the size of a word under
`encSize` is its length. The arrow `fun x => pure (dup x)` is realized by the term `dup x` at the
grade `dupGrade`, time and size `2 * n` (`dupRealizer`). The price covers the length of the result,
so the price hypothesis holds at the constant `0`, and `GradedRealizer.isPPTOn` makes the arrow
strict PPT (`dup_isPPTOn`). Its results are twice as long as its inputs and so not bounded by any
constant (`not_exists_length_dup_le`). So the hypotheses of `GradedRealizer.isPPTOn` do not force
the results of an arrow to be its input or of bounded length. At a constant time they do, by an
argument about the hypotheses in the module docstring of `CostD/Realization`, not by a theorem.

The realizer of doubling twice that `GradedRealizer.bind` builds is at the grade
`dupGrade + step 1 + dupGrade`, whose time `2 * n + 1 + 2 * (2 * n)` is polynomially bounded by
`SizeGrade.polynomiallyBounded_add_time`, and is strict PPT (`dupTwice_isPPTOn`).

The examples fail if `GradedRealizer.isPPTOn` gains a hypothesis that bounds the time or the
results of an arrow by a constant, or if a realizer built by the law of sequencing leaves the
fragment that the theorem accepts.
-/

public section

namespace PolyFunFrontierTest.CostDGradedTimeAdm

open Complexity IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor PFunctor.StepClass
  Turing.MultiTapeTM PolyFunFrontierTest.CostDLoop
open Cslib.Probability (IsPPTOn)

/-- Doubling a word. -/
@[expose] def dup (x : List Bool) : List Bool :=
  x ++ x

/-- Words, with doubling as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => dup x

/-- A step at one unit, and doubling at the length of its result. -/
@[expose] def price : Price words ℕ∞ :=
  Price.ofBase 1 fun _ x => ((2 * x.length : ℕ) : ℕ∞)

/-- Time and size `2 * n`. -/
@[expose] def dupGrade : SizeGrade ℕ :=
  ⟨fun n => 2 * n, fun n => 2 * n, fun _ _ h => Nat.mul_le_mul_left 2 h,
    fun _ _ h => Nat.mul_le_mul_left 2 h⟩

/-- The term `dup x`, in the context of one word. -/
@[expose] def dupTerm : Tm (noCalls words) [.base ()] (.base ()) :=
  Tm.prim (E := noCalls words) (a := .base ()) (b := .base ()) () (Tm.var .zero)

/-- The term `dup x` realizes doubling at the grade `dupGrade`, with words sized by the length of
their encoding. -/
@[expose] def dupRealizer :
    GradedRealizer (E := noCalls words) (encSize fun _ => encBits) price (fun _ => 0)
      (fun _ _ => True) (a := .base ()) (b := .base ()) dupGrade fun x => pure (dup x) where
  body := dupTerm
  firstOrder := by unfold dupTerm; exact .prim _ (.var _)
  cost_le x := by
    rw [dupTerm, Tm.eval_prim, Tm.eval_var, pure_bind, costUnder_tick_bind,
      FreeM.costUnder_pure, add_zero]
    rfl
  den_eq _ := rfl
  size_le x y hy := by
    rw [FreeM.reachableUnder_pure, Set.mem_singleton_iff] at hy
    subst hy
    change (x ++ x).length ≤ 2 * x.length
    rw [List.length_append]
    omega

/-- Doubling is polynomial-time. -/
theorem dup_polyTime : ComputableInPolyTime dup encBits encBits := by
  unfold dup
  polytime

theorem length_dup_le (x : List Bool) :
    ((encBits (dup x)).length : ℕ∞) ≤ price.prim (a := .base ()) (b := .base ()) () x + 0 := by
  change (((x ++ x).length : ℕ) : ℕ∞) ≤ ((2 * x.length : ℕ) : ℕ∞) + 0
  rw [add_zero, Nat.cast_le, List.length_append]
  omega

theorem polynomiallyBounded_dupGrade_time : Cslib.PolynomiallyBounded dupGrade.time :=
  Cslib.polynomiallyBounded_iff_le.2 ⟨2, 1, fun n => by
    change 2 * n ≤ 2 * (n + 1) ^ 1
    rw [pow_one]
    omega⟩

theorem polynomiallyBounded_dupGrade_size : Cslib.PolynomiallyBounded dupGrade.size :=
  polynomiallyBounded_dupGrade_time

theorem dup_isPPTOn :
    IsPPTOn encBits encBits fun x =>
      (pure (dup x) : PFunctor.FreeM (noCalls words).toPFunctor _).liftM (noHandler words) :=
  dupRealizer.isPPTOn (fun _ => encBits) (noHandler words) polynomiallyBounded_dupGrade_time
    (fun _ _ _ => trivial) (fun e => e.elim)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => dup_polyTime) p)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, length_dup_le⟩) p) fun e => e.elim

/-- No constant bounds the length of a doubled word. -/
theorem not_exists_length_dup_le : ¬ ∃ c : ℕ, ∀ x, (dup x).length ≤ c := by
  rintro ⟨c, hc⟩
  have h := hc (List.replicate (c + 1) true)
  rw [dup, List.length_append, List.length_replicate] at h
  omega

/-! ## Doubling twice -/

theorem dupTwice_isPPTOn :
    IsPPTOn encBits encBits fun x =>
      (pure (dup x) >>= fun y => pure (dup y) :
        PFunctor.FreeM (noCalls words).toPFunctor _).liftM (noHandler words) :=
  (dupRealizer.bind dupRealizer (k := 1) le_rfl).isPPTOn (fun _ => encBits) (noHandler words)
    (SizeGrade.polynomiallyBounded_add_time
      (SizeGrade.polynomiallyBounded_add_time polynomiallyBounded_dupGrade_time
        polynomiallyBounded_dupGrade_size (Cslib.polynomiallyBounded_iff_le.2
          ⟨1, 0, fun _ => le_of_eq (by simp)⟩))
      (SizeGrade.polynomiallyBounded_add_size polynomiallyBounded_dupGrade_size
        (Cslib.polynomiallyBounded_iff_le.2
          ⟨1, 1, fun n => by change n ≤ 1 * (n + 1) ^ 1; rw [pow_one]; omega⟩))
      polynomiallyBounded_dupGrade_time)
    (fun _ _ _ => trivial) (fun e => e.elim)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => dup_polyTime) p)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, length_dup_le⟩) p) fun e => e.elim

end PolyFunFrontierTest.CostDGradedTimeAdm

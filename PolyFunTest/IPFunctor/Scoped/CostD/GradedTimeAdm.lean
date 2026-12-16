/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.GradedTimeAdm
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
import PolyFun.IPFunctor.Scoped.CostD.Unfold

/-!
# Time admissibility at grades: the composite of two doublings

Words with one primitive, doubling (`dup x = x ++ x`), priced at the length of its result, with a
step at one unit and any effect signature. A word has its length as its size. The term `dup x`
realizes doubling at the grade `dupGrade`, time and size `2 * n` (`dupRealizer`), and its cost
is not bounded by a constant (`not_exists_time_dupRealizer`), so no `TimeRealizer` has this term.

The realizer that `GradedRealizer.bind` builds for doubling twice is at the grade
`dupGrade + step 1 + dupGrade`, with time `2 * n + 1 + 2 * (2 * n)`. Its cost equals that time at
every input (`costUnder_eval_dupTwice`): the second doubling runs on a word of length `2 * n`.
Composing the times without the sizes, `2 * n + 1 + 2 * n`, is less than the cost at every
non-empty word (`not_costUnder_eval_dupTwice_le`).

With a sizing that adds one for the tag of a sum (`isSumSize_wordSize`), the coproduct that
`GradedRealizer.mapSum` builds from two realizers of `pure` at a step of one unit costs exactly
the time `max 0 0 + 1` of its grade `case 1 0 0` (`costUnder_eval_pureSum`).

The examples fail if `GradedRealizer.bind` reads the time of the second realizer at the size of the
input instead of the size of the first result, if `GradedRealizer.bind` or `GradedRealizer.mapSum`
drops the step of its `letE` or `case`, or if the evaluator stops charging a primitive its price.
-/

public section

namespace PolyFunTest.CostDGradedTimeAdm

open Complexity IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor

/-- Doubling a word. -/
@[expose] def dup (x : List Bool) : List Bool :=
  x ++ x

/-- Words, with doubling as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => dup x

/-- A step at one unit, and doubling at the length of its result. -/
@[expose] def price : Price words ℕ∞ :=
  Price.ofBase 1 fun _ x => ((2 * x.length : ℕ) : ℕ∞)

/-- The length of a word; a pair has the sum of the sizes of its components, and a value of a sum
the size of its payload plus one. -/
@[expose] def wordSize : (a : FOTy words.G) → a.den words.den → ℕ
  | .base _, x => x.length
  | .unit, _ => 0
  | .prod a b, x => wordSize a x.1 + wordSize b x.2
  | .sum a _, .inl x => wordSize a x + 1
  | .sum _ b, .inr y => wordSize b y + 1

theorem isSumSize_wordSize : IsSumSize wordSize where
  le_inl _ _ _ := Nat.le_succ _
  inl_le _ _ _ := le_rfl
  le_inr _ _ _ := Nat.le_succ _
  inr_le _ _ _ := le_rfl

/-- Time and size `2 * n`. -/
@[expose] def dupGrade : SizeGrade ℕ :=
  ⟨fun n => 2 * n, fun n => 2 * n, fun _ _ h => Nat.mul_le_mul_left 2 h,
    fun _ _ h => Nat.mul_le_mul_left 2 h⟩

variable {E : Effect words} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop}

/-- The term `dup x`, in the context of one word. -/
@[expose] def dupTerm : Tm E [.base ()] (.base ()) :=
  Tm.prim (E := E) (a := .base ()) (b := .base ()) () (Tm.var .zero)

theorem costUnder_eval_dupTerm (x : List Bool) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((dupTerm (E := E)).eval price (inputEnv (B := words) (a := .base ()) x)) =
        ((2 * x.length : ℕ) : ℕ∞) := by
  rw [dupTerm, Tm.eval_prim, Tm.eval_var, pure_bind, costUnder_tick_bind, FreeM.costUnder_pure,
    add_zero]
  rfl

/-- The term `dup x` realizes doubling at the grade `dupGrade`. -/
@[expose] def dupRealizer :
    GradedRealizer (E := E) wordSize price q allows (a := .base ()) (b := .base ()) dupGrade
      fun x => pure (dup x) where
  body := dupTerm
  firstOrder := by unfold dupTerm; exact .prim _ (.var _)
  cost_le x := (costUnder_eval_dupTerm x).le
  den_eq _ := rfl
  size_le x y hy := by
    rw [FreeM.reachableUnder_pure, Set.mem_singleton_iff] at hy
    subst hy
    change (x ++ x).length ≤ 2 * x.length
    rw [List.length_append]
    omega

/-- No constant bounds the cost of `dupRealizer`. -/
theorem not_exists_time_dupRealizer :
    ¬ ∃ n : ℕ, ∀ x, FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((dupRealizer (E := E) (q := q) (allows := allows)).body.eval price
        (inputEnv (B := words) (a := .base ()) x)) ≤ n := by
  rintro ⟨n, hn⟩
  have h := hn (List.replicate (n + 1) true)
  rw [dupRealizer, costUnder_eval_dupTerm, Nat.cast_le, List.length_replicate] at h
  omega

/-! ## Doubling twice -/

/-- The realizer of doubling twice that `GradedRealizer.bind` builds, at the grade
`dupGrade + step 1 + dupGrade`. -/
@[expose] def dupTwice :
    GradedRealizer (E := E) wordSize price q allows (a := .base ()) (b := .base ())
      (dupGrade + SizeGrade.step 1 + dupGrade) fun x => pure (dup x) >>= fun y => pure (dup y) :=
  dupRealizer.bind dupRealizer le_rfl

/-- Doubling twice costs the time of its grade: the first doubling, the step, and the second
doubling at the length `2 * n` of the first result. -/
theorem costUnder_eval_dupTwice (x : List Bool) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((dupTwice (E := E) (q := q) (allows := allows)).body.eval price
        (inputEnv (B := words) (a := .base ()) x)) =
      (((dupGrade + SizeGrade.step 1 + dupGrade).time x.length : ℕ) : ℕ∞) := by
  change FreeM.costUnder _ _ (Tm.eval price (Tm.letE dupTerm (dupTerm.rename _)) _) = _
  rw [Tm.eval_letE, dupTerm, Tm.eval_prim, Tm.eval_var, pure_bind, bind_assoc,
    costUnder_tick_bind, pure_bind, costUnder_tick_bind, Tm.eval_rename,
    rename_appendLeft_cons_eq_inputEnv, ← dupTerm, costUnder_eval_dupTerm]
  change ((2 * x.length : ℕ) : ℕ∞) + (1 + ((2 * (x ++ x).length : ℕ) : ℕ∞)) =
    ((2 * x.length + 1 + 2 * (2 * x.length) : ℕ) : ℕ∞)
  rw [List.length_append]
  exact_mod_cast (by omega : 2 * x.length + (1 + 2 * (x.length + x.length)) =
    2 * x.length + 1 + 2 * (2 * x.length))

/-- Composing the times without the sizes bounds less than doubling twice costs, at every non-empty
word: the second doubling runs on a word twice as long as the input. -/
theorem not_costUnder_eval_dupTwice_le (x : List Bool) (hx : x ≠ []) :
    ¬ FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((dupTwice (E := E) (q := q) (allows := allows)).body.eval price
        (inputEnv (B := words) (a := .base ()) x)) ≤
      ((dupGrade.time x.length + 1 + dupGrade.time x.length : ℕ) : ℕ∞) := by
  rw [costUnder_eval_dupTwice, Nat.cast_le]
  have := List.length_pos_iff.2 hx
  change ¬ 2 * x.length + 1 + 2 * (2 * x.length) ≤ 2 * x.length + 1 + 2 * x.length
  omega

/-! ## The step of a coproduct -/

/-- The realizer that `GradedRealizer.mapSum` builds from two realizers of `pure`, at the grade
`case 1 0 0`, whose time is `max 0 0 + 1`. -/
@[expose] def pureSum :
    GradedRealizer (E := E) wordSize price q allows (a := .sum (.base ()) (.base ()))
      (b := .sum (.base ()) (.base ())) (SizeGrade.case 1 0 0)
      (Sum.elim (fun x => Sum.inl <$> pure x) fun y => Sum.inr <$> pure y) :=
  (GradedRealizer.pure wordSize price q allows (.base ())).mapSum isSumSize_wordSize
    (GradedRealizer.pure wordSize price q allows (.base ())) le_rfl

/-- The coproduct of two realizers of `pure` costs exactly the step of its `case`, so the `+ k` in
the time of `SizeGrade.case` is attained. -/
theorem costUnder_eval_pureSum (x : List Bool ⊕ List Bool) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((pureSum (E := E) (q := q) (allows := allows)).body.eval price
        (inputEnv (B := words) (a := .sum (.base ()) (.base ())) x)) =
      (((SizeGrade.case 1 0 0).time (wordSize (.sum (.base ()) (.base ())) x) : ℕ) : ℕ∞) := by
  change FreeM.costUnder _ _ (Tm.eval price (Tm.case (Tm.var .zero) (Tm.inl _) (Tm.inr _)) _) = _
  rw [Tm.eval_case, Tm.eval_var, pure_bind, costUnder_tick_bind]
  rcases x with y | y
  · change _ + FreeM.costUnder _ _ (Tm.eval price (Tm.inl _) _) = _
    rw [Tm.eval_inl, Tm.eval_rename]
    simp only [GradedRealizer.pure, Tm.eval_var, pure_bind, FreeM.costUnder_pure, add_zero]
    rfl
  · change _ + FreeM.costUnder _ _ (Tm.eval price (Tm.inr _) _) = _
    rw [Tm.eval_inr, Tm.eval_rename]
    simp only [GradedRealizer.pure, Tm.eval_var, pure_bind, FreeM.costUnder_pure, add_zero]
    rfl

end PolyFunTest.CostDGradedTimeAdm

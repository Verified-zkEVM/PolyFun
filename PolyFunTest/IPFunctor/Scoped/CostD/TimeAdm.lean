/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.TimeAdm
public import PolyFun.IPFunctor.Scoped.CostD.TimeAdmGrading
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
import PolyFun.IPFunctor.Scoped.CostD.Unfold

/-!
# Time admissibility over D: grades at their edges

Over any ground and any effect signature, with a step at one unit:

* the composite of two realizers of `pure` costs exactly the step of its `letE`, so the grade
  `0 + 1 + 0` of `TimeRealizer.bind` is attained and its step term cannot be dropped
  (`costUnder_eval_bind_pure`). The test fails if the composite's realizer stops paying for the
  step that binds the first result, or if the law's grade omits it;
* the loop `iter k (λ s. s) x` with the literal count `k` realizes `pure` at time `k` and costs
  exactly `k` at every input (`costUnder_eval_loopLit`, `loopLitRealizer`), so the family of these
  realizers, one for each `k`, has no single time grade (`not_exists_grade_loopLit`). Each member
  is admissible at its own constant; the family is not admissible at one constant through these
  realizers. The test fails if `TimeAdm` stops grading each realizer by its own cost, for example
  if the evaluator stopped charging the rounds of a loop;
* the gradings `timeAdmGrading`, `sizedTimeAdmGrading` and `gradedTimeAdmGrading` have the units
  and overheads that their docstrings state (`unit_overhead_timeAdmGrading`), so at a step of one
  unit the overhead `1` of `timeAdmGrading` is the cost of the composite above. The test fails if a
  grading changes its unit or overhead while its laws still hold.
-/

public section

namespace PolyFunTest.CostDTimeAdm

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor

variable {B : Ground.{0}} {E : Effect B} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop}

/-- A step at one unit, and every primitive free. -/
@[expose] def unitStep (B : Ground.{0}) : Price B ℕ∞ := ⟨1, fun _ _ => 0⟩

/-! ## The step of a composite -/

theorem costUnder_eval_bind_pure (a : FOTy B.G) (x : a.den B.den) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      (((TimeRealizer.pure (unitStep B) q allows a).bind
        (TimeRealizer.pure (unitStep B) q allows a) le_rfl).body.eval (unitStep B)
          (inputEnv x)) = 1 := by
  change FreeM.costUnder _ _
    (Tm.eval (unitStep B) (Tm.letE (Tm.var .zero) (Tm.var .zero)) (inputEnv x)) = 1
  rw [Tm.eval_letE, Tm.eval_var, pure_bind, costUnder_tick_bind, Tm.eval_var,
    FreeM.costUnder_pure, add_zero]
  rfl

/-! ## A family of loops with growing counts -/

/-- `iter k (λ s. s) x`: `k` rounds of the identity from the input. -/
@[expose] def loopLit (g : B.G) (k : ℕ) : Tm E [(FOTy.base g).toTy] (FOTy.base g).toTy :=
  Tm.iter (Tm.natLit k) (Tm.lam (Tm.var .zero)) (Tm.var .zero)

theorem costUnder_iterT_pure {c : Ty B.G} (i : Val B (Ticked E.toPFunctor ℕ∞) c) (k : ℕ) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      (iterT (Runner.timed E ℕ∞) (unitStep B) (fun s => pure s) i k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterT_succ', Runner.timed_step, bind_assoc, costUnder_tick_bind]
    simp only [pure_bind, ih]
    push_cast
    exact add_comm _ _

theorem costUnder_eval_loopLit (g : B.G) (k : ℕ) (x : B.den g) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((loopLit (E := E) g k).eval (unitStep B) (inputEnv (a := .base g) x)) = k := by
  rw [loopLit, Tm.eval_iterLam]
  exact costUnder_iterT_pure _ k

/-- The loop with the literal count `k` realizes `pure` at time `k`. -/
@[expose] def loopLitRealizer (g : B.G) (k : ℕ) :
    TimeRealizer (unitStep B) q allows (a := .base g) (b := .base g) k
      fun x => (pure x : PFunctor.FreeM E.toPFunctor (B.den g)) where
  body := loopLit g k
  firstOrder := .iterLam trivial (.natLit k) (.var _) (.var _)
  cost_le x := (costUnder_eval_loopLit g k x).le
  den_eq x := by
    rw [loopLit, Tm.den_iterLam]
    change (fun v => v) <$> Nat.iterateM k (fun v => pure v) x = pure x
    rw [id_map']
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.iterateM_succ, ih, pure_bind]

/-- No single time bounds the realizers of the family at an input. -/
theorem not_exists_grade_loopLit (g : B.G) (x : B.den g) :
    ¬ ∃ n : ℕ, ∀ k, FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((loopLitRealizer (E := E) (q := q) (allows := allows) g k).body.eval (unitStep B)
        (inputEnv (a := .base g) x)) ≤ n := by
  rintro ⟨n, hn⟩
  have h := hn (n + 1)
  rw [loopLitRealizer, costUnder_eval_loopLit, Nat.cast_le] at h
  omega

/-! ## The gradings -/

/-- The identities have grade `0`, `(0, 1)` and `0`, and a composite adds `k`, `(k, 1)` and
`SizeGrade.step k`. -/
theorem unit_overhead_timeAdmGrading (sz : (a : FOTy B.G) → a.den B.den → ℕ) {k : ℕ}
    (hk : (unitStep B).step ≤ k) :
    (timeAdmGrading (E := E) (unitStep B) q allows hk).unit = 0 ∧
      (timeAdmGrading (E := E) (unitStep B) q allows hk).overhead = k ∧
      (sizedTimeAdmGrading (E := E) (unitStep B) q allows hk).unit = (0, 1) ∧
      (sizedTimeAdmGrading (E := E) (unitStep B) q allows hk).overhead = (k, 1) ∧
      (gradedTimeAdmGrading (E := E) sz (unitStep B) q allows hk).unit = 0 ∧
      (gradedTimeAdmGrading (E := E) sz (unitStep B) q allows hk).overhead =
        Complexity.SizeGrade.step k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end PolyFunTest.CostDTimeAdm

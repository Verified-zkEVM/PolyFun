/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFunFrontier.IPFunctor.Scoped.CostD.Realization
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge

/-!
# A loop of one primitive in the cost language D

The regressions `CostDCompile` and `CostDArith` share these terms. Over any ground `B`, `noCalls B`
is the effect with no operations, and `noHandler B` is its handler. For a primitive `p` from a
ground code to itself, `loop p` is the first-order term `iter n (λ s. p s) x` (`loop_firstOrder`).
It makes no calls, and along any answers it costs the step and the price of `p` at the state in
each round: `∑ i < n, (π.step + π.prim p ((B.apply p)^[i] x))` (`costUnder_eval_loop`).
-/

public section

namespace PolyFunFrontierTest.CostDLoop

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor

variable (B : Ground.{0})

/-- No operations. -/
abbrev noCalls : Effect B where
  E := Empty
  dom e := e.elim
  cod e := e.elim

/-- The handler of no operations. -/
@[expose] def noHandler : Handler Cslib.ProbComp (noCalls B).toPFunctor :=
  ⟨fun x => Empty.elim x.1⟩

variable {B} {E : Effect B} {g : B.G}

/-- `iter n (λ s. p s) x`, for a primitive `p` from a ground code to itself. -/
@[expose] def loop (p : B.Prim (.base g) (.base g)) : Tm E [.nat, .base g] (.base g) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.prim p (Tm.var .zero))) (Tm.var (.succ .zero))

theorem loop_firstOrder (p : B.Prim (.base g) (.base g)) : (loop (E := E) p).FirstOrder := by
  unfold loop
  exact .iterLam trivial (.var _) (.prim _ (.var _)) (.var _)

/-- The ticked body of the loop: the price of `p` at the state, then `p` of the state. -/
@[expose] def loopStep (π : Price B ℕ∞) (p : B.Prim (.base g) (.base g)) (s : B.den g) :
    PFunctor.FreeM (Ticked E.toPFunctor ℕ∞) (B.den g) :=
  tick (π.prim p s) >>= fun _ => pure (B.apply p s)

theorem costUnder_iterT_loopStep_bind (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) (π : Price B ℕ∞)
    (p : B.Prim (.base g) (.base g)) (x : B.den g) (n : ℕ) {β : Type}
    (k : B.den g → PFunctor.FreeM (Ticked E.toPFunctor ℕ∞) β) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
        (iterT (Runner.timed E ℕ∞) π (c := .base g) (loopStep π p) x n >>= k) =
      (∑ i ∈ Finset.range n, (π.step + π.prim p ((B.apply p)^[i] x))) +
        FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (k ((B.apply p)^[n] x)) := by
  induction n generalizing k with
  | zero => simp [iterT]
  | succ n ih =>
    simp only [iterT, bind_assoc]
    rw [ih]
    change _ + FreeM.costUnder _ _ (tick π.step >>= fun _ => (tick (π.prim p _) >>= fun _ =>
      pure _) >>= k) = _
    rw [costUnder_tick_bind, bind_assoc, costUnder_tick_bind, pure_bind,
      Function.iterate_succ_apply', Finset.sum_range_succ]
    ring

/-- The tick cost of a loop of one primitive, along any answers of the calls, of which it makes
none: each round costs the step and the price of the primitive at the state. -/
theorem costUnder_eval_loop (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) (π : Price B ℕ∞)
    (p : B.Prim (.base g) (.base g)) (n : ℕ) (x : B.den g) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((loop (E := E) p).eval π (counterEnv n x)) =
      ∑ i ∈ Finset.range n, (π.step + π.prim p ((B.apply p)^[i] x)) := by
  have h : (loop (E := E) p).eval π (counterEnv n x) =
      iterT (Runner.timed E ℕ∞) π (c := .base g) (loopStep π p) x n >>= pure := by
    rw [bind_pure]
    rfl
  rw [h, costUnder_iterT_loopStep_bind, FreeM.costUnder_pure, add_zero]

end PolyFunFrontierTest.CostDLoop

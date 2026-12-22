/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Dynamical.DynComputation.Pause

/-!
# Pausing a bounded machine through ordinary imports

The bodies of `PFunctor.DynSystem.DynComputation.runUntil`,
`PFunctor.DynSystem.DynComputation.resume` and `PFunctor.DynSystem.DynComputation.forkUntil` are
public, and the first examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose interface lives in `Type`: pausing and
resuming is the bounded run, the forking bound for a bounded machine, and the state behind each
cursor of a bounded run.
-/

universe u uA uB uα uβ

namespace PolyFunTest.ModuleAPI.DynComputationPause

open PFunctor PFunctor.DynSystem MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} (M : DynComputation.{u} p α β)

example (stop : ℕ → M.State → Bool) (fuel used : ℕ) (state : M.State)
    (h : stop used state = true) :
    M.runUntil stop (fuel + 1) used state = FreeM.pure (.paused (state, fuel + 1)) := by
  simp only [DynComputation.runUntil, h, ↓reduceIte]

example (outcome : Option β) : M.resume (.done outcome) = FreeM.pure outcome :=
  rfl

example (state : M.State) (fuel : ℕ) : M.resume (.paused (state, fuel)) = M.unroll fuel state :=
  rfl

example (stop : ℕ → M.State → Bool) (fuel : ℕ) (state : M.State) :
    M.forkUntil stop fuel state = (M.runUntil stop fuel 0 state).bind fun t =>
      (M.resume t).bind fun y₁ => FreeM.map (fun y₂ => (t, y₁, y₂)) (M.resume t) :=
  rfl

end Bodies

/-! ## An interface in `Type` -/

section Consumer

variable {p : PFunctor.{0, 0}} {α β : Type} (M : DynComputation.{0} p α β)

example (stop : ℕ → M.State → Bool) (fuel used : ℕ) (state : M.State) :
    (M.runUntil stop fuel used state).bind M.resume = M.unroll fuel state :=
  M.runUntil_bind_resume stop fuel used state

example [∀ a, MeasurableSpace (p.B a)] (ν : (a : p.A) → Measure (p.B a))
    [∀ a, IsSubprobabilityMeasure (ν a)] (stop : ℕ → M.State → Bool) (fuel : ℕ)
    (state : M.State) (post : Option β → ℝ≥0∞) :
    FreeM.wpFold (OpSpec.lintegral ν) (M.unroll fuel state) post ^ 2 ≤
      FreeM.wpFold (OpSpec.lintegral ν) (M.forkUntil stop fuel state)
        fun z => post z.2.1 * post z.2.2 :=
  M.sq_wpFold_lintegral_unroll_le_forkUntil ν stop fuel state post

example {x r : FreeM p (Option β)} (spine : FreeM.Cursor.Spine x r) (fuel : ℕ) (state : M.State)
    (hx : x = M.unroll fuel state) :
    ∃ state', M.ReachableUnder (fun _ _ => True) state state' ∧ spine.length ≤ fuel ∧
      r = M.unroll (fuel - spine.length) state' :=
  M.exists_residual_eq_unroll spine fuel state hx

end Consumer

end PolyFunTest.ModuleAPI.DynComputationPause

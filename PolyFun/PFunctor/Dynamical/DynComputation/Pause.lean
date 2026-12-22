/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.Resumable
public import PolyFun.PFunctor.Free.Measure.Fork

/-!
# Pausing a bounded machine, resuming it, and forking it

A machine run for at most `fuel` queries is the program `M.unroll fuel state`. This module pauses
that run where a rule holds of the number of queries made and the state reached, and resumes it
from the state where it paused. A pause is a `PFunctor.DynSystem.DynComputation.Chunk` that keeps
the fuel left; `PFunctor.DynSystem.DynComputation.unrollChunk` pauses where the fuel runs out
instead. Pausing and then resuming is the run itself (`runUntil_bind_resume`): saving a
machine's state and restoring it later loses nothing.

So a fork of a machine runs it to a pause and resumes twice from the saved state, and its
forking bound is one application of the bound for two completions of a shared program
(`sq_wpFold_lintegral_unroll_le_forkUntil`).

Conversely, a position in the program of a bounded run is a pause of the machine: every cursor of
`M.unroll fuel state` leaves the run from a state reachable from `state`, with the fuel that is
left (`exists_residual_eq_unroll`). Cutting the program at the first cursor of a given depth, with
`PFunctor.FreeM.takeUntil`, is pausing the machine after that many queries
(`map_residual_takeUntil_unroll`).

## Main definitions

* `PFunctor.DynSystem.DynComputation.runUntil`: run until a rule holds, for at most `fuel`
  queries, returning an outcome or the state and fuel where the run paused.
* `PFunctor.DynSystem.DynComputation.resume`: resume a paused run.
* `PFunctor.DynSystem.DynComputation.forkUntil`: run until a rule holds and resume twice.

## Main statements

* `PFunctor.DynSystem.DynComputation.runUntil_bind_resume`: pausing and resuming is the run.
* `PFunctor.DynSystem.DynComputation.sq_wpFold_lintegral_unroll_le_forkUntil`: the forking bound
  for a bounded machine.
* `PFunctor.DynSystem.DynComputation.exists_residual_eq_unroll`: the program left at a cursor of a
  bounded run is the run from a reachable state.
* `PFunctor.DynSystem.DynComputation.map_residual_takeUntil_unroll`: a cut of a bounded run at a
  depth is a pause of the machine at that depth.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u uA uB uα uβ

namespace PFunctor.DynSystem.DynComputation

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} (M : DynComputation.{u} p α β)

/-! ## Pausing and resuming -/

/-- Run the machine from `state` with `fuel` queries left and `used` made, until `stop` holds of
the number of queries made and the state reached. The result is a `Chunk`: `done` of the outcome
of the bounded run when it ends first (`some` of a returned value, or `none` when the fuel runs
out at a query), or `paused` at the state and the fuel left where the run paused. -/
@[expose]
def runUntil (stop : ℕ → M.State → Bool) :
    ℕ → ℕ → M.State → FreeM p (Chunk (M.State × ℕ) (Option β))
  | 0, used, state =>
      if stop used state then FreeM.pure (.paused (state, 0))
      else match M.view state with
        | .inl value => FreeM.pure (.done (some value))
        | .inr _ => FreeM.pure (.done none)
  | fuel + 1, used, state =>
      if stop used state then FreeM.pure (.paused (state, fuel + 1))
      else match M.view state with
        | .inl value => FreeM.pure (.done (some value))
        | .inr ⟨position, next⟩ =>
            FreeM.liftBind position fun direction => runUntil stop fuel (used + 1) (next direction)

/-- Resume a paused run: an outcome is kept, and a paused state runs with the fuel left. -/
@[expose]
def resume : Chunk (M.State × ℕ) (Option β) → FreeM p (Option β)
  | .done outcome => FreeM.pure outcome
  | .paused (state, fuel) => M.unroll fuel state

/-- **Saving and restoring a state loses nothing.** Running the machine until a rule holds and
resuming from where it paused is the bounded run. -/
theorem runUntil_bind_resume (stop : ℕ → M.State → Bool) :
    ∀ (fuel used : ℕ) (state : M.State),
      (M.runUntil stop fuel used state).bind M.resume = M.unroll fuel state := by
  intro fuel
  induction fuel with
  | zero =>
      intro used state
      by_cases hs : stop used state
      · rw [runUntil, ite_eq_left hs]
        rfl
      · rw [runUntil, ite_eq_right hs]
        rcases hv : M.view state with value | ⟨position, next⟩
        · rw [M.unroll_return 0 state value hv]
          rfl
        · rw [M.unroll_query_zero state position next hv]
          rfl
  | succ fuel ih =>
      intro used state
      by_cases hs : stop used state
      · rw [runUntil, ite_eq_left hs]
        rfl
      · rw [runUntil, ite_eq_right hs]
        rcases hv : M.view state with value | ⟨position, next⟩
        · rw [M.unroll_return (fuel + 1) state value hv]
          rfl
        · rw [M.unroll_query_succ fuel state position next hv]
          exact congrArg (FreeM.liftBind position) (funext fun direction =>
            ih (used + 1) (next direction))

/-- Run the machine until `stop` holds, then resume twice from where it paused. The result is the
pause and the outcomes of the two resumed runs. -/
@[expose]
def forkUntil (stop : ℕ → M.State → Bool) (fuel : ℕ) (state : M.State) :
    FreeM p (Chunk (M.State × ℕ) (Option β) × Option β × Option β) :=
  (M.runUntil stop fuel 0 state).bind fun t =>
    (M.resume t).bind fun y₁ => FreeM.map (fun y₂ => (t, y₁, y₂)) (M.resume t)

/-! ## The forking bound for a bounded machine -/

section Fork

variable [∀ a, MeasurableSpace (p.B a)] (ν : (a : p.A) → Measure (p.B a))
  [∀ a, IsSubprobabilityMeasure (ν a)]

/-- **The forking bound for a bounded machine.** Under answer measures of total mass at most one,
the square of the value of a bounded run is at most the value of the product over the fork that
pauses where `stop` holds and resumes twice from the saved state. -/
theorem sq_wpFold_lintegral_unroll_le_forkUntil (stop : ℕ → M.State → Bool) (fuel : ℕ)
    (state : M.State) (post : Option β → ℝ≥0∞) :
    FreeM.wpFold (OpSpec.lintegral ν) (M.unroll fuel state) post ^ 2 ≤
      FreeM.wpFold (OpSpec.lintegral ν) (M.forkUntil stop fuel state)
        fun z => post z.2.1 * post z.2.2 := by
  rw [← M.runUntil_bind_resume stop fuel 0 state, FreeM.wpFold_bind']
  refine (FreeM.sq_wpFold_lintegral_le_completions ν _ M.resume M.resume (fun _ => post)
    (fun _ => post) (fun t => FreeM.wpFold (OpSpec.lintegral ν) (M.resume t) post)
    (fun _ => rfl) (fun _ => rfl)).trans_eq ?_
  rw [forkUntil, FreeM.wpFold_bind']
  refine congrArg _ (funext fun t => ?_)
  rw [FreeM.wpFold_bind']
  refine congrArg _ (funext fun y₁ => ?_)
  rw [FreeM.wpFold_map']

end Fork

/-! ## Positions in a bounded run -/

/-- **A position in a bounded run is a pause of the machine.** The program left at a cursor of
`M.unroll fuel state` is the run, with the fuel left, from a state that `state` reaches. -/
theorem exists_residual_eq_unroll {x r : FreeM p (Option β)} (spine : FreeM.Cursor.Spine x r) :
    ∀ (fuel : ℕ) (state : M.State), x = M.unroll fuel state →
      ∃ state', M.ReachableUnder (fun _ _ => True) state state' ∧ spine.length ≤ fuel ∧
        r = M.unroll (fuel - spine.length) state' := by
  induction spine with
  | root x =>
      intro fuel state hx
      exact ⟨state, .refl state, Nat.zero_le _, by simpa using hx⟩
  | @down a next residual answer tail ih =>
      intro fuel state hx
      rcases hv : M.view state with value | ⟨position, next'⟩
      · rw [M.unroll_return fuel state value hv] at hx
        exact absurd hx (by simp)
      rcases fuel with _ | fuel
      · rw [M.unroll_query_zero state position next' hv] at hx
        exact absurd hx (by simp)
      rw [M.unroll_query_succ fuel state position next' hv] at hx
      obtain ⟨rfl, hnext⟩ := (FreeM.liftBind_inj _ _ _ _).1 hx
      obtain ⟨state', hreach, hlen, hr⟩ := ih fuel (next' answer) (congrFun hnext answer)
      refine ⟨state', .step hv answer trivial hreach, ?_, ?_⟩
      · rw [FreeM.Cursor.Spine.length_down]
        omega
      · rw [FreeM.Cursor.Spine.length_down, Nat.add_sub_add_right]
        exact hr

/-- **A cut of a bounded run at a depth is a pause of the machine at that depth.** Cutting
`M.unroll fuel state` at the first cursor of depth `n - used` and keeping what is left gives the
run until `used` queries reach `n`, resumed from where it paused. -/
theorem map_residual_takeUntil_unroll (n : ℕ) :
    ∀ (fuel used : ℕ) (state : M.State) (x : FreeM p (Option β)), x = M.unroll fuel state →
      FreeM.map FreeM.Cursor.residual (FreeM.takeUntil x fun c => decide (n ≤ used + c.length)) =
        FreeM.map M.resume (M.runUntil (fun used _ => decide (n ≤ used)) fuel used state) := by
  have hpos : ∀ (fuel used : ℕ) (state : M.State) (x : FreeM p (Option β)),
      x = M.unroll fuel state → n ≤ used →
      FreeM.map FreeM.Cursor.residual (FreeM.takeUntil x fun c => decide (n ≤ used + c.length)) =
        FreeM.map M.resume (M.runUntil (fun used _ => decide (n ≤ used)) fuel used state) := by
    intro fuel used state x hx hs
    have hroot : (FreeM.takeUntil x fun c => decide (n ≤ used + c.length)) =
        FreeM.pure (FreeM.Cursor.root x) := by
      cases x with
      | pure => rfl
      | liftBind => exact FreeM.takeUntil_liftBind_of_stop (by simpa using hs)
    rw [hroot]
    cases fuel <;> rw [runUntil, ite_eq_left (decide_eq_true hs)] <;> subst hx <;> rfl
  intro fuel
  induction fuel with
  | zero =>
      intro used state x hx
      by_cases hs : n ≤ used
      · exact hpos 0 used state x hx hs
      rw [runUntil, ite_eq_right (by simpa using hs)]
      rcases hv : M.view state with value | ⟨position, next⟩
      · rw [M.unroll_return 0 state value hv] at hx
        subst hx
        rfl
      · rw [M.unroll_query_zero state position next hv] at hx
        subst hx
        rfl
  | succ fuel ih =>
      intro used state x hx
      by_cases hs : n ≤ used
      · exact hpos (fuel + 1) used state x hx hs
      rw [runUntil, ite_eq_right (by simpa using hs)]
      rcases hv : M.view state with value | ⟨position, next⟩
      · rw [M.unroll_return (fuel + 1) state value hv] at hx
        subst hx
        rfl
      · rw [M.unroll_query_succ fuel state position next hv] at hx
        subst hx
        rw [FreeM.takeUntil_liftBind_of_not_stop (by simpa using hs)]
        refine congrArg (FreeM.liftBind position) (funext fun direction => ?_)
        rw [FreeM.map_map]
        have hstop : ∀ c : FreeM.Cursor (M.unroll fuel (next direction)),
            used + (FreeM.Cursor.down (next := fun d => M.unroll fuel (next d)) direction
              c).length = used + 1 + c.length := fun c => by
          rw [FreeM.Cursor.length_down]
          omega
        simp only [hstop]
        exact ih (used + 1) (next direction) _ rfl

/-- The cursor form of `exists_residual_eq_unroll`. -/
theorem exists_cursor_residual_eq_unroll (fuel : ℕ) (state : M.State)
    (cursor : FreeM.Cursor (M.unroll fuel state)) :
    ∃ state', M.ReachableUnder (fun _ _ => True) state state' ∧ cursor.length ≤ fuel ∧
      cursor.residual = M.unroll (fuel - cursor.length) state' :=
  M.exists_residual_eq_unroll cursor.spine fuel state rfl

end PFunctor.DynSystem.DynComputation

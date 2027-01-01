/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Bound
public import PolyFun.PFunctor.Free.Resumption

/-!
# Finite truncation of resumptions

`Resumption.truncate k computation` unfolds a possibly infinite resumption through at most `k`
visible-query layers and returns a bounded-depth free program with an optional result. A return
consumes no fuel and gives `some` of the result. A query at zero fuel truncates to a `none` leaf,
a *cutoff*. Every answered query consumes one unit of fuel. Truncation reduces statements about
resumptions to statements about depth-bounded free programs.

The main characterization says that truncation returns `some` throughout
exactly for well-founded programs whose resumption is the original computation and
whose every branch contains at most `k` queries.

## Main definitions

* `PFunctor.Resumption.truncate`: keep at most `k` queries on each branch of a resumption.

## Main statements

* `PFunctor.Resumption.isTotalRollBound_truncate`: no branch of a truncation is deeper than its
  fuel.
* `PFunctor.Resumption.truncate_eq_map_some_iff`: truncation has no cutoff exactly when the
  resumption embeds a well-founded program with at most `k` queries on each branch.
* `PFunctor.Resumption.truncate_eq_map_some_of_le`: once truncation recovers a program, more fuel
  recovers the same program.
-/

@[expose] public section

universe uA uB uβ

namespace PFunctor.Resumption

variable {p : PFunctor.{uA, uB}} {β : Type uβ}

/-- Keep at most `k` visible queries on each branch of a resumption. Returning consumes no fuel
and gives a `some` leaf. A query at zero fuel becomes a `none` leaf. -/
def truncate : ℕ → Resumption p β → FreeM p (Option β)
  | 0, computation =>
      match dest computation with
      | Sum.inl result => FreeM.pure (some result)
      | Sum.inr _ => FreeM.pure none
  | k + 1, computation =>
      match dest computation with
      | Sum.inl result => FreeM.pure (some result)
      | Sum.inr ⟨position, next⟩ =>
          FreeM.liftBind position fun direction => truncate k (next direction)

theorem truncate_zero (computation : Resumption p β) :
    truncate 0 computation = match dest computation with
      | Sum.inl result => FreeM.pure (some result)
      | Sum.inr _ => FreeM.pure none := rfl

theorem truncate_succ (k : ℕ) (computation : Resumption p β) :
    truncate (k + 1) computation = match dest computation with
      | Sum.inl result => FreeM.pure (some result)
      | Sum.inr ⟨position, next⟩ =>
          FreeM.liftBind position fun direction => truncate k (next direction) := rfl

@[simp] theorem truncate_pure (k : ℕ) (result : β) :
    truncate k (pure (p := p) result) = FreeM.pure (some result) := by
  cases k <;> rfl

@[simp] theorem truncate_query_zero (position : p.A) (next : p.B position → Resumption p β) :
    truncate 0 (query position next) = FreeM.pure none := rfl

@[simp] theorem truncate_query_succ (k : ℕ) (position : p.A)
    (next : p.B position → Resumption p β) :
    truncate (k + 1) (query position next) =
      FreeM.liftBind position fun direction => truncate k (next direction) := rfl

/-- Truncation never constructs a branch deeper than its fuel. -/
theorem isTotalRollBound_truncate (k : ℕ) (computation : Resumption p β) :
    (truncate k computation).IsTotalRollBound k := by
  induction k generalizing computation with
  | zero =>
      rw [truncate_zero]
      cases dest computation <;> simp
  | succ k ih =>
      rw [truncate_succ]
      rcases dest computation with result | ⟨position, next⟩
      · simp
      · exact (FreeM.isTotalRollBound_liftBind_iff ..).2
          ⟨k.succ_pos, fun direction => ih (next direction)⟩

/-- Truncation succeeds with exactly the option-lift of `program` iff the
resumption is that well-founded program's embedding and every branch of the program
fits within the fuel budget. -/
theorem truncate_eq_map_some_iff (k : ℕ) (computation : Resumption p β) (program : FreeM p β) :
    truncate k computation = FreeM.map some program ↔
      computation = FreeM.toResumption program ∧
        program.IsTotalRollBound k := by
  induction program using FreeM.induction generalizing k computation with
  | pure value =>
      refine ⟨fun h => ?_, fun ⟨h, _⟩ => h ▸ truncate_pure k value⟩
      rcases hdest : dest computation with result | ⟨position, next⟩
      · obtain rfl : result = value := by cases k <;> simpa [truncate, hdest] using h
        exact ⟨eq_of_dest_eq hdest, by simp⟩
      · cases k <;> simp [truncate, hdest] at h
  | lift_bind position next ih =>
      rw [FreeM.isTotalRollBound_lift_bind_iff]
      constructor
      · intro h
        rcases hdest : dest computation with result | ⟨position', next'⟩
        · cases k <;> rw [truncate, hdest] at h <;> cases h
        · obtain rfl : computation = query position' next' := eq_of_dest_eq hdest
          cases k with
          | zero => cases h
          | succ k =>
              injection h with hposition hnext
              subst position'
              have hbranch (direction : p.B position) :=
                (ih direction k (next' direction)).1 (congrFun (eq_of_heq hnext) direction)
              exact ⟨congrArg (query position) (funext fun direction => (hbranch direction).1),
                k.succ_pos, fun direction => (hbranch direction).2⟩
      · rintro ⟨rfl, hpos, hbound⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        exact congrArg (FreeM.liftBind position) (funext fun direction =>
          (ih direction k _).2 ⟨rfl, hbound direction⟩)

/-- A well-founded program fitting within `k` is recovered exactly by truncating its
resumption embedding. -/
theorem truncate_toResumption_eq_map_some {program : FreeM p β} {k : ℕ}
    (hbound : program.IsTotalRollBound k) :
    truncate k (FreeM.toResumption program) = FreeM.map some program :=
  (truncate_eq_map_some_iff k _ program).2 ⟨rfl, hbound⟩

/-- Once truncation has recovered a well-founded program, any larger fuel budget
recovers the same program. This is the valid monotonicity law; raw truncations
need not be equal before all cutoff leaves disappear. -/
theorem truncate_eq_map_some_of_le {j k : ℕ} {computation : Resumption p β} {program : FreeM p β}
    (htruncate : truncate j computation = FreeM.map some program) (hjk : j ≤ k) :
    truncate k computation = FreeM.map some program :=
  let ⟨h, hbound⟩ := (truncate_eq_map_some_iff j computation program).1 htruncate
  (truncate_eq_map_some_iff k computation program).2 ⟨h, hbound.mono hjk⟩

end PFunctor.Resumption

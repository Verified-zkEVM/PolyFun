/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

/-!
# Run equations for `StateT`

Core's `StateT.run_*` lemmas compute the run of each monadic operation from an initial state.
This file adds the run of `getModify` and of a conditional between two state computations.
The lemmas belong beside `StateT.run_modify` in core's `Init/Control/Lawful/Instances.lean`.
-/

public section

universe u v

namespace StateT

variable {m : Type u → Type v} {α σ : Type u}

/-- Running `getModify f` returns the incoming state and installs its image under `f`. -/
theorem run_getModify [Monad m] (f : σ → σ) (s : σ) :
    (getModify f : StateT σ m σ).run s = pure (s, f s) := rfl

/-- Running a conditional runs the state computation that the guard selects. -/
theorem run_ite (p : Prop) [Decidable p] (x y : StateT σ m α) (s : σ) :
    (if p then x else y).run s = if p then x.run s else y.run s := by
  split <;> rfl

/-- Running a dependent conditional runs the selected branch on the proof of its guard. -/
theorem run_dite (p : Prop) [Decidable p] (x : p → StateT σ m α) (y : ¬p → StateT σ m α)
    (s : σ) :
    (if h : p then x h else y h).run s = if h : p then (x h).run s else (y h).run s := by
  split <;> rfl

end StateT

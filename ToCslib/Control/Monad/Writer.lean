/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Control.Monad.Writer

/-!
# Run equations for `WriterT`

Running a conditional between two writer computations runs the branch that the guard selects,
with its log. The lemmas belong beside `WriterT.run_bind` in Mathlib's
`Mathlib/Control/Monad/Writer.lean`.
-/

public section

universe u v

namespace WriterT

variable {m : Type u → Type v} {α ω : Type u}

/-- Running a conditional runs the writer computation that the guard selects. -/
theorem run_ite (p : Prop) [Decidable p] (x y : WriterT ω m α) :
    (if p then x else y).run = if p then x.run else y.run := by
  split <;> rfl

/-- Running a dependent conditional runs the selected branch on the proof of its guard. -/
theorem run_dite (p : Prop) [Decidable p] (x : p → WriterT ω m α) (y : ¬p → WriterT ω m α) :
    (if h : p then x h else y h).run = if h : p then (x h).run else (y h).run := by
  split <;> rfl

end WriterT

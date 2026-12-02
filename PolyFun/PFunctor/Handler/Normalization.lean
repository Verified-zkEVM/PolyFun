/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import Mathlib.Control.Monad.Writer
public import PolyFun.PFunctor.Handler.Normalization.Attr

/-!
# Handler normalization

This file registers the equations of the `handler_nf` simp set, which is declared in
`PolyFun/PFunctor/Handler/Normalization/Attr.lean`. The set unfolds one structural layer of a
free or stateful handler computation: it rewrites `FreeM.liftM`,
`PFunctor.Handler.Stateful.run`, and the standard `StateT` and `WriterT`
run operations, without importing a tactic framework.

Use `simp only [handler_nf]` when a proof needs a stable, explicit handler
normal form. Another file can add equations for its own handler combinators with
`attribute [handler_nf]`.
-/

@[expose] public section

universe u v

variable {m : Type u → Type v} {α σ ω : Type u}

/-- Return the incoming state and install its image under the update. -/
@[handler_nf] theorem StateT.run_getModify [Monad m] (f : σ → σ) (s : σ) :
    (getModify f : StateT σ m σ).run s = pure (s, f s) := rfl

/-- Running a conditional selects the corresponding state computation. -/
@[handler_nf] theorem StateT.run_ite_apply (p : Prop) [Decidable p] (x y : StateT σ m α) (s : σ) :
    (if p then x else y).run s = if p then x.run s else y.run s := by
  split <;> rfl

/-- Running a dependent conditional supplies the guard proof to the selected branch. -/
@[handler_nf] theorem StateT.run_dite_apply (p : Prop) [Decidable p]
    (x : p → StateT σ m α) (y : ¬p → StateT σ m α) (s : σ) :
    (if h : p then x h else y h).run s = if h : p then (x h).run s else (y h).run s := by
  split <;> rfl

/-- Running a conditional selects its branch with its log. -/
@[handler_nf] theorem WriterT.run_ite (p : Prop) [Decidable p] (x y : WriterT ω m α) :
    (if p then x else y).run = if p then x.run else y.run := by
  split <;> rfl

/-- Running a dependent conditional selects its branch with its log. -/
@[handler_nf] theorem WriterT.run_dite (p : Prop) [Decidable p]
    (x : p → WriterT ω m α) (y : ¬p → WriterT ω m α) :
    (if h : p then x h else y h).run = if h : p then (x h).run else (y h).run := by
  split <;> rfl

attribute [handler_nf]
  pure_bind
  map_pure
  StateT.run_modify
  StateT.run_map
  StateT.run_seq
  StateT.run_lift
  PFunctor.FreeM.liftM_pure
  PFunctor.FreeM.liftM_lift_bind
  PFunctor.FreeM.liftM_bind
  PFunctor.FreeM.liftM_lift
  PFunctor.Handler.Stateful.run_pure
  PFunctor.Handler.Stateful.run_lift
  PFunctor.Handler.Stateful.run_liftBind
  PFunctor.Handler.Stateful.run_bind
  PFunctor.Handler.Stateful.reindex_apply
  StateT.run_bind
  StateT.run_get
  StateT.run_set
  StateT.run_modifyGet
  StateT.run_pure
  StateT.run_monadLift
  WriterT.run_bind
  WriterT.run_map
  WriterT.run_liftM
  WriterT.run_pure
  WriterT.run_tell

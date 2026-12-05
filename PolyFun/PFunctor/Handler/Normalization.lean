/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Handler.Normalization.Attr
public import ToCslib.Control.Monad.StateT
public import ToCslib.Control.Monad.Writer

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

attribute [handler_nf]
  pure_bind
  map_pure
  StateT.run_modify
  StateT.run_map
  StateT.run_seq
  StateT.run_lift
  StateT.run_getModify
  StateT.run_ite
  StateT.run_dite
  WriterT.run_ite
  WriterT.run_dite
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

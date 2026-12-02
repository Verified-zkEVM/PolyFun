/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Instrumentation
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.Control.Monad.Hom.Writer

/-!
# Trace erasure for free handler interpretation

This file shows that forgetting the writer log of an instrumented handler recovers the
uninstrumented run of a free program through `FreeM.liftM`. The writer handlers, such as
`PFunctor.Handler.withTraceAppend`, are defined in `PolyFun/PFunctor/Handler/Instrumentation.lean`.

The writer erasure map `WriterT.eraseHom`, in `PolyFun/Control/Monad/Hom/Writer.lean`, commutes
with pure and bind for the chosen log operations. Naturality of the universal fold therefore
lifts the one-operation erasure law to every free program.

## Main statements

* `PFunctor.Handler.fst_map_run_liftM_withTraceAppend`: erasing the trace of `withTraceAppend`
  recovers the uninstrumented fold.
* `PFunctor.Handler.fst_map_run_liftM_writerT`: erasing the log of any handler into a writer runs
  the handler with its logs forgotten.
-/

public section

universe u v uA

namespace PFunctor.Handler

variable {p : PFunctor.{uA, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
  {ω α : Type u} [EmptyCollection ω] [Append ω]

/-- Erasing response-dependent trace output recovers the uninstrumented fold. -/
theorem fst_map_run_liftM_withTraceAppend (handler : Handler m p)
    (trace : (a : p.A) → p.B a → ω) (program : FreeM p α) :
    Prod.fst <$> (FreeM.liftM (handler.withTraceAppend trace) program).run =
      FreeM.liftM handler program := by
  change WriterT.eraseHom (∅ : ω) (· ++ ·)
    (FreeM.liftM (handler.withTraceAppend trace) program) = _
  rw [FreeM.liftM_natural]
  congr 1
  funext operation
  simp [withTraceAppend_apply]

/-- Forgetting the log of any handler into a writer recovers the run of the handler with its logs
forgotten. -/
theorem fst_map_run_liftM_writerT {w : Type u} [Monoid w] (h : Handler (WriterT w m) p)
    (x : FreeM p α) :
    Prod.fst <$> (x.liftM h).run = x.liftM fun a => Prod.fst <$> (h a).run :=
  FreeM.liftM_natural h (WriterT.eraseHom (1 : w) (· * ·)) x

end PFunctor.Handler

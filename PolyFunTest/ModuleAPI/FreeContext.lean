/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Context

/-!
# Contexts of free programs through ordinary imports

The bodies of `PFunctor.FreeM.Context.plug` and `PFunctor.FreeM.Cursor.Spine.toContext` are
public. The first examples need them: one builds a cursor whose type mentions a plugged program,
and one reads the context of a cursor by `rfl`.

The bodies of `PFunctor.FreeM.Cursor.Spine.cast`, `PFunctor.FreeM.Context.toSpine`,
`PFunctor.FreeM.Cursor.Spine.equivContext` and `PFunctor.FreeM.Context.sigmaCursorEquiv` are not
public. The last examples fail if one of them becomes public. Each is closed by the public
equation of its definition: by `simp` for the transport and the two equivalences, and by
`PFunctor.FreeM.Context.toContext_toSpine` itself for the cursor of the empty context, where
`simp` first rewrites the plugged program in the type of the cursor.
-/

universe uA uB v

namespace PolyFunTest.ModuleAPI.FreeContext

open PFunctor PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Public bodies -/

example [∀ a, DecidableEq (P.B a)] (r : FreeM P α) :
    Cursor.Spine (Context.plug ([] : Context P α) r) r :=
  Cursor.Spine.root r

example {a : P.A} {next : P.B a → FreeM P α} {residual : FreeM P α} (answer : P.B a)
    (tail : Cursor.Spine (next answer) residual) :
    (Cursor.Spine.down answer tail).toContext.length = tail.toContext.length + 1 :=
  rfl

/-! ## Bodies that are not public -/

example {program residual : FreeM P α} (spine : Cursor.Spine program residual) :
    spine.cast rfl = spine := by
  fail_if_success rfl
  simp

example [∀ a, DecidableEq (P.B a)] (r : FreeM P α) :
    (Context.toSpine ([] : Context P α) r).toContext = [] := by
  fail_if_success rfl
  exact Context.toContext_toSpine [] r

example [∀ a, DecidableEq (P.B a)] {program residual : FreeM P α}
    (spine : Cursor.Spine program residual) :
    (Cursor.Spine.equivContext program residual spine : Context P α) = spine.toContext := by
  fail_if_success rfl
  simp

example [∀ a, DecidableEq (P.B a)] (x : Σ program : FreeM P α, Cursor program) :
    (Context.sigmaCursorEquiv x).2 = x.2.residual := by
  fail_if_success rfl
  simp

end PolyFunTest.ModuleAPI.FreeContext

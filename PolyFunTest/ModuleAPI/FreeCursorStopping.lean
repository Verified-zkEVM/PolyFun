/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Cursor.Stopping

/-!
# Stopping rules through ordinary imports

The bodies of `PFunctor.FreeM.takeUntil`, `PFunctor.FreeM.Path.cut` and
`PFunctor.FreeM.Cursor.atCall` are public. The first examples evaluate them at a node by `rfl`,
and fail if a body is hidden.

The last examples use the equations of the module in the monadic spelling of a consumer whose
programs and results live in `Type`.
-/

universe uA uB v

namespace PolyFunTest.ModuleAPI.FreeCursorStopping

open PFunctor PFunctor.FreeM

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v}

example (a : P.A) (next : P.B a → FreeM P α) :
    takeUntil (FreeM.liftBind a next) (fun _ => true) =
      FreeM.pure (Cursor.root (FreeM.liftBind a next)) :=
  rfl

example (a : P.A) (next : P.B a → FreeM P α) (answer : P.B a) (path : Path (next answer)) :
    Path.cut (FreeM.liftBind a next) (fun _ => false)
        (⟨answer, path⟩ : Path (FreeM.liftBind a next)) =
      (Path.cut (next answer) (fun _ => false) path).down answer :=
  rfl

example [DecidableEq P.A] (target : P.A) (x : α) :
    Cursor.atCall target 0 (Cursor.root (FreeM.pure x : FreeM P α)) = false :=
  rfl

/-- A common log followed by a request gives a single residual for both paths.
The answers at that request need not differ. -/
example {t : FreeM P α} (p q : Path t) {events s₁ s₂ : List P.Idx} {e : P.Idx}
    (hp : (Path.trace t p).toList = events ++ e :: s₁)
    (hq : (Path.trace t q).toList = events ++ s₂) :
    ∃ c : Cursor t, head? c.residual = some e.1 ∧
      ∃ i j, c.plug i = p ∧ c.plug j = q := by
  obtain ⟨⟨c, i, j⟩, rfl, rfl, rfl⟩ :=
    Path.exists_forked_of_trace_prefix p q (log := events) ⟨_, hp.symm⟩ ⟨_, hq.symm⟩
  exact ⟨c, c.head?_eq_of_trace_plug i hp, i, j, rfl, rfl⟩

end Bodies

/-! ## Monadic spelling -/

section Monadic

variable {P : PFunctor.{0, 0}} {α : Type}

example (program : FreeM P α) (stop : Cursor program → Bool) :
    (do let cursor ← takeUntil program stop; cursor.residual) = program :=
  takeUntil_bind_residual program stop

example (program : FreeM P α) (stop : Cursor program → Bool) :
    withPath program =
      (do let cursor ← takeUntil program stop
          cursor.plug <$> withPath cursor.residual) :=
  withPath_eq_takeUntil_bind program stop

example [DecidableEq P.A] (target : P.A) (next : P.B target → FreeM P α) :
    takeUntil (FreeM.liftBind target next) (Cursor.atCall target 0) =
      pure (Cursor.root (FreeM.liftBind target next)) :=
  takeUntil_liftBind_of_stop (Cursor.atCall_root_self target next)

end Monadic

end PolyFunTest.ModuleAPI.FreeCursorStopping

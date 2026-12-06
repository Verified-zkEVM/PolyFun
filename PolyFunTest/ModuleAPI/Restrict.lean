/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Restrict

/-!
# Restricted programs through ordinary imports

Restricting a program to the allowed answers commutes with `>>=`, and the restricted program can
return exactly the values that are reachable along the allowed answers. The examples check both
from a module that imports them without `import all`, on a program that makes one call answered
by a natural number, where only the answer `0` is allowed.
-/

public section

namespace PolyFunTest.ModuleAPI.Restrict

open PFunctor

example {P : PFunctor} {α β : Type} (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α)
    (f : α → FreeM P β) :
    (x >>= f).restrict allows = x.restrict allows >>= fun a => (f a).restrict allows := by
  simp

/-- One call, answered by a natural number, whose answer is the result. -/
def askOnce : FreeM (Bool y^ ℕ) ℕ := FreeM.lift true

example : MonadAttach.CanReturn (askOnce.restrict fun _ (n : ℕ) => n = 0) 0 := by
  rw [FreeM.canReturn_restrict_iff]
  simp [askOnce]

example : ¬ MonadAttach.CanReturn (askOnce.restrict fun _ (n : ℕ) => n = 0) 1 := by
  rw [FreeM.canReturn_restrict_iff]
  simp [askOnce]

end PolyFunTest.ModuleAPI.Restrict

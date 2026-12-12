/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Control.ForIn
public import ToCslib.Control.Loop.Basic

/-!
# Canaries for effect-free containers

`simp` rewrites `ForIn.toList` of an `Option` or a `Vector` to its `toList`. The generic loop
lemmas find ToCslib's `PureForIn` instance for `Option` and its `PureForIn'` instances for
`Option` and `Vector` from another module; `PolyFunTest/ToCslib/Loop.lean` checks the `PureForIn`
instance for `Vector`. These examples fail if `simp` can no longer rewrite `ForIn.toList` or an
instance stops being visible.
-/

public section

namespace PolyFunTest.ToCslib.HomTransport

/-! ## Effect-free containers -/

example (o : Option Nat) : ForIn.toList o = o.toList := by simp
example (v : Vector Nat 3) : ForIn.toList v = v.toList := by simp

/-- A loop over an `Option` is a fold over its list, through the `PureForIn` instance, even when
the body would stop on a value that the option does not hold. -/
example (o : Option Nat) (h : ∀ a ∈ o, a < 10) :
    Id.run (forIn o 0 fun a b => if a < 10 then pure (.yield (b + a)) else pure (.done 0)) =
      o.toList.foldl (· + ·) 0 := by
  rw [Std.Internal.idRun_forIn_eq_foldl_toList o (· + ·) fun a ha b => by
    simp [h a (by simpa using ha)], Std.Internal.ForIn.toList_option]

/-- A loop over an `Option` whose body reads its membership proof is a fold, through the
`PureForIn'` instance. -/
example (o : Option Nat) :
    forIn' (m := Id) o 0 (fun a ha b => pure (.yield (b + (⟨a, ha⟩ : {x // x ∈ o}).val))) =
      pure ((ForIn.toList o).foldl (· + ·) 0) :=
  Std.Internal.forIn'_eq_pure_foldl_toList o (· + ·) fun _ _ _ => rfl

/-- The same for a `Vector`, through its `PureForIn'` instance. -/
example (v : Vector Nat 3) :
    forIn' (m := Id) v 0 (fun a ha b => pure (.yield (b + (⟨a, ha⟩ : {x // x ∈ v}).val))) =
      pure ((ForIn.toList v).foldl (· + ·) 0) :=
  Std.Internal.forIn'_eq_pure_foldl_toList v (· + ·) fun _ _ _ => rfl

end PolyFunTest.ToCslib.HomTransport

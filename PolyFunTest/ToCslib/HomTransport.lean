/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Control.ForIn

/-!
# Canaries for effect-free containers

`simp` rewrites `ForIn.toList` of an `Option` or a `Vector` to its `toList`.
-/

public section

namespace PolyFunTest.ToCslib.HomTransport

/-! ## Effect-free containers -/

example (o : Option Nat) : ForIn.toList o = o.toList := by simp
example (v : Vector Nat 3) : ForIn.toList v = v.toList := by simp

end PolyFunTest.ToCslib.HomTransport

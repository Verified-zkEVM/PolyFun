/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Order.AddSupDistrib
public import Mathlib.Basic.ENNReal.Operations

/-!
# Addition distributes over suprema in `ℝ≥0∞`

The `AddSupDistrib ℝ≥0∞` instance, from `ENNReal.add_sSup`. It lives in its own module so that
the class `AddSupDistrib` and its `ℕ∞` instance in `ToCslib.Order.AddSupDistrib` do not import
the reals. Import this module to use the class with values in `ℝ≥0∞`.
-/

public section

open scoped ENNReal

/-- In `ℝ≥0∞`, adding `a` to the supremum of a nonempty set is the supremum of the sums
(`ENNReal.add_sSup`). -/
instance ENNReal.instAddSupDistrib : AddSupDistrib ℝ≥0∞ where
  add_sSup_le _ _ hs := (ENNReal.add_sSup hs).le

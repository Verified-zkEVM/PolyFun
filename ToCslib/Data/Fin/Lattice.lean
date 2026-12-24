/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Fin.Basic

/-!
# Suprema over `Fin`

A supremum over `Fin (n + 1)` splits off its first term (`Fin.iSup_succ`). Mathlib unfolds
suprema over `Bool`, `Option` and sums (`iSup_bool_eq`, `iSup_option`, `iSup_sum`), and over an
empty type such as `Fin 0` (`iSup_of_empty`). This file adds the case of `Fin (n + 1)`, which
unfolds a supremum over `Fin n` one term at a time.
-/

public section

namespace Fin

universe u

/-- A supremum over `Fin (n + 1)` is the term at `0` joined with the supremum of the terms at the
successors. -/
theorem iSup_succ {L : Type u} [CompleteLattice L] {n : ℕ} (f : Fin (n + 1) → L) :
    ⨆ i, f i = f 0 ⊔ ⨆ i : Fin n, f i.succ :=
  eq_of_forall_ge_iff fun _ => by simp only [iSup_le_iff, sup_le_iff, forall_fin_succ]

end Fin

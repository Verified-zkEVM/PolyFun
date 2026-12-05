/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Value
public import ToCslib.Data.Fin.Lattice
public import Mathlib.Tactic.NormNum

/-!
# The `cost_bound` tactic

`cost_bound [defs]` proves charge bounds and worst-case costs of concrete free programs by
computation. It unfolds the given definitions and runs `simp` with the `do`-fragment equations of
`PFunctor.FreeM.IsChargeBound` (`PolyFun/PFunctor/Free/Cost.lean`) and of `PFunctor.FreeM.costWith`
and `PFunctor.FreeM.cost` (`PolyFun/PFunctor/Free/Cost/Value.lean`). The equations charge each
call and check or take the supremum over its continuations. The tactic simplifies suprema over
`Fin n`, `Bool`, `Option`, sums and empty answer types. For example, it expands a supremum over
`Fin n` with concrete `n` into binary joins and bottom. It then tries `norm_num` and `omega` on
the remaining goals.

## Tactics

- `cost_bound [defs]` simplifies goals such as `x.IsChargeBound c B`, `cost c x ≤ B` and
  `cost c x = v`. For a charge bound, each call generates an inequality `s + c a ≤ B`.
  For example, it can reduce natural-number budgets to arithmetic and compute costs in
  `ℕ∞`. The tactic leaves any remaining goals in simplified form. For vector budgets over
  `ℕ`, `Pi.le_def` and `Pi.add_apply` expose the arithmetic in each component.
-/

public section

namespace PFunctor.FreeM

open Lean.Parser.Tactic in
/-- `cost_bound [defs]` unfolds `defs` and evaluates charge bounds or worst-case costs of a
concrete free program: `simp` with the cost equations and finite-supremum unfolding, followed by
`norm_num` and `omega` on the remaining arithmetic. Goals that remain are left in simplified
form. -/
syntax (name := costBound) "cost_bound" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| cost_bound $[[$args,*]]?) => do
    let args := (args.map (·.getElems)).getD #[]
    `(tactic| (simp [isChargeBound_freeM_pure_iff, Fin.iSup_succ, iSup_of_empty, iSup_bool_eq,
        iSup_option, iSup_sum, $args,*]
        <;> (try norm_num [Fin.iSup_succ]) <;> (try omega)))

end PFunctor.FreeM

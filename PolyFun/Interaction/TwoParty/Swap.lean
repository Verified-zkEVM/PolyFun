/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `RoleDecoration.swap`
import all PolyFun.Interaction.TwoParty.Decoration
-- import all: unfolds `Role.swap`
import all PolyFun.Interaction.TwoParty.Role
public import PolyFun.Interaction.Basic.Append
public import PolyFun.Interaction.Basic.Decoration
public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.Interaction.TwoParty.Decoration
public import PolyFun.Interaction.TwoParty.Role

/-!
# Swapping roles

Swapping a role decoration twice gives back the original decoration
(`RoleDecoration.swap_swap`), and swapping commutes with appending role decorations
(`RoleDecoration.swap_append`).

## Main statements

* `Interaction.TwoParty.RoleDecoration.swap_swap`: swapping roles twice is the identity.
* `Interaction.TwoParty.RoleDecoration.swap_append`: swapping roles commutes with `append`.
-/

public section

universe u

namespace Interaction
namespace TwoParty

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
rewriting decorated trees through `Decoration.map_liftBind` needs
`FreeM.bind` and `FreeM.map` to unfold there. -/
attribute [local implicit_reducible] PFunctor.FreeM.bind PFunctor.FreeM.map

open TwoParty

/-- Swapping every role of a role decoration twice gives back the original decoration. -/
@[simp, grind =]
theorem RoleDecoration.swap_swap : (spec : TypeTree) → (roles : RoleDecoration spec) →
    roles.swap.swap = roles := by
  intro spec roles
  unfold RoleDecoration.swap
  rw [PFunctor.FreeM.Displayed.Decoration.map_comp]
  rw [show (fun _ => Role.swap ∘ Role.swap) = (fun _ r => r) by
    funext _ r
    exact Role.swap_swap r]
  exact PFunctor.FreeM.Displayed.Decoration.map_id spec roles

/-- Swapping commutes with appended role decorations. -/
theorem RoleDecoration.swap_append {s₁ : TypeTree.{u}} {s₂ : PFunctor.FreeM.Path s₁ → TypeTree.{u}}
    (r₁ : RoleDecoration s₁) (r₂ : (tr₁ : PFunctor.FreeM.Path s₁) → RoleDecoration (s₂ tr₁)) :
    RoleDecoration.swap (r₁.append r₂) =
      (RoleDecoration.swap r₁).append (fun tr₁ => RoleDecoration.swap (r₂ tr₁)) :=
  PFunctor.FreeM.Displayed.Decoration.map_append
    (P := TypeTree.basePFunctor) (α := PUnit.{u+1}) (β := PUnit.{u+1})
    (fun _ => Role.swap) s₁ s₂ r₁ r₂

end TwoParty
end Interaction

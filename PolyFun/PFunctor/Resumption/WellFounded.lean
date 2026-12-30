/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Resumption
public import PolyFun.PFunctor.M.WellFounded

/-!
# Well-founded resumptions

A resumption is well-founded when its underlying M-type tree has no infinite path. The
well-founded resumptions are exactly the images of free programs under
`PFunctor.FreeM.toResumption`, defined in `PolyFun/PFunctor/Free/Resumption.lean`.
The equivalence factors through the W-type of well-founded query-or-return trees,
`FreeM P α ≃ W (P + C α) ≃ {r : M (P + C α) // WellFounded r}`.

## Main definitions

* `PFunctor.Resumption.WellFounded`: every chain of queries in the resumption ends, at a return
  or at a query with no answers.
* `PFunctor.FreeM.equivWellFoundedResumption`: finite free programs are equivalent to
  well-founded resumptions.

## Main statements

* `PFunctor.Resumption.wellFounded_query_iff`: a query is well-founded exactly when all its
  continuations are.
* `PFunctor.FreeM.wellFounded_toResumption`: the embedding of a free program is well-founded.
* `PFunctor.FreeM.exists_toResumption_iff`: a resumption is the embedding of a free program
  exactly when it is well-founded.
-/

@[expose] public section

universe uA uB uα

namespace PFunctor

attribute [local implicit_reducible] PFunctor.W PFunctor.W.head PFunctor.W.children

namespace Resumption

variable {P : PFunctor.{uA, uB}} {α : Type uα}

/-- A resumption is accessible under the immediate-child relation. Every branch ends at a
return or at a query with an empty answer type. Branch depths may be unbounded. -/
abbrev WellFounded (computation : Resumption P α) : Prop :=
  M.WellFounded computation

/-- An immediate return is well-founded. -/
theorem wellFounded_pure (value : α) : WellFounded (pure (p := P) value) :=
  (M.wellFounded_iff_of_dest (pure value) (Sum.inr value) PEmpty.elim (M.dest_mk _)).2
    fun direction => direction.elim

/-- A query resumption is well-founded exactly when all its continuations are
well-founded. -/
theorem wellFounded_query_iff (position : P.A) (next : P.B position → Resumption P α) :
    WellFounded (query position next) ↔ ∀ direction, WellFounded (next direction) :=
  M.wellFounded_iff_of_dest (query position next) (Sum.inl position) next (M.dest_mk _)

end Resumption

namespace FreeM

variable {P : PFunctor.{uA, uB}} {α : Type uα}

/-- The direct free-program embedding is the canonical map from the
query-or-return W-type into its M-type. -/
theorem toResumption_eq_toM_toWWithReturn (program : FreeM P α) :
    toResumption program = W.toM (toWWithReturn program) := by
  induction program with
  | pure value =>
      exact congrArg M.mk (PFunctor.Obj.ext rfl (heq_of_eq (funext fun d => d.elim)))
  | lift_bind position next ih => exact congrArg (Resumption.query position) (funext ih)

/-- Every free program embeds as a well-founded resumption. -/
theorem wellFounded_toResumption (program : FreeM P α) :
    Resumption.WellFounded (toResumption program) := by
  rw [toResumption_eq_toM_toWWithReturn]
  exact W.wellFounded_toM _

/-- Free programs are equivalent to well-founded resumptions. -/
def equivWellFoundedResumption :
    FreeM P α ≃ {computation : Resumption P α //
      Resumption.WellFounded computation} :=
  equivWWithReturn.trans W.equivWellFoundedM

/-- The equivalence sends a program to its embedding `toResumption`. -/
@[simp] theorem equivWellFoundedResumption_coe (program : FreeM P α) :
    (equivWellFoundedResumption program).val = toResumption program :=
  (toResumption_eq_toM_toWWithReturn program).symm

@[simp] theorem equivWellFoundedResumption_symm_apply (computation : Resumption P α)
    (wellFounded : Resumption.WellFounded computation) :
    toResumption (equivWellFoundedResumption.symm ⟨computation, wellFounded⟩) = computation := by
  rw [← equivWellFoundedResumption_coe, Equiv.apply_symm_apply]

/-- A resumption is the image of a free program exactly when it is well-founded. -/
theorem exists_toResumption_iff (computation : Resumption P α) :
    (∃ program : FreeM P α, toResumption program = computation) ↔
      Resumption.WellFounded computation :=
  ⟨fun ⟨program, h⟩ => h ▸ wellFounded_toResumption program,
    fun wellFounded => ⟨_, equivWellFoundedResumption_symm_apply computation wellFounded⟩⟩

end FreeM
end PFunctor

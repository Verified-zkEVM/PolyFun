/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Cofree.FiniteProjection
public import PolyFun.PFunctor.Dynamical.CofreeMate
public import PolyFun.PFunctor.Dynamical.RunN

/-!
# Finite projections of dynamical-system cofree mates

The cofree mate `DynSystem.cofreeMate` of a dynamical system, defined in
`PolyFun/PFunctor/Dynamical/CofreeMate.lean`, contains its full behavior tree. When the states,
positions, and directions share a universe, composing the mate's lens with the depth-`n`
projection `CofreeP.projectionN P n` gives the `n`-step system `DynSystem.nStep`, defined in
`PolyFun/PFunctor/Dynamical/RunN.lean`.

## Main statements

* `PFunctor.DynSystem.projectionN_comp_cofreeMate`: the depth-`n` projection of the mate is the
  `n`-step system.
* `PFunctor.DynSystem.projectionN_two_comp_cofreeMate`: at depth two, the projection is the
  two-step system `Lens.speedup`, after removing a composition unit.

## References

Niu and Spivak [NS24], Proposition 8.49; see `REFERENCES.md`.
-/

@[expose] public section

universe u

namespace PFunctor
namespace DynSystem

/-- Projecting a dynamical system's cofree mate to depth `n` is its `n`-step
run. This is the dynamical-system specialization of Niu–Spivak Proposition
8.49. -/
theorem projectionN_comp_cofreeMate {S : Type u} {P : PFunctor.{u, u}}
    (system : DynSystem S P) (n : ℕ) :
    CofreeP.projectionN P n ∘ₗ system.cofreeMate.toLens =
      system.nStep n := by
  change CofreeP.projectionN P n ∘ₗ
      (CofreeP.extend (stateComonoid S) system).toLens = system.nStep n
  rw [CofreeP.projectionN_comp_extend, nStep_eq]

/-- At depth two, finite projection recovers the two-step system `Lens.speedup`
after removing the innermost right composition unit. -/
theorem projectionN_two_comp_cofreeMate
    {S : Type u} {P : PFunctor.{u, u}} (system : DynSystem S P) :
    (Lens.id P ◃ₗ Lens.Equiv.compY.toLens) ∘ₗ
        (CofreeP.projectionN P 2 ∘ₗ system.cofreeMate.toLens) =
      Lens.speedup system :=
  (congrArg (fun lens => (Lens.id P ◃ₗ Lens.Equiv.compY.toLens) ∘ₗ lens)
    (projectionN_comp_cofreeMate system 2)).trans (nStep_two_eq_speedup system)

end DynSystem
end PFunctor

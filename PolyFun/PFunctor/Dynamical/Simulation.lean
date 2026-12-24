/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Trajectory

/-!
# Simulations between dynamical systems

A **simulation** of one `p`-dynamical system by another is a relation on their states that
matches the exposed positions of related states. For each direction, taking one step in each
system at the common position preserves the relation. Because `M p` is the terminal
`p.Obj`-coalgebra, a simulation forces related states to have equal `behavior` trees. The theorem
`DynComputation.implements_of_isSimulation` uses this equality to prove
`DynComputation.Implements` in `PolyFun/PFunctor/Dynamical/DynComputation.lean`.

The graph of a coalgebra morphism (`Coalg.Hom`) gives a simulation. In a forward simulation
between bare systems, each implementation step from related states must have some specification
step that satisfies the given `StepRel` and leads to related successors. This is the
predicate `DynSystem.IsForwardSimulation` in `PolyFun/PFunctor/Dynamical/Refinement.lean`,
bundled with its relation as `DynSystem.ForwardSimulation`. The optional verification layer
`SafetySpec`, `IsSafetyRefinement` and `SafetyRefinement` adds initial-state, assumption and
safety obligations. `IsSimulation.isForwardSimulation` shows that a synchronized simulation is a
forward simulation at the relation `StepRel.sync`.

## Main definitions

* `PFunctor.DynSystem.IsSimulation`: a relation on states that matches exposed positions and is
  preserved by synchronized updates.

## Main statements

* `PFunctor.DynSystem.behavior_eq_of_isSimulation`: related states have equal behavior trees.
  The proof uses the bisimulation principle `M.corec_eq_corec`.
* `PFunctor.DynSystem.isSimulation_graph`: the graph of a map commuting with the coalgebra
  structure maps is a simulation.
* `PFunctor.DynSystem.behavior_coalgHom`: coalgebra morphisms preserve behavior trees.
-/

@[expose] public section

universe u₁ u₂ uA uB

namespace PFunctor

namespace DynSystem

variable {S₁ : Type u₁} {S₂ : Type u₂} {p : PFunctor.{uA, uB}}

/-- `IsSimulation D₁ D₂ R`: the relation `R` on states is a **simulation**:
related states expose the same position, and the two systems' updates carry
related states to related states (with the `D₁`-direction transported along the
shared exposed position). -/
structure IsSimulation (D₁ : DynSystem S₁ p) (D₂ : DynSystem S₂ p)
    (R : S₁ → S₂ → Prop) : Prop where
  /-- Related states expose the same `p`-position. -/
  expose_eq : ∀ {s₁ s₂}, R s₁ s₂ → D₁.expose s₁ = D₂.expose s₂
  /-- One synchronized step preserves the relation. -/
  update_rel : ∀ {s₁ s₂} (h : R s₁ s₂) (d : p.B (D₁.expose s₁)),
      R (D₁.update s₁ d) (D₂.update s₂ (expose_eq h ▸ d))

/-- **A simulation preserves behavior.** If `R` is a simulation and `R s₁ s₂`,
the two states have the same behavior tree; hence they are observationally
equivalent (`ObsEq`). Proved by the terminal-coalgebra bisimulation principle. -/
theorem behavior_eq_of_isSimulation {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {R : S₁ → S₂ → Prop} (hsim : IsSimulation D₁ D₂ R) {s₁ : S₁} {s₂ : S₂} (h : R s₁ s₂) :
    D₁.behavior s₁ = D₂.behavior s₂ := by
  have out_eq (y : S₂) {a : p.A} (ha : a = D₂.expose y) :
      D₂.out y = .mk a fun d => D₂.update y (ha ▸ d) := by
    subst ha
    rfl
  exact M.corec_eq_corec D₁.out D₂.out R s₁ s₂ h fun x y hxy =>
    ⟨_, _, _, rfl, out_eq y (hsim.expose_eq hxy), hsim.update_rel hxy⟩

/-- Simulation-related states are observationally equivalent. -/
theorem obsEq_of_isSimulation {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {R : S₁ → S₂ → Prop} (hsim : IsSimulation D₁ D₂ R)
    {s₁ : S₁} {s₂ : S₂} (h : R s₁ s₂) : ObsEq D₁ D₂ s₁ s₂ :=
  behavior_eq_of_isSimulation hsim h

/-! ## Coalgebra morphisms as simulations -/

/-- The graph of a map commuting with the coalgebra structure maps is a
simulation: coalgebra morphisms are the functional forward simulations. -/
theorem isSimulation_graph {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p} (f : S₁ → S₂)
    (hf : ∀ st, D₂.out (f st) = p.map f (D₁.out st)) :
    IsSimulation D₁ D₂ (fun st₁ st₂ => f st₁ = st₂) where
  expose_eq := by
    rintro st _ rfl
    exact (congrArg Sigma.fst (hf st)).symm
  update_rel := by
    rintro st _ rfl d
    exact (congr_heq (congr_arg_heq Sigma.snd (hf st)) (eqRec_heq _ d)).symm

/-- A coalgebra morphism between the state coalgebras of two `p`-systems is a
functional simulation: its graph is a simulation. -/
theorem isSimulation_graph_coalgHom {S₂' : Type u₁}
    {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂' p}
    (f : Coalg.Hom D₁.coalg D₂.coalg) :
    IsSimulation D₁ D₂ (fun st₁ st₂ => f st₁ = st₂) :=
  isSimulation_graph f fun st => (congrFun f.comm st).symm

/-- Coalgebra morphisms preserve behavior trees. -/
theorem behavior_coalgHom {S₂' : Type u₁}
    {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂' p}
    (f : Coalg.Hom D₁.coalg D₂.coalg) (st : S₁) :
    D₂.behavior (f st) = D₁.behavior st :=
  (behavior_eq_of_isSimulation (isSimulation_graph_coalgHom f) rfl).symm

end DynSystem

end PFunctor

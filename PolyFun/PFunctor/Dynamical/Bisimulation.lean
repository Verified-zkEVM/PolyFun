/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Simulation
public import PolyFun.Control.Bisimulation

/-!
# Dynamical systems as labelled transition systems

This file connects the simulations and bisimulations of labelled transition systems in
`PolyFun/Control/Bisimulation.lean` to the behaviour trees of `DynSystem`
(`PolyFun/PFunctor/Dynamical/Trajectory.lean`). `DynSystem.toLTS` presents a `p`-system as a
`Control.LTS`. A strong simulation between two such presentations is the same as a synchronized
simulation of the systems, and it relates only states with equal behaviour trees. This is the
classical argument that simulation implies behavioural refinement, ending at the equality of
`DynSystem.behavior` trees that the terminal coalgebra `M p` provides.

The file does not cover UC security observations. A structural relation between schedulers does
not become such an observation without a semantics of packets, actions and effects.

## Main definitions

* `PFunctor.DynSystem.toLTS`: a dynamical system as a labelled transition system whose moves
  observe the exposed position and the chosen direction.

## Main statements

* `PFunctor.DynSystem.isStrongSimulation_toLTS_iff_isSimulation`: a strong simulation of the
  labelled transition systems is exactly a synchronized simulation `DynSystem.IsSimulation`.
* `PFunctor.DynSystem.obsEq_of_isStrongSimulation`: states related by a strong simulation have
  equal behaviour trees (`DynSystem.ObsEq`). The proof goes through
  `DynSystem.behavior_eq_of_isSimulation`, which uses the bisimulation principle
  `M.corec_eq_corec`.
* `PFunctor.DynSystem.obsEq_of_forall_bisimilarityApprox`: states that match at every finite
  bisimulation depth have equal behaviour trees. Each label determines the successor even at
  a position with infinitely many directions.

## Implementation notes

`toLTS` observes, at each move, the current exposed position **and** the move
itself (`Σ a : p.A, Option (p.B a)`). The `none` move is a self-loop that
observes only the position, which forces related states to expose equal positions
even at positions with no directions. Each `some d` move takes the transition `update`
while observing the direction `d`, which forces the moves to match direction by
direction. A *strong* bisimulation must preserve both observations, and together they
give equality of behaviour trees.
-/

@[expose] public section

universe u u₁ u₂ uA uB

namespace PFunctor
namespace DynSystem

variable {S : Type u} {S₁ : Type u₁} {S₂ : Type u₂} {p : PFunctor.{uA, uB}}

/-- A `p`-dynamical system as a labeled transition system. The moves out of a
state are `Option (p.B (expose s))`: the `none` self-loop observes the position,
and each `some d` takes the `update`-transition observing the direction. Every
move observes the current exposed position, so a strong bisimulation on `toLTS`
recovers behaviour-tree equality. -/
def toLTS (D : DynSystem S p) : Control.LTS (Σ a : p.A, Option (p.B a)) where
  State := S
  Move s := Option (p.B (D.expose s))
  next s mv := mv.elim s (D.update s)
  label s mv := some ⟨D.expose s, mv⟩

@[simp] theorem toLTS_label (D : DynSystem S p) (s : S) (mv : Option (p.B (D.expose s))) :
    (D.toLTS).label s mv = some ⟨D.expose s, mv⟩ := rfl

@[simp] theorem toLTS_next_none (D : DynSystem S p) (s : S) :
    (D.toLTS).next s none = s := rfl

@[simp] theorem toLTS_next_some (D : DynSystem S p) (s : S) (d : p.B (D.expose s)) :
    (D.toLTS).next s (some d) = D.update s d := rfl

/-- Each label records the move, so a state has at most one successor for each label. -/
theorem toLTS_deterministic (D : DynSystem S p) : D.toLTS.toLts.Deterministic := by
  constructor
  rintro state label _ _ ⟨move, h₁, rfl⟩ ⟨move', h₂, rfl⟩
  have he : move = move' := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (h₁.trans h₂.symm))).2
  cases he
  rfl

/-- A move heterogeneously equal to `some d` at a different exposed position is,
after transporting `d` along the position equality, literally `some (hh ▸ d)`.
Universally quantifying the positions lets `cases hh` discharge the transport.
A small private helper for the dependent bookkeeping in
`isSimulation_of_isStrongSimulation`. -/
private theorem move_eq_of_heq {a b : p.A} (hh : a = b) {μ : Option (p.B b)} {d : p.B a}
    (hmv : HEq μ (some d)) : μ = some (hh ▸ d) := by
  cases hh; exact eq_of_heq hmv

private theorem option_none_heq {a b : p.A} (h : a = b) :
    HEq (none : Option (p.B b)) (none : Option (p.B a)) := by cases h; rfl

private theorem option_some_cast_heq {a b : p.A} (h : a = b) (d : p.B a) :
    HEq (some (h ▸ d) : Option (p.B b)) (some d : Option (p.B a)) := by cases h; rfl

/-- A strong LTS simulation between the encodings of two dynamical systems is
exactly enough to build the library's synchronized `DynSystem.IsSimulation`.
The artificial `none` self-loop forces equality of exposed positions; a
`some d` move then gives the matching update. -/
theorem isSimulation_of_isStrongSimulation {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {rel : S₁ → S₂ → Prop} (h : Control.IsStrongSimulation D₁.toLTS D₂.toLTS rel) :
    DynSystem.IsSimulation D₁ D₂ rel where
  expose_eq := by
    intro s₁ s₂ hrel
    have hstep : D₁.toLTS.Step s₁ (some ⟨D₁.expose s₁, none⟩) s₁ :=
      ⟨none, rfl, rfl⟩
    obtain ⟨t₂, ⟨move₂, hlabel, _⟩, _⟩ := h hrel hstep
    exact (Sigma.mk.inj_iff.mp (Option.some.inj hlabel)).1.symm
  update_rel := by
    intro s₁ s₂ hrel d
    have hstep : D₁.toLTS.Step s₁ (some ⟨D₁.expose s₁, some d⟩)
        (D₁.update s₁ d) := ⟨some d, rfl, rfl⟩
    obtain ⟨t₂, ⟨move₂, hlabel, hnext⟩, hrel'⟩ := h hrel hstep
    have expose_eq : D₁.expose s₁ = D₂.expose s₂ :=
      (Sigma.mk.inj_iff.mp (Option.some.inj hlabel)).1.symm
    have hmove : HEq move₂ (some d) :=
      (Sigma.mk.inj_iff.mp (Option.some.inj hlabel)).2
    have : move₂ = some (expose_eq ▸ d) := move_eq_of_heq expose_eq hmove
    subst this
    change D₂.update s₂ (expose_eq ▸ d) = t₂ at hnext
    exact hnext.symm ▸ hrel'

/-- Every synchronized dynamical-system simulation induces a strong
simulation of the labelled encodings. Thus `toLTS` neither loses nor adds
simulation obligations: its position self-loop and direction moves encode the
two fields of `DynSystem.IsSimulation` exactly. -/
theorem isStrongSimulation_of_isSimulation {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {rel : S₁ → S₂ → Prop} (h : DynSystem.IsSimulation D₁ D₂ rel) :
    Control.IsStrongSimulation D₁.toLTS D₂.toLTS rel := by
  rintro s₁ s₂ hrel label t₁ ⟨move₁, hlabel, hnext⟩
  have hexpose := h.expose_eq hrel
  subst label
  subst t₁
  cases move₁ with
  | none =>
      have hlabelNone :
          some (⟨D₂.expose s₂, none⟩ : Σ a : p.A, Option (p.B a)) =
            some (⟨D₁.expose s₁, none⟩ : Σ a : p.A, Option (p.B a)) :=
        congrArg some (Sigma.ext hexpose.symm (option_none_heq hexpose))
      exact ⟨s₂, ⟨none, hlabelNone, rfl⟩, hrel⟩
  | some d =>
      let d₂ := hexpose ▸ d
      have hlabelSome :
          some (⟨D₂.expose s₂, some d₂⟩ : Σ a : p.A, Option (p.B a)) =
            some (⟨D₁.expose s₁, some d⟩ : Σ a : p.A, Option (p.B a)) :=
        congrArg some (Sigma.ext hexpose.symm (option_some_cast_heq hexpose d))
      exact ⟨D₂.update s₂ d₂, ⟨some d₂, hlabelSome, rfl⟩, h.update_rel hrel d⟩

/-- The generic strong-simulation condition on `toLTS` is logically
equivalent to the native synchronized simulation condition. -/
theorem isStrongSimulation_toLTS_iff_isSimulation {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {rel : S₁ → S₂ → Prop} :
    Control.IsStrongSimulation D₁.toLTS D₂.toLTS rel ↔ DynSystem.IsSimulation D₁ D₂ rel :=
  ⟨isSimulation_of_isStrongSimulation, isStrongSimulation_of_isSimulation⟩

/-- Strong simulation of the induced labelled transition systems preserves
the final behaviour trees of related states. The coinductive proof is
`behavior_eq_of_isSimulation`. -/
theorem obsEq_of_isStrongSimulation
    {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p} {rel : S₁ → S₂ → Prop}
    (h : Control.IsStrongSimulation D₁.toLTS D₂.toLTS rel)
    {st₁ : S₁} {st₂ : S₂} (hr : rel st₁ st₂) :
    DynSystem.ObsEq D₁ D₂ st₁ st₂ :=
  behavior_eq_of_isSimulation (isSimulation_of_isStrongSimulation h) hr

/-- States that match at every finite bisimulation depth have equal behaviour trees.
The labelled transitions are deterministic even for interfaces with infinitely many directions. -/
theorem obsEq_of_forall_bisimilarityApprox {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {s₁ : S₁} {s₂ : S₂}
    (h : ∀ n : ℕ, Cslib.LTS.BisimilarityApprox D₁.toLTS.toLts D₂.toLTS.toLts n s₁ s₂) :
    ObsEq D₁ D₂ s₁ s₂ := by
  let := D₁.toLTS_deterministic
  let := D₂.toLTS_deterministic
  obtain ⟨r, hb, hr⟩ := Control.strongBisimilar_iff_forall_bisimilarityApprox.mpr h
  exact obsEq_of_isStrongSimulation hb.forward hr

end DynSystem
end PFunctor

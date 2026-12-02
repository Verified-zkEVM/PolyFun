/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Logic.Relator
public import Cslib.Foundations.Semantics.LTS.Bisimulation
import Mathlib.Data.Set.Finite.Range

/-!
# Simulation and bisimulation for labelled transition systems

This file develops the standard strong/delay/weak spectrum for labelled
transition systems with silent (`τ`) transitions.  A transition is labelled by
`none` when it is silent and by `some o` when it exposes `o`. A simulation relates
the states of two systems. From related states, the second system must match every transition
of the first and reach a related target. The three notions differ in the matches they accept:

* strong: exactly one transition with the same label;
* delay: `τ*` before a visible transition (and `τ*` for a silent transition);
* weak: `τ*` both before and after a visible transition (and `τ*` for a silent
  transition).

The closure lemmas prove the inclusions `strong ⊆ delay ⊆ weak` and the composition of
simulations and bisimulations.

## Main definitions

- `Control.LTS`: a labelled transition system in which each state exposes a type of moves, each
  with a target and an optional label.
- `Control.LTS.SilentSteps`, `Control.LTS.DelayStep`, `Control.LTS.WeakStep`: zero or more
  silent transitions, a delay transition and a weak transition.
- `Control.IsStrongSimulation`, `Control.IsDelaySimulation`, `Control.IsWeakSimulation`: a
  particular relation is preserved by transitions. These impose no totality condition and are
  therefore suitable for invariants and reachable-state arguments.
- `Control.IsStrongBisimulation`, `Control.IsDelayBisimulation`, `Control.IsWeakBisimulation`: a
  relation that simulates in both directions.
- `Control.StrongBisimilar`, `Control.DelayBisimilar`, `Control.WeakBisimilar`: some bisimulation
  relates two particular states. Each is reflexive, symmetric, and transitive.
- `Control.StrongBisimulationEquivalent`, `Control.DelayBisimulationEquivalent`,
  `Control.WeakBisimulationEquivalent`: some bisimulation is total on both state spaces.
- `Control.LTS.toLts`: the projection onto cslib's relation-indexed `Cslib.LTS`.

## Main statements

- `Control.isStrongSimulation_iff`, `Control.isWeakSimulation_iff`: strong and weak simulations
  are `Cslib.LTS.IsSimulation` on the projection, with a saturated target for the weak case.
- `Control.isStrongBisimulation_iff`, `Control.isWeakBisimulation_iff`: strong and weak
  bisimulations are cslib's `Cslib.LTS.IsBisimulation` and `Cslib.LTS.IsWeakBisimulation` on the
  projection.
- `Control.strongBisimilar_iff`, `Control.weakBisimilar_iff`: the same correspondence for
  bisimilarity of states.
- `Control.strongBisimilar_iff_forall_bisimilarityApprox`: for image-finite systems, strong
  bisimilarity is agreement at every finite depth of cslib's bisimulation approximation.
- `Control.IsStrongBisimulation.le_strongBisimilar`,
  `Control.IsWeakBisimulation.le_weakBisimilar`: every strong or weak bisimulation is contained
  in the corresponding bisimilarity relation.
- `Control.StrongBisimilar.isStrongBisimulation`, `Control.WeakBisimilar.isWeakBisimulation`:
  the two bisimilarity relations are themselves bisimulations of the respective kinds.

## Implementation notes

The three layers (relation-local simulations, bisimilarity of states, whole-system equivalence)
are deliberately separate. The whole-system notion, with its totality condition, is
intentionally not part of the relation-local definitions.

This `LTS` is *move-indexed*: a state exposes a type of moves, each with a
target and a label.  That is the polynomial-coalgebra presentation, and it is
what lets `DynSystem` and `ITree` adapt into this layer.  cslib's `Cslib.LTS` is
*relation-indexed*: a single `Tr : State → Label → State → Prop`.

`LTS.toLts` projects the former onto the latter, and `Option Obs` supplies the
silent label through `Cslib.HasTau`. On the projection, `LTS.SilentSteps` corresponds to
`Cslib.LTS.τSTr` and `LTS.WeakStep` to `Cslib.LTS.STr`. Weak bisimulation also corresponds to
cslib's `Cslib.LTS.IsSWBisimulation`, which matches a single transition with a weak transition.
The simulation correspondences let the strong and weak composition lemmas reuse cslib's proofs.
The *delay* spectrum has no cslib counterpart and is developed here.

## References

- Davide Sangiorgi, *Introduction to Bisimulation and Coinduction*, Lemma 4.2.10, for the
  equivalence between matching single transitions and matching weak transitions.
-/

@[expose] public section

universe uObs uState uMove uState₁ uMove₁ uState₂ uMove₂ uState₃ uMove₃

namespace Control

set_option linter.checkUnivs false in
/-- A labelled transition system.  The universes of observations, states, and
moves are independent. -/
structure LTS (Obs : Type uObs) where
  /-- States of the transition system. -/
  State : Type uState
  /-- Moves available at a state. -/
  Move : State → Type uMove
  /-- State reached by a move. -/
  next : (s : State) → Move s → State
  /-- `none` denotes a silent move; `some o` denotes a visible move. -/
  label : (s : State) → Move s → Option Obs

namespace LTS

variable {Obs : Type uObs} (L : LTS Obs)

/-- A single transition carrying the given optional observation. -/
def Step (s : L.State) (label : Option Obs) (t : L.State) : Prop :=
  ∃ move : L.Move s, L.label s move = label ∧ L.next s move = t

/-- A single silent (`τ`) transition. -/
def SilentStep (s t : L.State) : Prop := L.Step s none t

/-- A single visible transition exposing `obs`. -/
def VisibleStep (s : L.State) (obs : Obs) (t : L.State) : Prop :=
  L.Step s (some obs) t

/-- Zero or more silent (`τ`) transitions. -/
def SilentSteps : L.State → L.State → Prop :=
  Relation.ReflTransGen L.SilentStep

/-- A delay transition: silent closure for a silent label, or silent closure
followed by one visible transition for a visible label. -/
def DelayStep (s : L.State) : Option Obs → L.State → Prop
  | none, t => L.SilentSteps s t
  | some obs, t => ∃ middle, L.SilentSteps s middle ∧ L.VisibleStep middle obs t

/-- A weak transition: silent closure for a silent label, or silent closure,
one visible transition, and another silent closure for a visible label. -/
def WeakStep (s : L.State) : Option Obs → L.State → Prop
  | none, t => L.SilentSteps s t
  | some obs, t => ∃ before after,
      L.SilentSteps s before ∧ L.VisibleStep before obs after ∧ L.SilentSteps after t

@[simp] theorem delayStep_none {s t : L.State} :
    L.DelayStep s none t ↔ L.SilentSteps s t := Iff.rfl

@[simp] theorem delayStep_some {s t : L.State} {obs : Obs} :
    L.DelayStep s (some obs) t ↔
      ∃ middle, L.SilentSteps s middle ∧ L.VisibleStep middle obs t := Iff.rfl

@[simp] theorem weakStep_none {s t : L.State} :
    L.WeakStep s none t ↔ L.SilentSteps s t := Iff.rfl

@[simp] theorem weakStep_some {s t : L.State} {obs : Obs} :
    L.WeakStep s (some obs) t ↔
      ∃ before after,
        L.SilentSteps s before ∧ L.VisibleStep before obs after ∧ L.SilentSteps after t := Iff.rfl

@[simp] theorem silentSteps_refl (s : L.State) : L.SilentSteps s s := .refl

theorem SilentStep.silentSteps {s t : L.State} (h : L.SilentStep s t) :
    L.SilentSteps s t := .single h

theorem SilentSteps.trans {s t u : L.State}
    (hst : L.SilentSteps s t) (htu : L.SilentSteps t u) : L.SilentSteps s u :=
  Relation.ReflTransGen.trans hst htu

/-- A single transition is also a delay transition. -/
theorem Step.delay {s t : L.State} {label : Option Obs}
    (h : L.Step s label t) : L.DelayStep s label t := by
  cases label with
  | none => exact .single h
  | some obs => exact ⟨s, .refl, h⟩

/-- Every delay transition is a weak transition. -/
theorem DelayStep.weak {s t : L.State} {label : Option Obs}
    (h : L.DelayStep s label t) : L.WeakStep s label t := by
  cases label with
  | none => exact h
  | some obs =>
      obtain ⟨middle, hsilent, hvis⟩ := h
      exact ⟨middle, t, hsilent, hvis, .refl⟩

end LTS

variable {Obs : Type uObs}

/-! ## Relation-local simulations -/

/-- `rel` is a strong simulation: every transition on the left is matched by
one transition with the same label on the right. -/
def IsStrongSimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs)
    (rel : L₁.State → L₂.State → Prop) : Prop :=
  ∀ {s₁ s₂}, rel s₁ s₂ → ∀ {label t₁}, L₁.Step s₁ label t₁ →
    ∃ t₂, L₂.Step s₂ label t₂ ∧ rel t₁ t₂

/-- `rel` is a delay simulation: a transition on the left is matched by a
delay transition on the right. -/
def IsDelaySimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs)
    (rel : L₁.State → L₂.State → Prop) : Prop :=
  ∀ {s₁ s₂}, rel s₁ s₂ → ∀ {label t₁}, L₁.Step s₁ label t₁ →
    ∃ t₂, L₂.DelayStep s₂ label t₂ ∧ rel t₁ t₂

/-- `rel` is a weak simulation: a transition on the left is matched by a weak
transition on the right. -/
def IsWeakSimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs)
    (rel : L₁.State → L₂.State → Prop) : Prop :=
  ∀ {s₁ s₂}, rel s₁ s₂ → ∀ {label t₁}, L₁.Step s₁ label t₁ →
    ∃ t₂, L₂.WeakStep s₂ label t₂ ∧ rel t₁ t₂

/-! ## Relational projection and simulation transport -/

section Projection

/-- `none` is the silent label, so an optionally-observed transition system is a
cslib transition system with a distinguished `τ`.

cslib declares this same instance, but inside
`Cslib/Computability/Automata/EpsilonNA/Basic.lean`, where it is reachable only
by importing the ε-NFA development. Repeating it here is cheaper than taking
that dependency, and the two agree definitionally, so having both in scope is
harmless. -/
instance instHasTauOption : Cslib.HasTau (Option Obs) := ⟨none⟩

@[simp] theorem hasTau_option_τ : (Cslib.HasTau.τ : Option Obs) = none := rfl

/-- The relation-indexed transition system underlying a move-indexed one:
forget which move justified a transition and keep only that one exists. -/
def LTS.toLts (L : LTS.{uObs, uState, uMove} Obs) : Cslib.LTS L.State (Option Obs) :=
  ⟨L.Step⟩

variable (L : LTS.{uObs, uState, uMove} Obs)

@[simp] theorem LTS.toLts_tr {s t : L.State} {label : Option Obs} :
    L.toLts.Tr s label t ↔ L.Step s label t := Iff.rfl

/-- Finite move types give the relational projection finitely many successors at each label. -/
theorem LTS.toLts_imageFinite_of_finite_moves [∀ s, Finite (L.Move s)] : L.toLts.ImageFinite := by
  intro s label
  apply Set.Finite.to_subtype
  apply (Set.finite_range (L.next s)).subset
  rintro t ⟨move, _, hnext⟩
  exact ⟨move, hnext⟩

/-- The silent closure is cslib's `τ`-closure. -/
@[simp] theorem LTS.τSTr_toLts {s t : L.State} :
    L.toLts.τSTr s t ↔ L.SilentSteps s t := Iff.rfl

/-- A weak transition is cslib's saturated transition.  The two definitions
differ in shape (one is a match on the label, the other an inductive), but
describe the same relation. -/
theorem LTS.sTr_toLts_iff {s t : L.State} {label : Option Obs} :
    L.toLts.STr s label t ↔ L.WeakStep s label t := by
  constructor
  · rintro (_ | ⟨hpre, hstep, hpost⟩)
    · exact Relation.ReflTransGen.refl
    · cases label with
      | none => exact (hpre.trans (Relation.ReflTransGen.single hstep)).trans hpost
      | some obs => exact ⟨_, _, hpre, hstep, hpost⟩
  · intro h
    cases label with
    | none =>
        induction h with
        | refl => exact .refl
        | tail _ hlast ih =>
            cases ih with
            | refl => exact .tr Relation.ReflTransGen.refl hlast Relation.ReflTransGen.refl
            | tr hpre hstep hpost =>
                exact .tr hpre hstep (hpost.trans (Relation.ReflTransGen.single hlast))
    | some obs =>
        obtain ⟨before, after, hpre, hvis, hpost⟩ := h
        exact .tr hpre hvis hpost

/-- Saturating the projection exposes exactly the weak transitions. -/
theorem LTS.saturate_toLts_tr_iff {s t : L.State} {label : Option Obs} :
    L.toLts.saturate.Tr s label t ↔ L.WeakStep s label t := L.sTr_toLts_iff

end Projection

/-- A strong simulation is a cslib simulation between the two projections. -/
theorem isStrongSimulation_iff {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop} :
    IsStrongSimulation L₁ L₂ rel ↔ Cslib.LTS.IsSimulation L₁.toLts L₂.toLts rel :=
  ⟨fun h _ _ hrel _ _ hstep => h hrel hstep,
    fun h _ _ hrel _ _ hstep => h hrel _ _ hstep⟩

/-- A weak simulation is a cslib simulation from the projection of the first system into the
saturated projection of the second, whose transitions are the weak transitions. -/
theorem isWeakSimulation_iff {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop} :
    IsWeakSimulation L₁ L₂ rel ↔
      Cslib.LTS.IsSimulation L₁.toLts L₂.toLts.saturate rel := by
  constructor
  · exact fun h _ _ hrel _ _ hstep =>
      let ⟨t₂, hw, hr⟩ := h hrel hstep
      ⟨t₂, L₂.sTr_toLts_iff.mpr hw, hr⟩
  · exact fun h _ _ hrel _ _ hstep =>
      let ⟨t₂, hs, hr⟩ := h hrel _ _ hstep
      ⟨t₂, L₂.sTr_toLts_iff.mp hs, hr⟩

namespace IsStrongSimulation

/-- Equality strongly simulates a system by itself. -/
protected theorem refl (L : LTS Obs) : IsStrongSimulation L L Eq := by
  rintro s _ rfl label t h
  exact ⟨t, h, rfl⟩

/-- Strong simulations compose through their relational composite. -/
protected theorem comp {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    {r₁₂ : L₁.State → L₂.State → Prop} {r₂₃ : L₂.State → L₃.State → Prop}
    (h₁₂ : IsStrongSimulation L₁ L₂ r₁₂)
    (h₂₃ : IsStrongSimulation L₂ L₃ r₂₃) :
    IsStrongSimulation L₁ L₃ (Relation.Comp r₁₂ r₂₃) :=
  isStrongSimulation_iff.mpr
    (Cslib.LTS.IsSimulation.comp _ _
      (isStrongSimulation_iff.mp h₁₂) (isStrongSimulation_iff.mp h₂₃))

/-- Strong simulation is, in particular, delay simulation. -/
protected theorem toDelay {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsStrongSimulation L₁ L₂ rel) : IsDelaySimulation L₁ L₂ rel := by
  intro s₁ s₂ hrel label t₁ hstep
  obtain ⟨t₂, hmatch, hrelt⟩ := h hrel hstep
  exact ⟨t₂, hmatch.delay, hrelt⟩

end IsStrongSimulation

namespace IsDelaySimulation

/-- Equality delay-simulates a system by itself. -/
protected theorem refl (L : LTS Obs) : IsDelaySimulation L L Eq :=
  IsStrongSimulation.toDelay (IsStrongSimulation.refl L)

/-- A delay simulation lifts a silent closure to a matching silent closure. -/
theorem silentSteps {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsDelaySimulation L₁ L₂ rel) {s₁ t₁ : L₁.State} {s₂ : L₂.State}
    (hrel : rel s₁ s₂) (hsteps : L₁.SilentSteps s₁ t₁) :
    ∃ t₂, L₂.SilentSteps s₂ t₂ ∧ rel t₁ t₂ := by
  induction hsteps with
  | refl => exact ⟨s₂, .refl, hrel⟩
  | tail hprefix hlast ih =>
      obtain ⟨middle₂, hprefix₂, hrelMiddle⟩ := ih
      obtain ⟨t₂, hlast₂, hrelTarget⟩ := h hrelMiddle hlast
      exact ⟨t₂, LTS.SilentSteps.trans L₂ hprefix₂ hlast₂, hrelTarget⟩

/-- A delay simulation lifts a delay transition to a delay transition. -/
theorem delayStep {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsDelaySimulation L₁ L₂ rel) {s₁ t₁ : L₁.State} {s₂ : L₂.State}
    {label : Option Obs} (hrel : rel s₁ s₂) (hstep : L₁.DelayStep s₁ label t₁) :
    ∃ t₂, L₂.DelayStep s₂ label t₂ ∧ rel t₁ t₂ := by
  cases label with
  | none => exact h.silentSteps hrel hstep
  | some obs =>
      obtain ⟨middle₁, hsilent₁, hvis₁⟩ := hstep
      obtain ⟨middle₂, hsilent₂, hrelMiddle⟩ := h.silentSteps hrel hsilent₁
      obtain ⟨t₂, hvisible₂, hrelTarget⟩ := h hrelMiddle hvis₁
      obtain ⟨before₂, hmoreSilent₂, hvis₂⟩ := hvisible₂
      exact ⟨t₂, ⟨before₂, LTS.SilentSteps.trans L₂ hsilent₂ hmoreSilent₂, hvis₂⟩,
        hrelTarget⟩

/-- Delay simulations compose through their relational composite. -/
protected theorem comp {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    {r₁₂ : L₁.State → L₂.State → Prop} {r₂₃ : L₂.State → L₃.State → Prop}
    (h₁₂ : IsDelaySimulation L₁ L₂ r₁₂)
    (h₂₃ : IsDelaySimulation L₂ L₃ r₂₃) :
    IsDelaySimulation L₁ L₃ (Relation.Comp r₁₂ r₂₃) := by
  rintro s₁ s₃ ⟨s₂, hrel₁₂, hrel₂₃⟩ label t₁ hstep
  obtain ⟨t₂, hstep₂, hrelt₂⟩ := h₁₂ hrel₁₂ hstep
  obtain ⟨t₃, hstep₃, hrelt₃⟩ := h₂₃.delayStep hrel₂₃ hstep₂
  exact ⟨t₃, hstep₃, t₂, hrelt₂, hrelt₃⟩

end IsDelaySimulation

namespace IsWeakSimulation

/-- Equality weakly simulates a system by itself. -/
protected theorem refl (L : LTS Obs) : IsWeakSimulation L L Eq := by
  rintro s _ rfl label t hstep
  exact ⟨t, (LTS.Step.delay L hstep).weak, rfl⟩

/-- A weak simulation lifts a silent closure to a matching silent closure. -/
theorem silentSteps {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsWeakSimulation L₁ L₂ rel) {s₁ t₁ : L₁.State} {s₂ : L₂.State}
    (hrel : rel s₁ s₂) (hsteps : L₁.SilentSteps s₁ t₁) :
    ∃ t₂, L₂.SilentSteps s₂ t₂ ∧ rel t₁ t₂ :=
  (isWeakSimulation_iff.mp h).follow_internal hrel hsteps

/-- A weak simulation lifts a weak transition to a weak transition. -/
theorem weakStep {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsWeakSimulation L₁ L₂ rel) {s₁ t₁ : L₁.State} {s₂ : L₂.State}
    {label : Option Obs} (hrel : rel s₁ s₂) (hstep : L₁.WeakStep s₁ label t₁) :
    ∃ t₂, L₂.WeakStep s₂ label t₂ ∧ rel t₁ t₂ := by
  obtain ⟨t₂, hmatch, htarget⟩ :=
    (isWeakSimulation_iff.mp h).isSimulation_saturate_left.follow hrel
      (L₁.sTr_toLts_iff.mpr hstep)
  exact ⟨t₂, L₂.sTr_toLts_iff.mp hmatch, htarget⟩

/-- Weak simulations compose through their relational composite. -/
protected theorem comp {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    {r₁₂ : L₁.State → L₂.State → Prop} {r₂₃ : L₂.State → L₃.State → Prop}
    (h₁₂ : IsWeakSimulation L₁ L₂ r₁₂)
    (h₂₃ : IsWeakSimulation L₂ L₃ r₂₃) :
    IsWeakSimulation L₁ L₃ (Relation.Comp r₁₂ r₂₃) :=
  isWeakSimulation_iff.mpr
    (Cslib.LTS.IsSimulation.comp _ _ (isWeakSimulation_iff.mp h₁₂)
      (isWeakSimulation_iff.mp h₂₃).isSimulation_saturate_left)

end IsWeakSimulation

/-- Delay simulation is, in particular, weak simulation. -/
theorem IsDelaySimulation.toWeak {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {rel : L₁.State → L₂.State → Prop} (h : IsDelaySimulation L₁ L₂ rel) :
    IsWeakSimulation L₁ L₂ rel := by
  intro s₁ s₂ hrel label t₁ hstep
  obtain ⟨t₂, hmatch, hrelt⟩ := h hrel hstep
  exact ⟨t₂, hmatch.weak, hrelt⟩

/-! ## Relation-local bisimulations -/

/-- A relation that strongly simulates in both directions. -/
structure IsStrongBisimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs)
    (rel : L₁.State → L₂.State → Prop) : Prop where
  forward : IsStrongSimulation L₁ L₂ rel
  backward : IsStrongSimulation L₂ L₁ (flip rel)

/-- A relation that delay-simulates in both directions. -/
structure IsDelayBisimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs)
    (rel : L₁.State → L₂.State → Prop) : Prop where
  forward : IsDelaySimulation L₁ L₂ rel
  backward : IsDelaySimulation L₂ L₁ (flip rel)

/-- A relation that weakly simulates in both directions. -/
structure IsWeakBisimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs)
    (rel : L₁.State → L₂.State → Prop) : Prop where
  forward : IsWeakSimulation L₁ L₂ rel
  backward : IsWeakSimulation L₂ L₁ (flip rel)

namespace IsStrongBisimulation

/-- Equality is a strong bisimulation on any labelled transition system. -/
protected theorem refl (L : LTS Obs) : IsStrongBisimulation L L Eq :=
  ⟨IsStrongSimulation.refl L, by
    rintro s _ rfl label t hstep
    exact ⟨t, hstep, rfl⟩⟩

/-- Reversing a strong bisimulation relation gives a strong bisimulation in
the opposite direction. -/
protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsStrongBisimulation L₁ L₂ rel) :
    IsStrongBisimulation L₂ L₁ (flip rel) := ⟨h.backward, h.forward⟩

/-- Strong bisimulations compose by relational composition. -/
protected theorem comp {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    {r₁₂ : L₁.State → L₂.State → Prop} {r₂₃ : L₂.State → L₃.State → Prop}
    (h₁₂ : IsStrongBisimulation L₁ L₂ r₁₂)
    (h₂₃ : IsStrongBisimulation L₂ L₃ r₂₃) :
    IsStrongBisimulation L₁ L₃ (Relation.Comp r₁₂ r₂₃) := by
  refine ⟨IsStrongSimulation.comp h₁₂.forward h₂₃.forward, ?_⟩
  rintro s₃ s₁ ⟨s₂, hr₁₂, hr₂₃⟩ label t₃ hstep₃
  obtain ⟨t₂, hstep₂, hrt₂₃⟩ := h₂₃.backward hr₂₃ hstep₃
  obtain ⟨t₁, hstep₁, hrt₁₂⟩ := h₁₂.backward hr₁₂ hstep₂
  exact ⟨t₁, hstep₁, t₂, hrt₁₂, hrt₂₃⟩

/-- Every strong bisimulation is a delay bisimulation. -/
protected theorem toDelay {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsStrongBisimulation L₁ L₂ rel) : IsDelayBisimulation L₁ L₂ rel :=
  ⟨IsStrongSimulation.toDelay h.forward, IsStrongSimulation.toDelay h.backward⟩

end IsStrongBisimulation

namespace IsDelayBisimulation

/-- Equality is a delay bisimulation on any labelled transition system. -/
protected theorem refl (L : LTS Obs) : IsDelayBisimulation L L Eq :=
  ⟨IsDelaySimulation.refl L, by
    rintro s _ rfl label t hstep
    exact ⟨t, LTS.Step.delay L hstep, rfl⟩⟩

/-- Reversing a delay bisimulation relation gives a delay bisimulation in the
opposite direction. -/
protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsDelayBisimulation L₁ L₂ rel) :
    IsDelayBisimulation L₂ L₁ (flip rel) := ⟨h.backward, h.forward⟩

/-- Delay bisimulations compose by relational composition. -/
protected theorem comp {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    {r₁₂ : L₁.State → L₂.State → Prop} {r₂₃ : L₂.State → L₃.State → Prop}
    (h₁₂ : IsDelayBisimulation L₁ L₂ r₁₂)
    (h₂₃ : IsDelayBisimulation L₂ L₃ r₂₃) :
    IsDelayBisimulation L₁ L₃ (Relation.Comp r₁₂ r₂₃) := by
  refine ⟨IsDelaySimulation.comp h₁₂.forward h₂₃.forward, ?_⟩
  rintro s₃ s₁ ⟨s₂, hr₁₂, hr₂₃⟩ label t₃ hstep₃
  obtain ⟨t₂, hstep₂, hrt₂₃⟩ := h₂₃.backward hr₂₃ hstep₃
  obtain ⟨t₁, hstep₁, hrt₁₂⟩ :=
    IsDelaySimulation.delayStep h₁₂.backward hr₁₂ hstep₂
  exact ⟨t₁, hstep₁, t₂, hrt₁₂, hrt₂₃⟩

/-- Every delay bisimulation is a weak bisimulation. -/
protected theorem toWeak {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsDelayBisimulation L₁ L₂ rel) : IsWeakBisimulation L₁ L₂ rel :=
  ⟨IsDelaySimulation.toWeak h.forward, IsDelaySimulation.toWeak h.backward⟩

end IsDelayBisimulation

namespace IsWeakBisimulation

/-- Equality is a weak bisimulation on any labelled transition system. -/
protected theorem refl (L : LTS Obs) : IsWeakBisimulation L L Eq :=
  ⟨IsWeakSimulation.refl L, by
    rintro s _ rfl label t hstep
    exact ⟨t, (LTS.Step.delay L hstep).weak, rfl⟩⟩

/-- Reversing a weak bisimulation relation gives a weak bisimulation in the
opposite direction. -/
protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsWeakBisimulation L₁ L₂ rel) :
    IsWeakBisimulation L₂ L₁ (flip rel) := ⟨h.backward, h.forward⟩

/-- Weak bisimulations compose by relational composition. -/
protected theorem comp {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    {r₁₂ : L₁.State → L₂.State → Prop} {r₂₃ : L₂.State → L₃.State → Prop}
    (h₁₂ : IsWeakBisimulation L₁ L₂ r₁₂)
    (h₂₃ : IsWeakBisimulation L₂ L₃ r₂₃) :
    IsWeakBisimulation L₁ L₃ (Relation.Comp r₁₂ r₂₃) := by
  refine ⟨IsWeakSimulation.comp h₁₂.forward h₂₃.forward, ?_⟩
  rintro s₃ s₁ ⟨s₂, hr₁₂, hr₂₃⟩ label t₃ hstep₃
  obtain ⟨t₂, hstep₂, hrt₂₃⟩ := h₂₃.backward hr₂₃ hstep₃
  obtain ⟨t₁, hstep₁, hrt₁₂⟩ :=
    IsWeakSimulation.weakStep h₁₂.backward hr₁₂ hstep₂
  exact ⟨t₁, hstep₁, t₂, hrt₁₂, hrt₂₃⟩

end IsWeakBisimulation

/-! ## Bisimilarity of states -/

/-- Two states are strongly bisimilar when some strong bisimulation relates
them. This notion does not assert anything about unrelated states. -/
def StrongBisimilar (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) (s₁ : L₁.State) (s₂ : L₂.State) : Prop :=
  ∃ rel, IsStrongBisimulation L₁ L₂ rel ∧ rel s₁ s₂

/-- Two states are delay bisimilar when some delay bisimulation relates them. -/
def DelayBisimilar (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) (s₁ : L₁.State) (s₂ : L₂.State) : Prop :=
  ∃ rel, IsDelayBisimulation L₁ L₂ rel ∧ rel s₁ s₂

/-- Two states are weakly bisimilar when some weak bisimulation relates them. -/
def WeakBisimilar (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) (s₁ : L₁.State) (s₂ : L₂.State) : Prop :=
  ∃ rel, IsWeakBisimulation L₁ L₂ rel ∧ rel s₁ s₂

namespace StrongBisimilar

/-- Every state is strongly bisimilar to itself. -/
@[refl] protected theorem refl (L : LTS Obs) (s : L.State) : StrongBisimilar L L s s :=
  ⟨Eq, IsStrongBisimulation.refl L, rfl⟩

/-- Strong bisimilarity of states is symmetric. -/
@[symm] protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State}
    (h : StrongBisimilar L₁ L₂ s₁ s₂) : StrongBisimilar L₂ L₁ s₂ s₁ := by
  obtain ⟨rel, hb, hrel⟩ := h
  exact ⟨flip rel, hb.symm, hrel⟩

/-- Strong bisimilarity of states is transitive. -/
@[trans] protected theorem trans {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs} {s₁ : L₁.State}
    {s₂ : L₂.State} {s₃ : L₃.State}
    (h₁₂ : StrongBisimilar L₁ L₂ s₁ s₂) (h₂₃ : StrongBisimilar L₂ L₃ s₂ s₃) :
    StrongBisimilar L₁ L₃ s₁ s₃ := by
  obtain ⟨r₁₂, hb₁₂, hr₁₂⟩ := h₁₂
  obtain ⟨r₂₃, hb₂₃, hr₂₃⟩ := h₂₃
  exact ⟨Relation.Comp r₁₂ r₂₃, hb₁₂.comp hb₂₃, s₂, hr₁₂, hr₂₃⟩

/-- Strongly bisimilar states are delay bisimilar. -/
protected theorem toDelay {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State}
    (h : StrongBisimilar L₁ L₂ s₁ s₂) : DelayBisimilar L₁ L₂ s₁ s₂ := by
  obtain ⟨rel, hb, hrel⟩ := h
  exact ⟨rel, hb.toDelay, hrel⟩

end StrongBisimilar

namespace DelayBisimilar

/-- Every state is delay bisimilar to itself. -/
@[refl] protected theorem refl (L : LTS Obs) (s : L.State) : DelayBisimilar L L s s :=
  ⟨Eq, IsDelayBisimulation.refl L, rfl⟩

/-- Delay bisimilarity of states is symmetric. -/
@[symm] protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State}
    (h : DelayBisimilar L₁ L₂ s₁ s₂) : DelayBisimilar L₂ L₁ s₂ s₁ := by
  obtain ⟨rel, hb, hrel⟩ := h
  exact ⟨flip rel, hb.symm, hrel⟩

/-- Delay bisimilarity of states is transitive. -/
@[trans] protected theorem trans {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs} {s₁ : L₁.State}
    {s₂ : L₂.State} {s₃ : L₃.State}
    (h₁₂ : DelayBisimilar L₁ L₂ s₁ s₂) (h₂₃ : DelayBisimilar L₂ L₃ s₂ s₃) :
    DelayBisimilar L₁ L₃ s₁ s₃ := by
  obtain ⟨r₁₂, hb₁₂, hr₁₂⟩ := h₁₂
  obtain ⟨r₂₃, hb₂₃, hr₂₃⟩ := h₂₃
  exact ⟨Relation.Comp r₁₂ r₂₃, hb₁₂.comp hb₂₃, s₂, hr₁₂, hr₂₃⟩

/-- Delay-bisimilar states are weakly bisimilar. -/
protected theorem toWeak {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State}
    (h : DelayBisimilar L₁ L₂ s₁ s₂) : WeakBisimilar L₁ L₂ s₁ s₂ := by
  obtain ⟨rel, hb, hrel⟩ := h
  exact ⟨rel, hb.toWeak, hrel⟩

end DelayBisimilar

namespace WeakBisimilar

/-- Every state is weakly bisimilar to itself. -/
@[refl] protected theorem refl (L : LTS Obs) (s : L.State) : WeakBisimilar L L s s :=
  ⟨Eq, IsWeakBisimulation.refl L, rfl⟩

/-- Weak bisimilarity of states is symmetric. -/
@[symm] protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State}
    (h : WeakBisimilar L₁ L₂ s₁ s₂) : WeakBisimilar L₂ L₁ s₂ s₁ := by
  obtain ⟨rel, hb, hrel⟩ := h
  exact ⟨flip rel, hb.symm, hrel⟩

/-- Weak bisimilarity of states is transitive. -/
@[trans] protected theorem trans {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs} {s₁ : L₁.State}
    {s₂ : L₂.State} {s₃ : L₃.State}
    (h₁₂ : WeakBisimilar L₁ L₂ s₁ s₂) (h₂₃ : WeakBisimilar L₂ L₃ s₂ s₃) :
    WeakBisimilar L₁ L₃ s₁ s₃ := by
  obtain ⟨r₁₂, hb₁₂, hr₁₂⟩ := h₁₂
  obtain ⟨r₂₃, hb₂₃, hr₂₃⟩ := h₂₃
  exact ⟨Relation.Comp r₁₂ r₂₃, hb₁₂.comp hb₂₃, s₂, hr₁₂, hr₂₃⟩

end WeakBisimilar

/-! ## Whole-system equivalence -/

/-- Whole-system strong bisimulation equivalence: a strong bisimulation whose
relation is total on both state spaces (`Relator.BiTotal`). -/
def StrongBisimulationEquivalent (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) : Prop :=
  ∃ rel, IsStrongBisimulation L₁ L₂ rel ∧ Relator.BiTotal rel

/-- Whole-system delay bisimulation equivalence: a delay bisimulation whose
relation is total on both state spaces (`Relator.BiTotal`). -/
def DelayBisimulationEquivalent (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) : Prop :=
  ∃ rel, IsDelayBisimulation L₁ L₂ rel ∧ Relator.BiTotal rel

/-- Whole-system weak bisimulation equivalence: a weak bisimulation whose
relation is total on both state spaces (`Relator.BiTotal`). -/
def WeakBisimulationEquivalent (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) : Prop :=
  ∃ rel, IsWeakBisimulation L₁ L₂ rel ∧ Relator.BiTotal rel

namespace StrongBisimulationEquivalent

/-- Every labelled transition system is strongly bisimulation equivalent to
itself. -/
@[refl] protected theorem refl (L : LTS Obs) : StrongBisimulationEquivalent L L :=
  ⟨Eq, IsStrongBisimulation.refl L, Relator.BiTotal.refl fun _ => rfl⟩

/-- Whole-system strong bisimulation equivalence is symmetric. -/
@[symm] protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} (h : StrongBisimulationEquivalent L₁ L₂) :
    StrongBisimulationEquivalent L₂ L₁ := by
  obtain ⟨rel, hb, htotal⟩ := h
  exact ⟨flip rel, hb.symm, htotal.symm fun _ _ h => h⟩

/-- Whole-system strong bisimulation equivalence is transitive. -/
@[trans] protected theorem trans {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    (h₁₂ : StrongBisimulationEquivalent L₁ L₂) (h₂₃ : StrongBisimulationEquivalent L₂ L₃) :
    StrongBisimulationEquivalent L₁ L₃ := by
  obtain ⟨r₁₂, hb₁₂, ht₁₂⟩ := h₁₂
  obtain ⟨r₂₃, hb₂₃, ht₂₃⟩ := h₂₃
  exact ⟨Relation.Comp r₁₂ r₂₃, hb₁₂.comp hb₂₃,
    ht₁₂.trans (fun _ s₂ _ h₁₂ h₂₃ => ⟨s₂, h₁₂, h₂₃⟩) ht₂₃⟩

/-- Whole-system strong equivalence implies whole-system delay equivalence. -/
protected theorem toDelay {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} (h : StrongBisimulationEquivalent L₁ L₂) :
    DelayBisimulationEquivalent L₁ L₂ := by
  obtain ⟨rel, hb, htotal⟩ := h
  exact ⟨rel, hb.toDelay, htotal⟩

end StrongBisimulationEquivalent

namespace DelayBisimulationEquivalent

/-- Every labelled transition system is delay bisimulation equivalent to
itself. -/
@[refl] protected theorem refl (L : LTS Obs) : DelayBisimulationEquivalent L L :=
  ⟨Eq, IsDelayBisimulation.refl L, Relator.BiTotal.refl fun _ => rfl⟩

/-- Whole-system delay bisimulation equivalence is symmetric. -/
@[symm] protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} (h : DelayBisimulationEquivalent L₁ L₂) :
    DelayBisimulationEquivalent L₂ L₁ := by
  obtain ⟨rel, hb, htotal⟩ := h
  exact ⟨flip rel, hb.symm, htotal.symm fun _ _ h => h⟩

/-- Whole-system delay bisimulation equivalence is transitive. -/
@[trans] protected theorem trans {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    (h₁₂ : DelayBisimulationEquivalent L₁ L₂) (h₂₃ : DelayBisimulationEquivalent L₂ L₃) :
    DelayBisimulationEquivalent L₁ L₃ := by
  obtain ⟨r₁₂, hb₁₂, ht₁₂⟩ := h₁₂
  obtain ⟨r₂₃, hb₂₃, ht₂₃⟩ := h₂₃
  exact ⟨Relation.Comp r₁₂ r₂₃, hb₁₂.comp hb₂₃,
    ht₁₂.trans (fun _ s₂ _ h₁₂ h₂₃ => ⟨s₂, h₁₂, h₂₃⟩) ht₂₃⟩

/-- Whole-system delay equivalence implies whole-system weak equivalence. -/
protected theorem toWeak {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} (h : DelayBisimulationEquivalent L₁ L₂) :
    WeakBisimulationEquivalent L₁ L₂ := by
  obtain ⟨rel, hb, htotal⟩ := h
  exact ⟨rel, hb.toWeak, htotal⟩

end DelayBisimulationEquivalent

namespace WeakBisimulationEquivalent

/-- Every labelled transition system is weakly bisimulation equivalent to
itself. -/
@[refl] protected theorem refl (L : LTS Obs) : WeakBisimulationEquivalent L L :=
  ⟨Eq, IsWeakBisimulation.refl L, Relator.BiTotal.refl fun _ => rfl⟩

/-- Whole-system weak bisimulation equivalence is symmetric. -/
@[symm] protected theorem symm {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} (h : WeakBisimulationEquivalent L₁ L₂) :
    WeakBisimulationEquivalent L₂ L₁ := by
  obtain ⟨rel, hb, htotal⟩ := h
  exact ⟨flip rel, hb.symm, htotal.symm fun _ _ h => h⟩

/-- Whole-system weak bisimulation equivalence is transitive. -/
@[trans] protected theorem trans {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {L₃ : LTS.{uObs, uState₃, uMove₃} Obs}
    (h₁₂ : WeakBisimulationEquivalent L₁ L₂) (h₂₃ : WeakBisimulationEquivalent L₂ L₃) :
    WeakBisimulationEquivalent L₁ L₃ := by
  obtain ⟨r₁₂, hb₁₂, ht₁₂⟩ := h₁₂
  obtain ⟨r₂₃, hb₂₃, ht₂₃⟩ := h₂₃
  exact ⟨Relation.Comp r₁₂ r₂₃, hb₁₂.comp hb₂₃,
    ht₁₂.trans (fun _ s₂ _ h₁₂ h₂₃ => ⟨s₂, h₁₂, h₂₃⟩) ht₂₃⟩

end WeakBisimulationEquivalent

/-! ## Relation to cslib

`LTS.toLts` is the projection onto `Cslib.LTS`; every correspondence below is
stated against it.  The step-level ones are definitional, and the
relation-level ones transport cslib's theory onto the notions defined above.
-/

section Cslib

/-! ### Correspondence of the strong spectrum -/

/-- A strong bisimulation is a cslib bisimulation between the two projections. -/
theorem isStrongBisimulation_iff {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop} :
    IsStrongBisimulation L₁ L₂ rel ↔ Cslib.LTS.IsBisimulation L₁.toLts L₂.toLts rel := by
  constructor
  · exact fun h _ _ hrel _ =>
      ⟨fun _ hstep => h.forward hrel hstep, fun _ hstep => h.backward hrel hstep⟩
  · intro h
    constructor
    · intro s₁ s₂ hrel label t₁ hstep
      exact (h hrel label).1 t₁ hstep
    · intro s₂ s₁ hrel label t₂ hstep
      exact (h hrel label).2 t₂ hstep

/-- Two states are strongly bisimilar exactly when they are cslib-bisimilar in the
projections. -/
theorem strongBisimilar_iff {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State} :
    StrongBisimilar L₁ L₂ s₁ s₂ ↔ Cslib.LTS.Bisimilarity L₁.toLts L₂.toLts s₁ s₂ :=
  ⟨fun ⟨rel, hb, hrel⟩ => ⟨rel, hrel, isStrongBisimulation_iff.mp hb⟩,
    fun ⟨rel, hrel, hb⟩ => ⟨rel, isStrongBisimulation_iff.mpr hb, hrel⟩⟩

/-- For image-finite systems, strong bisimilarity holds exactly when the states match at every
finite depth of cslib's bisimulation approximation. -/
theorem strongBisimilar_iff_forall_bisimilarityApprox {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} [L₁.toLts.ImageFinite] [L₂.toLts.ImageFinite]
    {s₁ : L₁.State} {s₂ : L₂.State} :
    StrongBisimilar L₁ L₂ s₁ s₂ ↔
      ∀ n : ℕ, Cslib.LTS.BisimilarityApprox L₁.toLts L₂.toLts n s₁ s₂ :=
  strongBisimilar_iff.trans (Cslib.LTS.BisimilarityApprox.omega_iff_bisimilarity.symm.trans
    Cslib.LTS.BisimilarityApprox.omega_iff)

/-! ### Correspondence of the weak spectrum -/

/-- The weak bisimulations of this file are cslib's *sw*-bisimulations: the
challenge is a single transition and the answer a weak one. -/
theorem isWeakBisimulation_iff_isSWBisimulation {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop} :
    IsWeakBisimulation L₁ L₂ rel ↔ Cslib.LTS.IsSWBisimulation L₁.toLts L₂.toLts rel := by
  constructor
  · refine fun h _ _ hrel _ => ⟨fun _ hstep => ?_, fun _ hstep => ?_⟩
    · obtain ⟨t₂, hw, hr⟩ := h.forward hrel hstep
      exact ⟨t₂, L₂.sTr_toLts_iff.mpr hw, hr⟩
    · obtain ⟨t₁, hw, hr⟩ := h.backward hrel hstep
      exact ⟨t₁, L₁.sTr_toLts_iff.mpr hw, hr⟩
  · intro h
    constructor
    · intro s₁ s₂ hrel label t₁ hstep
      obtain ⟨t₂, hs, hr⟩ := (h hrel label).1 t₁ hstep
      exact ⟨t₂, L₂.sTr_toLts_iff.mp hs, hr⟩
    · intro s₂ s₁ hrel label t₂ hstep
      obtain ⟨t₁, hs, hr⟩ := (h hrel label).2 t₂ hstep
      exact ⟨t₁, L₁.sTr_toLts_iff.mp hs, hr⟩

/-- Weak bisimulation in the single-challenge sense of this file coincides with
bisimulation of the saturated systems.  This is Sangiorgi's Lemma 4.2.10, proved
in cslib and transported here. -/
theorem isWeakBisimulation_iff {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop} :
    IsWeakBisimulation L₁ L₂ rel ↔ Cslib.LTS.IsWeakBisimulation L₁.toLts L₂.toLts rel :=
  isWeakBisimulation_iff_isSWBisimulation.trans
    Cslib.LTS.isWeakBisimulation_iff_isSWBisimulation.symm

/-- Two states are weakly bisimilar exactly when they are related by cslib's weak bisimilarity
in the projections. -/
theorem weakBisimilar_iff {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {s₁ : L₁.State} {s₂ : L₂.State} :
    WeakBisimilar L₁ L₂ s₁ s₂ ↔ Cslib.LTS.WeakBisimilarity L₁.toLts L₂.toLts s₁ s₂ :=
  ⟨fun ⟨rel, hb, hrel⟩ => ⟨rel, hrel, isWeakBisimulation_iff.mp hb⟩,
    fun ⟨rel, hrel, hb⟩ => ⟨rel, isWeakBisimulation_iff.mpr hb, hrel⟩⟩

/-! ### Bisimilarity as the largest bisimulation

cslib proves these for its own notions (`Bisimilarity.isBisimulation`,
`IsBisimulation.le_bisimilarity`, `Bisimilarity.gfp`); the correspondences above
make them available here, but stating them directly is shorter than
transporting.
-/

/-- Strong bisimilarity is itself a strong bisimulation. -/
theorem StrongBisimilar.isStrongBisimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) :
    IsStrongBisimulation L₁ L₂ (StrongBisimilar L₁ L₂) := by
  constructor
  · rintro s₁ s₂ ⟨rel, hb, hrel⟩ label t₁ hstep
    obtain ⟨t₂, hstep₂, hrel₂⟩ := hb.forward hrel hstep
    exact ⟨t₂, hstep₂, rel, hb, hrel₂⟩
  · rintro s₂ s₁ ⟨rel, hb, hrel⟩ label t₂ hstep
    obtain ⟨t₁, hstep₁, hrel₁⟩ := hb.backward hrel hstep
    exact ⟨t₁, hstep₁, rel, hb, hrel₁⟩

/-- Weak bisimilarity is itself a weak bisimulation. -/
theorem WeakBisimilar.isWeakBisimulation (L₁ : LTS.{uObs, uState₁, uMove₁} Obs)
    (L₂ : LTS.{uObs, uState₂, uMove₂} Obs) :
    IsWeakBisimulation L₁ L₂ (WeakBisimilar L₁ L₂) := by
  constructor
  · rintro s₁ s₂ ⟨rel, hb, hrel⟩ label t₁ hstep
    obtain ⟨t₂, hstep₂, hrel₂⟩ := hb.forward hrel hstep
    exact ⟨t₂, hstep₂, rel, hb, hrel₂⟩
  · rintro s₂ s₁ ⟨rel, hb, hrel⟩ label t₂ hstep
    obtain ⟨t₁, hstep₁, hrel₁⟩ := hb.backward hrel hstep
    exact ⟨t₁, hstep₁, rel, hb, hrel₁⟩

/-- Strong bisimilarity is the largest strong bisimulation. -/
theorem IsStrongBisimulation.le_strongBisimilar {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsStrongBisimulation L₁ L₂ rel) {s₁ : L₁.State} {s₂ : L₂.State} (hrel : rel s₁ s₂) :
    StrongBisimilar L₁ L₂ s₁ s₂ := ⟨rel, h, hrel⟩

/-- Weak bisimilarity is the largest weak bisimulation. -/
theorem IsWeakBisimulation.le_weakBisimilar {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs} {rel : L₁.State → L₂.State → Prop}
    (h : IsWeakBisimulation L₁ L₂ rel) {s₁ : L₁.State} {s₂ : L₂.State} (hrel : rel s₁ s₂) :
    WeakBisimilar L₁ L₂ s₁ s₂ := ⟨rel, h, hrel⟩

end Cslib

end Control

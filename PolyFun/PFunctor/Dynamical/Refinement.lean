/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Run
public import PolyFun.PFunctor.Dynamical.Simulation

/-!
# Forward simulation and safety refinement between dynamical systems

This file separates operational trace simulation from verification obligations. A forward
simulation matches every implementation step from a related pair of states with a
specification step and preserves the state relation. A safety refinement adds obligations on
initial states, assumptions, and safety. Each notion is a `Prop` predicate on a state relation,
in the style of `Cslib.LTS.IsSimulation`. Translating runs needs the relation as data.
`ForwardSimulation` stores it with a proof of
`IsForwardSimulation`, and `SafetyRefinement` holds the four obligations of
`IsSafetyRefinement` as separate fields. Instantiating the interface polynomial gives the
refinement notions of the concrete systems built on `DynSystem`, such as concurrent processes.

## Main definitions

* `PFunctor.DynSystem.IsForwardSimulation`: from related states, every implementation step
  has a specification step satisfying `matchStep` with related successors. The predicate has
  reflexivity for reflexive step relations, composition, and weakening of the matching relation.
* `PFunctor.DynSystem.ForwardSimulation`: a state relation bundled with the simulation proof.
* `PFunctor.DynSystem.ForwardSimulation.mapRun`: translate an implementation run from a related
  specification state. The laws `ForwardSimulation.stateRel_mapRun`,
  `ForwardSimulation.match_mapRun`, `ForwardSimulation.relUpTo_mapRun`, and
  `ForwardSimulation.rel_mapRun` describe how the runs match.
* `PFunctor.DynSystem.IsSafetyRefinement`: a forward simulation that
  also relates every initial implementation state to an initial specification state
  (`RelatesInitial`), preserves assumptions (`PreservesStatePred`) and reflects safety
  (`ReflectsStatePred`).
* `PFunctor.DynSystem.SafetyRefinement`: a relation stored with these four obligations.
  `SafetyRefinement.isSafetyRefinement` and `SafetyRefinement.ofIsSafetyRefinement` convert
  between the two forms.
* `PFunctor.DynSystem.ReverseSafetyRefinement`: a refinement in the opposite direction,
  at the reversed step relation. Its predicate is `IsReverseSafetyRefinement`.
* `PFunctor.DynSystem.MutualSafetyRefinement`: a refinement in each direction. Its predicate is
  `IsMutualSafetyRefinement`. Reflexivity uses reflexive step relations, symmetry swaps the
  refinements, and transitivity composes them when their composed step relations imply the
  required ones. `MutualSafetyRefinement.weakenMatch` weakens the required step relations.

## Main statements

* `PFunctor.DynSystem.SafetyRefinement.safe_of_mapRun`: from related starting states, safety
  at every state of the mapped specification run implies safety at every state of the
  implementation run.
* `PFunctor.DynSystem.IsSimulation.isForwardSimulation`: a step-synchronized simulation
  (`DynSystem.IsSimulation`, whose related states have equal `behavior` trees) is a forward
  simulation at the synchronized step relation `StepRel.sync`.
  `ForwardSimulation.ofIsSimulation` bundles it.
-/

@[expose] public section

universe u u₁ u₂ u₃ uA uB uA₂ uB₂ uA₃ uB₃

namespace PFunctor

namespace DynSystem

variable {SImpl : Type u₁} {SSpec : Type u₂}
  {p : PFunctor.{uA, uB}} {q : PFunctor.{uA₂, uB₂}}

/-! ## Relation-level obligations -/

/-- Initial-state coverage along a relation: every implementation state
selected by `initialImpl` is related by `R` to a specification state selected
by `initialSpec`. -/
def RelatesInitial (R : SImpl → SSpec → Prop)
    (initialImpl : SImpl → Prop) (initialSpec : SSpec → Prop) : Prop :=
  ∀ stImpl, initialImpl stImpl → ∃ stSpec, initialSpec stSpec ∧ R stImpl stSpec

/-- Covariant preservation of state predicates along a relation. -/
def PreservesStatePred (R : SImpl → SSpec → Prop)
    (predImpl : SImpl → Prop) (predSpec : SSpec → Prop) : Prop :=
  ∀ {stImpl stSpec}, R stImpl stSpec → predImpl stImpl → predSpec stSpec

/-- Contravariant reflection of state predicates along a relation. -/
def ReflectsStatePred (R : SImpl → SSpec → Prop)
    (predImpl : SImpl → Prop) (predSpec : SSpec → Prop) : Prop :=
  ∀ {stImpl stSpec}, R stImpl stSpec → predSpec stSpec → predImpl stImpl

/-! ## Operational forward simulation -/

/-- `IsForwardSimulation impl spec matchStep R`: the relation `R` is a
trace-theoretic forward simulation between bare dynamical systems.

Related implementation states can match every concrete implementation step by
some specification step that satisfies `matchStep` and leads to related
states. This is the dynamical-system form of CSLib's `Cslib.LTS.IsSimulation`,
with `matchStep` in place of label equality. Initial states and semantic
predicates are deliberately separate; `IsSafetyRefinement` adds them. -/
def IsForwardSimulation (impl : DynSystem SImpl p) (spec : DynSystem SSpec q)
    (matchStep : StepRel impl spec) (R : SImpl → SSpec → Prop) : Prop :=
  ∀ ⦃stImpl stSpec⦄, R stImpl stSpec →
    ∀ dImpl : p.B (impl.expose stImpl),
      ∃ dSpec : q.B (spec.expose stSpec),
        matchStep ⟨stImpl, dImpl⟩ ⟨stSpec, dSpec⟩ ∧
          R (impl.update stImpl dImpl) (spec.update stSpec dSpec)

namespace IsForwardSimulation

variable {impl : DynSystem SImpl p} {spec : DynSystem SSpec q}

/-- Equality is a forward simulation of `system` by itself, provided that
`matchStep` relates each concrete step to itself. -/
protected theorem refl {S : Type u} (system : DynSystem S p)
    (matchStep : StepRel system system := ⊤)
    (hmatch : ∀ step : system.Step, matchStep step step) :
    IsForwardSimulation system system matchStep Eq := by
  rintro st _ rfl d
  exact ⟨d, hmatch ⟨st, d⟩, rfl⟩

/-- Weaken the required step relation of a forward simulation. The state
relation is unchanged. -/
theorem weakenMatch {matchStrong matchWeak : StepRel impl spec}
    {R : SImpl → SSpec → Prop}
    (h : IsForwardSimulation impl spec matchStrong R)
    (hmatch : ∀ stepImpl stepSpec, matchStrong stepImpl stepSpec →
      matchWeak stepImpl stepSpec) :
    IsForwardSimulation impl spec matchWeak R := by
  intro stImpl stSpec hrel dImpl
  obtain ⟨dSpec, hstep, hnext⟩ := h hrel dImpl
  exact ⟨dSpec, hmatch _ _ hstep, hnext⟩

/-- Forward simulations compose through the relational composite of their state
relations, at the relational composite of their step relations. -/
protected theorem comp {STarget : Type u₃} {r : PFunctor.{uA₃, uB₃}}
    {middle : DynSystem SSpec q} {target : DynSystem STarget r}
    {matchFirst : StepRel impl middle}
    {matchSecond : StepRel middle target}
    {RFirst : SImpl → SSpec → Prop} {RSecond : SSpec → STarget → Prop}
    (second : IsForwardSimulation middle target matchSecond RSecond)
    (first : IsForwardSimulation impl middle matchFirst RFirst) :
    IsForwardSimulation impl target (StepRel.comp matchFirst matchSecond)
      (Relation.Comp RFirst RSecond) := by
  rintro stImpl stTarget ⟨stMiddle, hFirst, hSecond⟩ dImpl
  obtain ⟨dMiddle, hMatchFirst, hFirst'⟩ := first hFirst dImpl
  obtain ⟨dTarget, hMatchSecond, hSecond'⟩ := second hSecond dMiddle
  exact ⟨dTarget, ⟨⟨stMiddle, dMiddle⟩, hMatchFirst, hMatchSecond⟩,
    ⟨middle.update stMiddle dMiddle, hFirst', hSecond'⟩⟩

end IsForwardSimulation

/-- A forward simulation bundled with its state relation: the data that
`ForwardSimulation.mapRun` uses to translate implementation runs into matching
specification runs. The predicate on a given relation is
`IsForwardSimulation`. -/
-- The state universes (`u₁`, `u₂`) and the interface universes are independent.
structure ForwardSimulation (impl : DynSystem SImpl p) (spec : DynSystem SSpec q)
    (matchStep : StepRel impl spec := ⊤) where
  /-- The relation linking implementation states to specification states. -/
  StateRel : SImpl → SSpec → Prop
  /-- Every implementation step has a matching specification step that
  preserves the state relation. -/
  step : IsForwardSimulation impl spec matchStep StateRel

namespace ForwardSimulation

variable {impl : DynSystem SImpl p} {spec : DynSystem SSpec q}
  {matchStep : StepRel impl spec}

/-- Initial-state coverage by a forward simulation: every implementation state
selected by `initialImpl` is related to a specification state selected by
`initialSpec`. This is `DynSystem.RelatesInitial` at `sim.StateRel`. -/
@[deprecated DynSystem.RelatesInitial +typeChanged (since := "2026-12-01")]
def RelatesInitial (sim : ForwardSimulation impl spec matchStep)
    (initialImpl : SImpl → Prop) (initialSpec : SSpec → Prop) : Prop :=
  DynSystem.RelatesInitial sim.StateRel initialImpl initialSpec

/-- Covariant preservation of state predicates along the simulation relation:
`DynSystem.PreservesStatePred` at `sim.StateRel`. -/
@[deprecated DynSystem.PreservesStatePred +typeChanged (since := "2026-12-01")]
def PreservesStatePred (sim : ForwardSimulation impl spec matchStep)
    (predImpl : SImpl → Prop) (predSpec : SSpec → Prop) : Prop :=
  DynSystem.PreservesStatePred sim.StateRel predImpl predSpec

/-- Contravariant reflection of state predicates along the simulation relation:
`DynSystem.ReflectsStatePred` at `sim.StateRel`. -/
@[deprecated DynSystem.ReflectsStatePred +typeChanged (since := "2026-12-01")]
def ReflectsStatePred (sim : ForwardSimulation impl spec matchStep)
    (predImpl : SImpl → Prop) (predSpec : SSpec → Prop) : Prop :=
  DynSystem.ReflectsStatePred sim.StateRel predImpl predSpec

end ForwardSimulation

/-! ## Safety refinement -/

/-- `IsSafetyRefinement impl spec matchStep R`: the relation `R` is a forward
simulation from the implementation system `impl` to the specification system
`spec`, and

* every initial implementation state is related to some initial specification
  state;
* assumptions are preserved from implementation to specification;
* related safe specification states imply safe implementation states.

The parameter `matchStep` determines what behavioral information the
simulation preserves at each step: choosing different `StepRel`s recovers
event-preserving, ticket-preserving, or observation-preserving refinements. -/
-- The state universes (`u₁`, `u₂`) and the interface universes are independent.
structure IsSafetyRefinement (impl : SafetySpec.{u₁} p) (spec : SafetySpec.{u₂} q)
    (matchStep : StepRel impl.toDynSystem spec.toDynSystem)
    (R : impl.State → spec.State → Prop) : Prop where
  /-- Every implementation direction can be matched by some specification
  direction satisfying `matchStep`, preserving `R`. -/
  step : IsForwardSimulation impl.toDynSystem spec.toDynSystem matchStep R
  /-- Every initial implementation state is related to an initial
  specification state. -/
  init : RelatesInitial R impl.Init spec.Init
  /-- Ambient assumptions transfer from related implementation states to
  specification states. -/
  assumptions : PreservesStatePred R impl.Assumptions spec.Assumptions
  /-- Safety reflects from related specification states to implementation
  states. -/
  safe : ReflectsStatePred R impl.Safe spec.Safe

namespace IsSafetyRefinement

variable {impl : SafetySpec.{u₁} p} {spec : SafetySpec.{u₂} q}

/-- Equality is a safety refinement of `system` by itself, provided that
`matchStep` relates each concrete step to itself. -/
protected theorem refl (system : SafetySpec.{u} p)
    (matchStep : StepRel system.toDynSystem system.toDynSystem := ⊤)
    (hmatch : ∀ step : system.toDynSystem.Step, matchStep step step) :
    IsSafetyRefinement system system matchStep Eq where
  step := IsForwardSimulation.refl system.toDynSystem matchStep hmatch
  init st hst := ⟨st, hst, rfl⟩
  assumptions
    | rfl, h => h
  safe
    | rfl, h => h

/-- Weaken the required step relation of a safety refinement. The state
relation and the verification-policy obligations are unchanged. -/
theorem weakenMatch
    {matchStrong matchWeak : StepRel impl.toDynSystem spec.toDynSystem}
    {R : impl.State → spec.State → Prop}
    (h : IsSafetyRefinement impl spec matchStrong R)
    (hmatch : ∀ stepImpl stepSpec, matchStrong stepImpl stepSpec →
      matchWeak stepImpl stepSpec) :
    IsSafetyRefinement impl spec matchWeak R where
  step := h.step.weakenMatch hmatch
  init := h.init
  assumptions := h.assumptions
  safe := h.safe

/-- Safety refinements compose through the relational composite of their state
relations, at the relational composite of their step relations. -/
protected theorem comp {r : PFunctor.{uA₃, uB₃}} {middle : SafetySpec.{u₂} q}
    {target : SafetySpec.{u₃} r}
    {matchFirst : StepRel impl.toDynSystem middle.toDynSystem}
    {matchSecond : StepRel middle.toDynSystem target.toDynSystem}
    {RFirst : impl.State → middle.State → Prop}
    {RSecond : middle.State → target.State → Prop}
    (second : IsSafetyRefinement middle target matchSecond RSecond)
    (first : IsSafetyRefinement impl middle matchFirst RFirst) :
    IsSafetyRefinement impl target (StepRel.comp matchFirst matchSecond)
      (Relation.Comp RFirst RSecond) where
  step := second.step.comp first.step
  init stImpl hinit := by
    obtain ⟨stMiddle, hMiddleInit, hFirst⟩ := first.init stImpl hinit
    obtain ⟨stTarget, hTargetInit, hSecond⟩ := second.init stMiddle hMiddleInit
    exact ⟨stTarget, hTargetInit, stMiddle, hFirst, hSecond⟩
  assumptions := by
    rintro stImpl stTarget ⟨stMiddle, hFirst, hSecond⟩ hAssumptions
    exact second.assumptions hSecond (first.assumptions hFirst hAssumptions)
  safe := by
    rintro stImpl stTarget ⟨stMiddle, hFirst, hSecond⟩ hSafe
    exact first.safe hFirst (second.safe hSecond hSafe)

end IsSafetyRefinement

/-- `SafetyRefinement impl spec matchStep` bundles a state relation `StateRel`
with the four obligations of `IsSafetyRefinement`, stored as separate fields. It
extends the forward simulation, whose `step` field is the first obligation,
with initial-state coverage, assumption preservation, and safety reflection
along `StateRel`.

`SafetyRefinement.isSafetyRefinement` reassembles the fields into the
predicate, and `SafetyRefinement.ofIsSafetyRefinement` builds a safety
refinement from a proof of it. -/
-- The state universes (`u₁`, `u₂`) and the interface universes are independent.
structure SafetyRefinement (impl : SafetySpec.{u₁} p) (spec : SafetySpec.{u₂} q)
    (matchStep : StepRel impl.toDynSystem spec.toDynSystem := ⊤)
    extends ForwardSimulation impl.toDynSystem spec.toDynSystem matchStep where
  /-- Every initial implementation state is related to an initial
  specification state. -/
  init : RelatesInitial StateRel impl.Init spec.Init
  /-- Ambient assumptions transfer from related implementation states to
  specification states. -/
  assumptions : PreservesStatePred StateRel impl.Assumptions spec.Assumptions
  /-- Safety reflects from related specification states to implementation
  states. -/
  safe : ReflectsStatePred StateRel impl.Safe spec.Safe

namespace SafetyRefinement

variable {impl : SafetySpec.{u₁} p} {spec : SafetySpec.{u₂} q}
  {matchStep : StepRel impl.toDynSystem spec.toDynSystem}

/-- The state relation of a safety refinement satisfies `IsSafetyRefinement`. -/
theorem isSafetyRefinement (sim : SafetyRefinement impl spec matchStep) :
    IsSafetyRefinement impl spec matchStep sim.StateRel :=
  ⟨sim.step, sim.init, sim.assumptions, sim.safe⟩

/-- The safety refinement with state relation `R`, built from a proof that `R`
satisfies `IsSafetyRefinement`. -/
def ofIsSafetyRefinement {R : impl.State → spec.State → Prop}
    (h : IsSafetyRefinement impl spec matchStep R) :
    SafetyRefinement impl spec matchStep where
  StateRel := R
  step := h.step
  init := h.init
  assumptions := h.assumptions
  safe := h.safe

end SafetyRefinement

namespace ForwardSimulation

variable {impl : DynSystem SImpl p} {spec : DynSystem SSpec q}
  {matchStep : StepRel impl spec}

/-- The identity simulation on `system`, provided that `matchStep` relates
each concrete step to itself. This is the canonical witness that every system
refines itself. -/
def refl {S : Type u} (system : DynSystem S p)
    (matchStep : StepRel system system := ⊤)
    (hmatch : ∀ step : system.Step, matchStep step step) :
    ForwardSimulation system system matchStep where
  StateRel := Eq
  step := IsForwardSimulation.refl system matchStep hmatch

/-- The identity simulation using the permissive step relation. -/
def reflTop {S : Type u} (system : DynSystem S p) : ForwardSimulation system system ⊤ :=
  refl system ⊤ fun _ => trivial

/-- Weaken the required step relation of a forward simulation. The state
relation and its preservation proof are unchanged. -/
def weakenMatch
    {matchStrong matchWeak : StepRel impl spec}
    (sim : ForwardSimulation impl spec matchStrong)
    (hmatch : ∀ stepImpl stepSpec, matchStrong stepImpl stepSpec →
      matchWeak stepImpl stepSpec) :
    ForwardSimulation impl spec matchWeak where
  StateRel := sim.StateRel
  step := sim.step.weakenMatch hmatch

/-- Composition of forward simulations. The composite state relation is the
relational composite `Relation.Comp first.StateRel second.StateRel`, whose
intermediate state is the witness needed to compose the two step simulations. -/
def comp {STarget : Type u₃} {r : PFunctor.{uA₃, uB₃}}
    {middle : DynSystem SSpec q} {target : DynSystem STarget r}
    {matchFirst : StepRel impl middle}
    {matchSecond : StepRel middle target}
    (second : ForwardSimulation middle target matchSecond)
    (first : ForwardSimulation impl middle matchFirst) :
    ForwardSimulation impl target (StepRel.comp matchFirst matchSecond) where
  StateRel := Relation.Comp first.StateRel second.StateRel
  step := second.step.comp first.step

/-- Choose the matching specification direction for one implementation
direction: the specification-side step selected by the simulation for the
given implementation step. -/
noncomputable def matchDir (sim : ForwardSimulation impl spec matchStep)
    {stImpl : SImpl} {stSpec : SSpec}
    (hrel : sim.StateRel stImpl stSpec)
    (dImpl : p.B (impl.expose stImpl)) : q.B (spec.expose stSpec) :=
  Classical.choose (sim.step hrel dImpl)

/-- The chosen matching direction satisfies `matchStep` and preserves the state
relation to the next states. -/
theorem matchDir_spec (sim : ForwardSimulation impl spec matchStep)
    {stImpl : SImpl} {stSpec : SSpec}
    (hrel : sim.StateRel stImpl stSpec)
    (dImpl : p.B (impl.expose stImpl)) :
    matchStep ⟨stImpl, dImpl⟩ ⟨stSpec, sim.matchDir hrel dImpl⟩ ∧
      sim.StateRel (impl.update stImpl dImpl)
        (spec.update stSpec (sim.matchDir hrel dImpl)) :=
  Classical.choose_spec (sim.step hrel dImpl)

/-- `matchedState sim run hrel n` is the specification-side state reached after
matching the first `n` steps of the implementation run `run`, starting from an
initial related specification state witnessed by `hrel`.

This is the fundamental state-transport construction behind run-level
refinement: it recursively follows the implementation run while using the
simulation to pick matching specification directions. -/
noncomputable def matchedState (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    (n : ℕ) → {tSpec : SSpec // sim.StateRel (run.state n) tSpec}
  | 0 => ⟨stSpec, by simpa [Run.initial] using hrel⟩
  | n + 1 =>
      let prev := sim.matchedState run hrel n
      let dSpec := sim.matchDir prev.property (run.dir n)
      let hspec := sim.matchDir_spec prev.property (run.dir n)
      ⟨spec.update prev.val dSpec, by
        dsimp [dSpec]
        rw [run.next_state n]
        exact hspec.2⟩

/-- Before any steps are matched, the chosen specification state is the
initial state supplied by the caller. -/
@[simp] theorem matchedState_zero (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    (sim.matchedState run hrel 0).val = stSpec :=
  rfl

/-- The specification direction chosen to match the `n`th implementation step
of the run `run`, relative to the initial related specification state
witnessed by `hrel`. This is the stepwise witness used to build the whole
matched specification run. -/
noncomputable def matchedDir (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    q.B (spec.expose (sim.matchedState run hrel n).val) :=
  sim.matchDir (sim.matchedState run hrel n).property (run.dir n)

/-- The chosen specification state after one more matched step is obtained by
updating the previous chosen state along its matched direction. -/
@[simp] theorem matchedState_succ (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    (sim.matchedState run hrel (n + 1)).val =
      spec.update (sim.matchedState run hrel n).val (sim.matchedDir run hrel n) :=
  rfl

/-- `mapRun sim run hrel` is the specification run obtained by recursively
matching every step of the implementation run `run`, starting from an initial
related specification state witnessed by `hrel`.

So `mapRun` turns a forward simulation into an execution-level translation
from implementation runs to matching specification runs. -/
noncomputable def mapRun (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) : Run spec where
  state n := (sim.matchedState run hrel n).val
  dir n := sim.matchedDir run hrel n
  next_state _ := rfl

/-- The state of a mapped run is the state recursively chosen by the forward
simulation. -/
@[simp] theorem mapRun_state (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    (sim.mapRun run hrel).state n = (sim.matchedState run hrel n).val :=
  rfl

/-- The direction of a mapped run is the direction recursively chosen by the
forward simulation. -/
@[simp] theorem mapRun_dir (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    (sim.mapRun run hrel).dir n = sim.matchedDir run hrel n :=
  rfl

/-- A mapped run starts at the specification state supplied by the caller. -/
@[simp] theorem mapRun_initial (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    (sim.mapRun run hrel).initial = stSpec :=
  rfl

/-- At every step index `n`, the mapped specification run remains related to
the implementation run by `StateRel`. -/
theorem stateRel_mapRun (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    ∀ n, sim.StateRel (run.state n) ((sim.mapRun run hrel).state n)
  | n => (sim.matchedState run hrel n).property

/-- At every step index `n`, the mapped specification direction matches the
implementation direction by `matchStep`. This is the run-level form of the
step-matching guarantee. -/
theorem match_mapRun (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    ∀ n, matchStep ⟨run.state n, run.dir n⟩
      ⟨(sim.mapRun run hrel).state n, (sim.mapRun run hrel).dir n⟩
  | n => (sim.matchDir_spec (sim.matchedState run hrel n).property (run.dir n)).1

/-- The first `n` steps of the mapped specification run match the first `n`
implementation steps according to `matchStep`. -/
theorem relUpTo_mapRun (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    ∀ n, Run.RelUpTo matchStep run (sim.mapRun run hrel) n :=
  Run.relUpTo_of_pointwise matchStep run (sim.mapRun run hrel)
    (sim.match_mapRun run hrel)

/-- The mapped specification run matches the implementation run at every
finite prefix according to `matchStep`. -/
theorem rel_mapRun (sim : ForwardSimulation impl spec matchStep)
    (run : Run impl) {stSpec : SSpec}
    (hrel : sim.StateRel run.initial stSpec) :
    Run.Rel matchStep run (sim.mapRun run hrel) :=
  Run.rel_of_pointwise matchStep run (sim.mapRun run hrel)
    (sim.match_mapRun run hrel)

end ForwardSimulation

/-! ## Safety-specific refinement data -/

namespace SafetyRefinement

variable {impl : SafetySpec.{u₁} p} {spec : SafetySpec.{u₂} q}
  {matchStep : StepRel impl.toDynSystem spec.toDynSystem}

/-- The identity safety refinement, provided that `matchStep` relates each
concrete step to itself. -/
def refl (system : SafetySpec.{u} p)
    (matchStep : StepRel system.toDynSystem system.toDynSystem := ⊤)
    (hmatch : ∀ step : system.toDynSystem.Step, matchStep step step) :
    SafetyRefinement system system matchStep :=
  ofIsSafetyRefinement (IsSafetyRefinement.refl system matchStep hmatch)

/-- The identity safety refinement using the permissive step relation. -/
def reflTop (system : SafetySpec.{u} p) : SafetyRefinement system system ⊤ :=
  refl system ⊤ fun _ => trivial

/-- Weaken the required step relation of a safety refinement while retaining
its operational state relation and all verification-policy obligations. -/
def weakenMatch
    {matchStrong matchWeak : StepRel impl.toDynSystem spec.toDynSystem}
    (sim : SafetyRefinement impl spec matchStrong)
    (hmatch : ∀ stepImpl stepSpec, matchStrong stepImpl stepSpec →
      matchWeak stepImpl stepSpec) :
    SafetyRefinement impl spec matchWeak :=
  ofIsSafetyRefinement (sim.isSafetyRefinement.weakenMatch hmatch)

/-- Composition of safety refinements, using ordinary relational composition
on their state relations and on their concrete-step relations. -/
def comp {r : PFunctor.{uA₃, uB₃}} {middle : SafetySpec.{u₂} q}
    {target : SafetySpec.{u₃} r}
    {matchFirst : StepRel impl.toDynSystem middle.toDynSystem}
    {matchSecond : StepRel middle.toDynSystem target.toDynSystem}
    (second : SafetyRefinement middle target matchSecond)
    (first : SafetyRefinement impl middle matchFirst) :
    SafetyRefinement impl target (StepRel.comp matchFirst matchSecond) :=
  ofIsSafetyRefinement (second.isSafetyRefinement.comp first.isSafetyRefinement)

/-! The forwarding abbreviations below give `SafetyRefinement` the dot notation of the
run-translation API of `ForwardSimulation`, and show that this API comes from the underlying
forward simulation. -/

/-- The specification direction chosen by the underlying forward simulation.
This forwarding abbreviation preserves the `sim.matchDir` API for safety
refinements. -/
noncomputable abbrev matchDir (sim : SafetyRefinement impl spec matchStep)
    {stImpl : impl.State} {stSpec : spec.State}
    (hrel : sim.StateRel stImpl stSpec)
    (dImpl : p.B (impl.toDynSystem.expose stImpl)) :
      q.B (spec.toDynSystem.expose stSpec) :=
  sim.toForwardSimulation.matchDir hrel dImpl

/-- The direction chosen through a safety refinement satisfies its requested
step relation and preserves the underlying simulation relation. -/
theorem matchDir_spec (sim : SafetyRefinement impl spec matchStep)
    {stImpl : impl.State} {stSpec : spec.State}
    (hrel : sim.StateRel stImpl stSpec)
    (dImpl : p.B (impl.toDynSystem.expose stImpl)) :
    matchStep ⟨stImpl, dImpl⟩ ⟨stSpec, sim.matchDir hrel dImpl⟩ ∧
      sim.StateRel (impl.toDynSystem.update stImpl dImpl)
        (spec.toDynSystem.update stSpec (sim.matchDir hrel dImpl)) :=
  sim.toForwardSimulation.matchDir_spec hrel dImpl

/-- The related specification state constructed by the underlying forward
simulation after `n` implementation steps. -/
noncomputable abbrev matchedState (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :=
  sim.toForwardSimulation.matchedState run hrel

/-- Before any steps are matched, a safety refinement retains the
specification state supplied by the caller. -/
@[simp] theorem matchedState_zero (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :
    (sim.matchedState run hrel 0).val = stSpec :=
  sim.toForwardSimulation.matchedState_zero run hrel

/-- The direction selected by the underlying forward simulation for the `n`th
implementation step. -/
noncomputable abbrev matchedDir (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :=
  sim.toForwardSimulation.matchedDir run hrel n

/-- The chosen specification state after one more matched step is obtained by
updating the previous chosen state along its matched direction. -/
theorem matchedState_succ (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    (sim.matchedState run hrel (n + 1)).val =
      spec.toDynSystem.update (sim.matchedState run hrel n).val
        (sim.matchedDir run hrel n) :=
  sim.toForwardSimulation.matchedState_succ run hrel n

/-- Translate an implementation run using the underlying forward simulation.
This forwarding abbreviation preserves the `sim.mapRun` API for safety
refinements. -/
noncomputable abbrev mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :=
  sim.toForwardSimulation.mapRun run hrel

/-- The state of a run mapped through a safety refinement is the state chosen
by its underlying forward simulation. -/
@[simp] theorem mapRun_state (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    (sim.mapRun run hrel).state n = (sim.matchedState run hrel n).val :=
  sim.toForwardSimulation.mapRun_state run hrel n

/-- The direction of a run mapped through a safety refinement is the direction
chosen by its underlying forward simulation. -/
theorem mapRun_dir (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) (n : ℕ) :
    (sim.mapRun run hrel).dir n = sim.matchedDir run hrel n :=
  sim.toForwardSimulation.mapRun_dir run hrel n

/-- A mapped safety-specification run remains related to the implementation
run at every state index. -/
theorem stateRel_mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :
    ∀ n, sim.StateRel (run.state n) ((sim.mapRun run hrel).state n) :=
  sim.toForwardSimulation.stateRel_mapRun run hrel

/-- Every step of a mapped safety-specification run satisfies the requested
step-matching relation. -/
theorem match_mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :
    ∀ n, matchStep ⟨run.state n, run.dir n⟩
      ⟨(sim.mapRun run hrel).state n, (sim.mapRun run hrel).dir n⟩ :=
  sim.toForwardSimulation.match_mapRun run hrel

/-- Every finite prefix of the mapped run matches the corresponding
implementation prefix. -/
theorem relUpTo_mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :
    ∀ n, Run.RelUpTo matchStep run (sim.mapRun run hrel) n :=
  sim.toForwardSimulation.relUpTo_mapRun run hrel

/-- The mapped run matches the implementation run at every finite prefix. -/
theorem rel_mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :
    Run.Rel matchStep run (sim.mapRun run hrel) :=
  sim.toForwardSimulation.rel_mapRun run hrel

/-- A run mapped through a safety refinement starts at the specification state
supplied by the caller. -/
@[simp] theorem mapRun_initial (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec) :
    (sim.mapRun run hrel).initial = stSpec :=
  sim.toForwardSimulation.mapRun_initial run hrel

/-- If every state along the mapped specification run is safe, then every
state along the implementation run is safe. -/
theorem safe_of_mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec)
    (hsafe : ∀ n, spec.Safe ((sim.mapRun run hrel).state n)) :
    ∀ n, impl.Safe (run.state n)
  | n => sim.safe (sim.stateRel_mapRun run hrel n) (hsafe n)

/-- If ambient assumptions hold along an implementation run, they hold along
its mapped specification run. -/
theorem assumptions_mapRun (sim : SafetyRefinement impl spec matchStep)
    (run : Run impl.toDynSystem) {stSpec : spec.State}
    (hrel : sim.StateRel run.initial stSpec)
    (hassumptions : ∀ n, impl.Assumptions (run.state n)) :
    ∀ n, spec.Assumptions ((sim.mapRun run hrel).state n) :=
  fun n => sim.assumptions (sim.stateRel_mapRun run hrel n) (hassumptions n)

end SafetyRefinement

/-! ## Reverse and mutual safety refinement -/

/-- `ReverseSafetyRefinement impl spec matchStep` is the safety refinement from
`spec` to `impl`, with the step-matching relation reversed accordingly. It is
only a change of viewpoint, not a second primitive notion. -/
abbrev ReverseSafetyRefinement (impl : SafetySpec.{u₁} p) (spec : SafetySpec.{u₂} q)
    (matchStep : StepRel impl.toDynSystem spec.toDynSystem := ⊤) :=
  SafetyRefinement spec impl (StepRel.reverse matchStep)

/-- `IsReverseSafetyRefinement impl spec matchStep R`: the relation `R` from
`spec` states to `impl` states is a safety refinement from `spec` to `impl`,
with the step-matching relation reversed. It is the predicate form of
`ReverseSafetyRefinement`. -/
abbrev IsReverseSafetyRefinement (impl : SafetySpec.{u₁} p) (spec : SafetySpec.{u₂} q)
    (matchStep : StepRel impl.toDynSystem spec.toDynSystem)
    (R : spec.State → impl.State → Prop) : Prop :=
  IsSafetyRefinement spec impl (StepRel.reverse matchStep) R

/-- `IsMutualSafetyRefinement left right matchForth matchBack RForth RBack`:
`RForth` is a safety refinement from `left` to `right` under `matchForth`, and
`RBack` is one from `right` to `left` under `matchBack`. The two relations are
independent, so this is mutual refinement, not a coalgebraic bisimulation. -/
-- The state universes and the interface universes are independent.
structure IsMutualSafetyRefinement (left : SafetySpec.{u₁} p) (right : SafetySpec.{u₂} q)
    (matchForth : StepRel left.toDynSystem right.toDynSystem)
    (matchBack : StepRel right.toDynSystem left.toDynSystem)
    (RForth : left.State → right.State → Prop)
    (RBack : right.State → left.State → Prop) : Prop where
  /-- `RForth` is a safety refinement from `left` to `right` under `matchForth`. -/
  forth : IsSafetyRefinement left right matchForth RForth
  /-- `RBack` is a safety refinement from `right` to `left` under `matchBack`. -/
  back : IsSafetyRefinement right left matchBack RBack

namespace IsMutualSafetyRefinement

variable {left : SafetySpec.{u₁} p} {right : SafetySpec.{u₂} q}
  {matchForth : StepRel left.toDynSystem right.toDynSystem}
  {matchBack : StepRel right.toDynSystem left.toDynSystem}
  {RForth : left.State → right.State → Prop} {RBack : right.State → left.State → Prop}

/-- Swap the two sides of a mutual safety refinement. -/
protected theorem symm
    (h : IsMutualSafetyRefinement left right matchForth matchBack RForth RBack) :
    IsMutualSafetyRefinement right left matchBack matchForth RBack RForth :=
  ⟨h.back, h.forth⟩

/-- Weaken the required forward and backward step relations. Both state
relations and their verification-policy obligations are unchanged. -/
theorem weakenMatch
    {matchForthWeak : StepRel left.toDynSystem right.toDynSystem}
    {matchBackWeak : StepRel right.toDynSystem left.toDynSystem}
    (h : IsMutualSafetyRefinement left right matchForth matchBack RForth RBack)
    (hForth : ∀ stepLeft stepRight, matchForth stepLeft stepRight →
      matchForthWeak stepLeft stepRight)
    (hBack : ∀ stepRight stepLeft, matchBack stepRight stepLeft →
      matchBackWeak stepRight stepLeft) :
    IsMutualSafetyRefinement left right matchForthWeak matchBackWeak RForth RBack :=
  ⟨h.forth.weakenMatch hForth, h.back.weakenMatch hBack⟩

/-- Equality in both directions is a mutual safety refinement of `system` by
itself, provided that both step relations relate every direction to itself. -/
protected theorem refl (system : SafetySpec.{u} p)
    (matchForth : StepRel system.toDynSystem system.toDynSystem := ⊤)
    (matchBack : StepRel system.toDynSystem system.toDynSystem :=
      StepRel.reverse matchForth)
    (hForth : ∀ step : system.toDynSystem.Step, matchForth step step)
    (hBack : ∀ step : system.toDynSystem.Step, matchBack step step) :
    IsMutualSafetyRefinement system system matchForth matchBack Eq Eq :=
  ⟨.refl system matchForth hForth, .refl system matchBack hBack⟩

/-- Compose mutual safety refinements through the relational composites of
their state relations. The composed forward and backward step relations must
imply the relations required by the endpoints. -/
protected theorem trans {r : PFunctor.{uA₃, uB₃}}
    {middle : SafetySpec.{u₂} q} {target : SafetySpec.{u₃} r}
    {matchLeftMiddle : StepRel left.toDynSystem middle.toDynSystem}
    {matchMiddleLeft : StepRel middle.toDynSystem left.toDynSystem}
    {matchMiddleTarget : StepRel middle.toDynSystem target.toDynSystem}
    {matchTargetMiddle : StepRel target.toDynSystem middle.toDynSystem}
    {matchLeftTarget : StepRel left.toDynSystem target.toDynSystem}
    {matchTargetLeft : StepRel target.toDynSystem left.toDynSystem}
    {RLeftMiddle : left.State → middle.State → Prop}
    {RMiddleLeft : middle.State → left.State → Prop}
    {RMiddleTarget : middle.State → target.State → Prop}
    {RTargetMiddle : target.State → middle.State → Prop}
    (first : IsMutualSafetyRefinement left middle matchLeftMiddle matchMiddleLeft
      RLeftMiddle RMiddleLeft)
    (second : IsMutualSafetyRefinement middle target matchMiddleTarget matchTargetMiddle
      RMiddleTarget RTargetMiddle)
    (hForth : ∀ stepLeft stepTarget,
      StepRel.comp matchLeftMiddle matchMiddleTarget stepLeft stepTarget →
        matchLeftTarget stepLeft stepTarget)
    (hBack : ∀ stepTarget stepLeft,
      StepRel.comp matchTargetMiddle matchMiddleLeft stepTarget stepLeft →
        matchTargetLeft stepTarget stepLeft) :
    IsMutualSafetyRefinement left target matchLeftTarget matchTargetLeft
      (Relation.Comp RLeftMiddle RMiddleTarget) (Relation.Comp RTargetMiddle RMiddleLeft) :=
  ⟨(second.forth.comp first.forth).weakenMatch hForth,
    (first.back.comp second.back).weakenMatch hBack⟩

end IsMutualSafetyRefinement

/-- `MutualSafetyRefinement left right matchForth matchBack` packages one forward
simulation in each direction between `left` and `right`. By default, the
backward step-matching relation is the reversal of the forward one.

This is the symmetric closure of `SafetyRefinement`: each side can match the
other's executions, possibly using independent state relations. It is not a
coalgebraic bisimulation. -/
-- The state universes and the interface universes are independent.
structure MutualSafetyRefinement (left : SafetySpec.{u₁} p) (right : SafetySpec.{u₂} q)
    (matchForth : StepRel left.toDynSystem right.toDynSystem := ⊤)
    (matchBack : StepRel right.toDynSystem left.toDynSystem :=
      StepRel.reverse matchForth) where
  /-- The forward refinement: `left` refines `right` under `matchForth`. -/
  forth : SafetyRefinement left right matchForth
  /-- The reverse refinement: `right` refines `left` under `matchBack`. -/
  back : SafetyRefinement right left matchBack

namespace MutualSafetyRefinement

variable {left : SafetySpec.{u₁} p} {right : SafetySpec.{u₂} q}
  {matchForth : StepRel left.toDynSystem right.toDynSystem}
  {matchBack : StepRel right.toDynSystem left.toDynSystem}

/-- The two state relations of a mutual safety refinement satisfy
`IsMutualSafetyRefinement`. -/
theorem isMutualSafetyRefinement
    (both : MutualSafetyRefinement left right matchForth matchBack) :
    IsMutualSafetyRefinement left right matchForth matchBack
      both.forth.StateRel both.back.StateRel :=
  ⟨both.forth.isSafetyRefinement, both.back.isSafetyRefinement⟩

/-- The mutual safety refinement with state relations `RForth` and `RBack`,
built from a proof that they satisfy `IsMutualSafetyRefinement`. -/
def ofIsMutualSafetyRefinement
    {RForth : left.State → right.State → Prop} {RBack : right.State → left.State → Prop}
    (h : IsMutualSafetyRefinement left right matchForth matchBack RForth RBack) :
    MutualSafetyRefinement left right matchForth matchBack where
  forth := SafetyRefinement.ofIsSafetyRefinement h.forth
  back := SafetyRefinement.ofIsSafetyRefinement h.back

/-- Swap the two sides of a mutual safety refinement. -/
def symm (both : MutualSafetyRefinement left right matchForth matchBack) :
    MutualSafetyRefinement right left matchBack matchForth where
  forth := both.back
  back := both.forth

/-- Weaken the required forward and backward step relations without changing
either operational simulation or its verification-policy obligations. -/
def weakenMatch
    {matchForthWeak : StepRel left.toDynSystem right.toDynSystem}
    {matchBackWeak : StepRel right.toDynSystem left.toDynSystem}
    (both : MutualSafetyRefinement left right matchForth matchBack)
    (hForth : ∀ stepLeft stepRight, matchForth stepLeft stepRight →
      matchForthWeak stepLeft stepRight)
    (hBack : ∀ stepRight stepLeft, matchBack stepRight stepLeft →
      matchBackWeak stepRight stepLeft) :
    MutualSafetyRefinement left right matchForthWeak matchBackWeak where
  forth := both.forth.weakenMatch hForth
  back := both.back.weakenMatch hBack

/-- The identity mutual safety refinement on `system`, provided that both step
relations relate every direction to itself. -/
def refl (system : SafetySpec.{u} p)
    (matchForth : StepRel system.toDynSystem system.toDynSystem := ⊤)
    (matchBack : StepRel system.toDynSystem system.toDynSystem :=
      StepRel.reverse matchForth)
    (hForth : ∀ step : system.toDynSystem.Step, matchForth step step)
    (hBack : ∀ step : system.toDynSystem.Step, matchBack step step) :
    MutualSafetyRefinement system system matchForth matchBack where
  forth := SafetyRefinement.refl system matchForth hForth
  back := SafetyRefinement.refl system matchBack hBack

/-- Compose mutual safety refinements when the composed forward and backward
step relations imply the relations required by the endpoints. -/
def trans {r : PFunctor.{uA₃, uB₃}}
    {middle : SafetySpec.{u₂} q} {target : SafetySpec.{u₃} r}
    {matchLeftMiddle : StepRel left.toDynSystem middle.toDynSystem}
    {matchMiddleLeft : StepRel middle.toDynSystem left.toDynSystem}
    {matchMiddleTarget : StepRel middle.toDynSystem target.toDynSystem}
    {matchTargetMiddle : StepRel target.toDynSystem middle.toDynSystem}
    {matchLeftTarget : StepRel left.toDynSystem target.toDynSystem}
    {matchTargetLeft : StepRel target.toDynSystem left.toDynSystem}
    (first : MutualSafetyRefinement left middle matchLeftMiddle matchMiddleLeft)
    (second : MutualSafetyRefinement middle target matchMiddleTarget matchTargetMiddle)
    (hForth : ∀ stepLeft stepTarget,
      StepRel.comp matchLeftMiddle matchMiddleTarget stepLeft stepTarget →
        matchLeftTarget stepLeft stepTarget)
    (hBack : ∀ stepTarget stepLeft,
      StepRel.comp matchTargetMiddle matchMiddleLeft stepTarget stepLeft →
        matchTargetLeft stepTarget stepLeft) :
    MutualSafetyRefinement left target matchLeftTarget matchTargetLeft := by
  let composed : MutualSafetyRefinement left target
      (StepRel.comp matchLeftMiddle matchMiddleTarget)
      (StepRel.comp matchTargetMiddle matchMiddleLeft) :=
    { forth := second.forth.comp first.forth
      back := first.back.comp second.back }
  exact composed.weakenMatch hForth hBack

end MutualSafetyRefinement

/-! ## Step-synchronized simulations as forward simulations -/

/-- A synchronized same-interface simulation is a forward simulation at
`StepRel.sync`. The converse fails: a forward simulation at `StepRel.sync` may
relate states that expose different positions, provided neither position has a
direction. -/
theorem IsSimulation.isForwardSimulation
    {D₁ : DynSystem SImpl p} {D₂ : DynSystem SSpec p}
    {R : SImpl → SSpec → Prop}
    (hsim : IsSimulation D₁ D₂ R) :
    IsForwardSimulation D₁ D₂ (StepRel.sync D₁ D₂) R := fun _ _ h d₁ =>
  ⟨hsim.expose_eq h ▸ d₁, ⟨hsim.expose_eq h, (eqRec_heq _ _).symm⟩,
    hsim.update_rel h d₁⟩

/-- A synchronized simulation that relates initial states, preserves
assumptions, and reflects safety is a safety refinement at `StepRel.sync`. -/
theorem IsSimulation.isSafetyRefinement
    {S₁ : SafetySpec.{u₁} p} {S₂ : SafetySpec.{u₂} p}
    {R : S₁.State → S₂.State → Prop}
    (hsim : IsSimulation S₁.toDynSystem S₂.toDynSystem R)
    (hinit : RelatesInitial R S₁.Init S₂.Init)
    (hassumptions : PreservesStatePred R S₁.Assumptions S₂.Assumptions)
    (hsafe : ReflectsStatePred R S₁.Safe S₂.Safe) :
    IsSafetyRefinement S₁ S₂ (StepRel.sync S₁.toDynSystem S₂.toDynSystem) R :=
  ⟨hsim.isForwardSimulation, hinit, hassumptions, hsafe⟩

/-- A synchronized same-interface simulation induces an operational forward
simulation at `StepRel.sync`, with state relation `R`. -/
def ForwardSimulation.ofIsSimulation
    {D₁ : DynSystem SImpl p} {D₂ : DynSystem SSpec p}
    {R : SImpl → SSpec → Prop}
    (hsim : IsSimulation D₁ D₂ R) :
    ForwardSimulation D₁ D₂ (StepRel.sync D₁ D₂) where
  StateRel := R
  step := hsim.isForwardSimulation

/-- Lift a synchronized simulation to a safety refinement by supplying the
three verification-policy preservation properties separately. -/
def SafetyRefinement.ofIsSimulation
    {S₁ : SafetySpec.{u₁} p} {S₂ : SafetySpec.{u₂} p}
    {R : S₁.State → S₂.State → Prop}
    (hsim : IsSimulation S₁.toDynSystem S₂.toDynSystem R)
    (hinit : ∀ st₁, S₁.Init st₁ → ∃ st₂, S₂.Init st₂ ∧ R st₁ st₂)
    (hassumptions : ∀ {st₁ st₂}, R st₁ st₂ →
      S₁.Assumptions st₁ → S₂.Assumptions st₂)
    (hsafe : ∀ {st₁ st₂}, R st₁ st₂ → S₂.Safe st₂ → S₁.Safe st₁) :
    SafetyRefinement S₁ S₂ (StepRel.sync S₁.toDynSystem S₂.toDynSystem) :=
  SafetyRefinement.ofIsSafetyRefinement (hsim.isSafetyRefinement hinit hassumptions hsafe)

end DynSystem

end PFunctor

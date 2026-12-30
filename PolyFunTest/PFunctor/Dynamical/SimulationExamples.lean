/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Refinement

/-!
# Examples for simulations between dynamical systems

Regression tests: equality is a simulation of a system by itself,
`behavior_eq_of_isSimulation` turns a simulation into behaviour equality, a
coalgebra-morphism graph is a simulation preserving behaviour, and a
step-synchronized simulation embeds into the forward-simulation layer at
`StepRel.sync`. The predicate forms `IsForwardSimulation` and
`IsSafetyRefinement` compose and convert to and from the bundled structures.
On concrete systems, two relations fail `IsForwardSimulation`, two forward
simulations fail `IsSafetyRefinement`, and a forward simulation at
`StepRel.sync` is not a simulation.
-/

@[expose] public section

universe u v

namespace PFunctor

variable {S : Type u} {p : PFunctor.{u, u}}

/-- Equality is a simulation of any dynamical system by itself. -/
theorem idSim (D : DynSystem S p) : DynSystem.IsSimulation D D (· = ·) where
  expose_eq h := congrArg D.expose h
  update_rel h _ := by subst h; rfl

/-- A simulation turns into behaviour equality. -/
example (D : DynSystem S p) (s : S) : D.behavior s = D.behavior s :=
  DynSystem.behavior_eq_of_isSimulation (idSim D) rfl

/-- ...and hence observational equivalence. -/
example (D : DynSystem S p) (s : S) : DynSystem.ObsEq D D s s :=
  DynSystem.obsEq_of_isSimulation (idSim D) rfl

/-- Simulations do not require the two state types to inhabit the same
universe. -/
example {S₁ : Type u} {S₂ : Type v} {D₁ : DynSystem S₁ p} {D₂ : DynSystem S₂ p}
    {R : S₁ → S₂ → Prop} (sim : DynSystem.IsSimulation D₁ D₂ R)
    {s₁ : S₁} {s₂ : S₂} (h : R s₁ s₂) :
    D₁.behavior s₁ = D₂.behavior s₂ :=
  DynSystem.behavior_eq_of_isSimulation sim h

/-- The graph of the identity coalgebra morphism is a simulation. -/
example (D : DynSystem S p) :
    DynSystem.IsSimulation D D (fun s₁ s₂ => Coalg.Hom.id D.coalg s₁ = s₂) :=
  DynSystem.isSimulation_graph_coalgHom (Coalg.Hom.id D.coalg)

/-- Coalgebra morphisms preserve behaviour trees. -/
example (D : DynSystem S p) (s : S) :
    D.behavior (Coalg.Hom.id D.coalg s) = D.behavior s :=
  DynSystem.behavior_coalgHom (Coalg.Hom.id D.coalg) s

/-- A step-synchronized simulation is an operational forward simulation at
`StepRel.sync`. -/
example (D : DynSystem S p) :
    DynSystem.ForwardSimulation D D (DynSystem.StepRel.sync D D) :=
  DynSystem.ForwardSimulation.ofIsSimulation (idSim D)

/-- Every dynamical system operationally simulates itself. -/
def selfSimulation (D : DynSystem S p) : DynSystem.ForwardSimulation D D :=
  DynSystem.ForwardSimulation.reflTop D

/-- Mapping a run preserves the simulation relation at every step. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    {matchStep : DynSystem.StepRel impl spec}
    (sim : DynSystem.ForwardSimulation impl spec matchStep)
    (run : DynSystem.Run impl) {initialSpec : SSpec}
    (hrel : sim.StateRel run.initial initialSpec) (n : ℕ) :
    sim.StateRel (run.state n) ((sim.mapRun run hrel).state n) :=
  sim.stateRel_mapRun run hrel n

/-- The mapped run also satisfies the requested concrete-step relation. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    {matchStep : DynSystem.StepRel impl spec}
    (sim : DynSystem.ForwardSimulation impl spec matchStep)
    (run : DynSystem.Run impl) {initialSpec : SSpec}
    (hrel : sim.StateRel run.initial initialSpec) (n : ℕ) :
    matchStep ⟨run.state n, run.dir n⟩
      ⟨(sim.mapRun run hrel).state n, (sim.mapRun run hrel).dir n⟩ :=
  sim.match_mapRun run hrel n

/-- The chosen matched state and mapped run expose their supplied initial
specification state to `simp`. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    {matchStep : DynSystem.StepRel impl spec}
    (sim : DynSystem.ForwardSimulation impl spec matchStep)
    (run : DynSystem.Run impl) {initialSpec : SSpec}
    (hrel : sim.StateRel run.initial initialSpec) :
    (sim.matchedState run hrel 0).val = initialSpec ∧
      (sim.mapRun run hrel).initial = initialSpec := by
  simp

/-- The recursive state and mapped-run projections also reduce through their
named simp equations. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    {matchStep : DynSystem.StepRel impl spec}
    (sim : DynSystem.ForwardSimulation impl spec matchStep)
    (run : DynSystem.Run impl) {initialSpec : SSpec}
    (hrel : sim.StateRel run.initial initialSpec) (n : ℕ) :
    (sim.mapRun run hrel).state n = (sim.matchedState run hrel n).val ∧
      (sim.matchedState run hrel (n + 1)).val =
        spec.update (sim.matchedState run hrel n).val (sim.matchedDir run hrel n) := by
  simp

/-- The zero- and successor-step equations for finite-prefix matching are simp
rules. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    (matchStep : DynSystem.StepRel impl spec)
    (left : DynSystem.Run impl) (right : DynSystem.Run spec) (n : ℕ) :
    DynSystem.Run.RelUpTo matchStep left right 0 ∧
      (DynSystem.Run.RelUpTo matchStep left right (n + 1) ↔
        matchStep ⟨left.state 0, left.dir 0⟩ ⟨right.state 0, right.dir 0⟩ ∧
          DynSystem.Run.RelUpTo matchStep left.tail right.tail n) := by
  simp

/-- Finite-prefix matching has a pointwise elimination form. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    (matchStep : DynSystem.StepRel impl spec)
    (left : DynSystem.Run impl) (right : DynSystem.Run spec) (n : ℕ) :
    DynSystem.Run.RelUpTo matchStep left right n ↔
      ∀ k, k < n →
        matchStep ⟨left.state k, left.dir k⟩ ⟨right.state k, right.dir k⟩ :=
  DynSystem.Run.relUpTo_iff_pointwise matchStep left right n

/-- Full run matching is pointwise matching at every time index. -/
example {SImpl SSpec : Type u} {impl : DynSystem SImpl p} {spec : DynSystem SSpec p}
    (matchStep : DynSystem.StepRel impl spec)
    (left : DynSystem.Run impl) (right : DynSystem.Run spec) :
    DynSystem.Run.Rel matchStep left right ↔
      ∀ n, matchStep ⟨left.state n, left.dir n⟩ ⟨right.state n, right.dir n⟩ :=
  DynSystem.Run.rel_iff_pointwise matchStep left right

/-- The safety-refinement forwarding API has the same initial-state simp
behavior as its underlying forward simulation. -/
example {impl spec : DynSystem.SafetySpec.{u} p}
    {matchStep : DynSystem.StepRel impl.toDynSystem spec.toDynSystem}
    (sim : DynSystem.SafetyRefinement impl spec matchStep)
    (run : DynSystem.Run impl.toDynSystem) {initialSpec : spec.State}
    (hrel : sim.StateRel run.initial initialSpec) :
    (sim.matchedState run hrel 0).val = initialSpec ∧
      (sim.mapRun run hrel).initial = initialSpec := by
  simp

/-- The same synchronized simulation lifts to safety refinement once the three
verification-policy obligations are supplied. -/
example (D : DynSystem S p) :
    DynSystem.SafetyRefinement
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
      (DynSystem.StepRel.sync D D) :=
  DynSystem.SafetyRefinement.ofIsSimulation (idSim D)
    (fun st _ => ⟨st, trivial, rfl⟩) (fun _ _ => trivial) (fun _ _ => trivial)

/-- Safety refinements compose by composing their operational simulations and
their verification-policy obligations. -/
example (D : DynSystem S p) :
    let system : DynSystem.SafetySpec.{u} p :=
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
    DynSystem.SafetyRefinement system system
      (DynSystem.StepRel.comp
        (⊤ : DynSystem.StepRel system.toDynSystem system.toDynSystem)
        (⊤ : DynSystem.StepRel system.toDynSystem system.toDynSystem)) := by
  intro system
  exact (DynSystem.SafetyRefinement.reflTop system).comp
    (DynSystem.SafetyRefinement.reflTop system)

/-! ## Predicate forms -/

/-- A step-synchronized simulation is a forward simulation at `StepRel.sync`,
stated on its relation. -/
example (D : DynSystem S p) :
    DynSystem.IsForwardSimulation D D (DynSystem.StepRel.sync D D) (· = ·) :=
  (idSim D).isForwardSimulation

/-- Forward-simulation predicates compose through `Relation.Comp`, and the
composite step relation weakens to `⊤`. -/
example (D : DynSystem S p) :
    DynSystem.IsForwardSimulation D D ⊤ (Relation.Comp Eq Eq) :=
  ((DynSystem.IsForwardSimulation.refl D ⊤ fun _ => trivial).comp
    (DynSystem.IsForwardSimulation.refl D ⊤ fun _ => trivial)).weakenMatch
      fun _ _ _ => trivial

/-- The bundled operations are the predicate-level ones at the bundled
relations. -/
example (D : DynSystem S p) :
    (DynSystem.ForwardSimulation.reflTop D).StateRel = Eq ∧
      ((DynSystem.ForwardSimulation.reflTop D).comp
        (DynSystem.ForwardSimulation.reflTop D)).StateRel = Relation.Comp Eq Eq :=
  ⟨rfl, rfl⟩

/-- A synchronized simulation that meets the verification-policy obligations
is a safety refinement, stated on its relation. -/
example (D : DynSystem S p) :
    DynSystem.IsSafetyRefinement
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
      (DynSystem.StepRel.sync D D) (· = ·) :=
  (idSim D).isSafetyRefinement
    (fun st _ => ⟨st, trivial, rfl⟩) (fun _ _ => trivial) (fun _ _ => trivial)

/-- Bundling the predicate of a safety refinement recovers its state
relation. -/
example {impl spec : DynSystem.SafetySpec.{u} p}
    {matchStep : DynSystem.StepRel impl.toDynSystem spec.toDynSystem}
    (sim : DynSystem.SafetyRefinement impl spec matchStep) :
    (DynSystem.SafetyRefinement.ofIsSafetyRefinement sim.isSafetyRefinement).StateRel =
      sim.StateRel :=
  rfl

/-- Mutual safety refinement holds at the predicate level and converts to the
bundled form, whose relations are the given ones. -/
example (D : DynSystem S p) :
    let system : DynSystem.SafetySpec.{u} p :=
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
    (DynSystem.MutualSafetyRefinement.ofIsMutualSafetyRefinement
      ((DynSystem.IsMutualSafetyRefinement.refl system ⊤ ⊤
        (fun _ => trivial) (fun _ => trivial)).symm)).back.StateRel = Eq := by
  intro system
  rfl

/-! ## Relations that are not forward simulations -/

/-- One position whose directions are the booleans. -/
abbrev boolChoice : PFunctor.{0, 0} := ⟨PUnit, fun _ => Bool⟩

/-- The system whose next state is the chosen direction. -/
def chooseBool : DynSystem Bool boolChoice :=
  DynSystem.mk' (fun _ => PUnit.unit) fun _ d => d

/-- A relation must be closed under steps. Relating only `true` to `true` is
not a forward simulation: from `true` the implementation can choose `false`,
which is related to no state. -/
example : ¬ DynSystem.IsForwardSimulation chooseBool chooseBool ⊤
    (fun b₁ b₂ => b₁ = true ∧ b₂ = true) := by
  intro h
  obtain ⟨_, _, hfalse, _⟩ := h (stImpl := true) (stSpec := true) ⟨rfl, rfl⟩ false
  exact Bool.false_ne_true hfalse

/-- `IsForwardSimulation.refl` needs its reflexivity hypothesis: equality is
not a forward simulation at the empty step relation. -/
example : ¬ DynSystem.IsForwardSimulation chooseBool chooseBool ⊥ Eq := by
  intro h
  obtain ⟨_, hmatch, _⟩ := h (rfl : true = true) false
  exact hmatch

/-- `chooseBool` with every state initial and admissible, and the given safety
predicate. -/
def chooseBoolSpec (safe : Bool → Prop) : DynSystem.SafetySpec boolChoice :=
  ⟨⟨Bool, chooseBool⟩, fun _ => True, fun _ => True, safe⟩

/-- `IsSafetyRefinement` needs initial-state coverage: the empty relation is a
forward simulation, but it relates no initial state. -/
example :
    DynSystem.IsForwardSimulation chooseBool chooseBool ⊤ (fun _ _ => False) ∧
      ¬ DynSystem.IsSafetyRefinement (chooseBoolSpec fun _ => True)
        (chooseBoolSpec fun _ => True) ⊤ (fun _ _ => False) := by
  refine ⟨fun _ _ h _ => h.elim, fun h => ?_⟩
  obtain ⟨_, _, hrel⟩ := h.init true trivial
  exact hrel

/-- `IsSafetyRefinement` needs safety reflection: the full relation relates the
unsafe implementation state `false` to a safe specification state. -/
example :
    ¬ DynSystem.IsSafetyRefinement (chooseBoolSpec fun b => b = true)
      (chooseBoolSpec fun _ => True) ⊤ (fun _ _ => True) := fun h =>
  Bool.false_ne_true (h.safe (stImpl := false) (stSpec := true) trivial trivial)

/-- Two positions and no directions. -/
abbrev boolStop : PFunctor.{0, 0} := ⟨Bool, fun _ => Empty⟩

/-- The system that stays at position `b`, where no direction is available. -/
def stopAt (b : Bool) : DynSystem PUnit boolStop :=
  DynSystem.mk' (fun _ => b) fun _ d => nomatch d

/-- `IsSimulation.isForwardSimulation` has no converse: the full relation
between systems at different positions without directions is a forward
simulation at `StepRel.sync`, but not a simulation. -/
example :
    DynSystem.IsForwardSimulation (stopAt true) (stopAt false)
        (DynSystem.StepRel.sync (stopAt true) (stopAt false)) (fun _ _ => True) ∧
      ¬ DynSystem.IsSimulation (stopAt true) (stopAt false) (fun _ _ => True) :=
  ⟨fun _ _ _ d => (nomatch d),
    fun h => Bool.noConfusion (h.expose_eq (s₁ := .unit) (s₂ := .unit) trivial)⟩

/-! Concrete-step relations expose the expected relational algebra. -/

example (D : DynSystem S p) :
    DynSystem.StepRel.comp (DynSystem.StepRel.id D) ⊤ = (⊤ : DynSystem.StepRel D D) := by simp

example (D : DynSystem S p) :
    DynSystem.StepRel.reverse
        (DynSystem.StepRel.comp ⊤ (DynSystem.StepRel.id D)) = (⊤ : DynSystem.StepRel D D) := by
  simp

/-- Mutual refinements can weaken both endpoint matching relations together. -/
example (D : DynSystem S p) :
    let system : DynSystem.SafetySpec.{u} p :=
      ⟨⟨S, D⟩, fun _ => True, fun _ => True, fun _ => True⟩
    DynSystem.MutualSafetyRefinement system system
      ⊤ ⊤ := by
  intro system
  exact (DynSystem.MutualSafetyRefinement.refl system
    ⊤ ⊤ (fun _ => trivial) (fun _ => trivial)).weakenMatch
      (fun _ _ h => h) (fun _ _ h => h)

end PFunctor

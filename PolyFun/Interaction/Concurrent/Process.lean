/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.Interaction.Basic.Decoration
public import PolyFun.Interaction.Multiparty.Core
public import PolyFun.PFunctor.Dynamical.Combinators
public import PolyFun.PFunctor.Dynamical.Safety
public import PolyFun.PFunctor.Dynamical.Trajectory
public import Mathlib.Data.PFunctor.Univariate.M
/-!
# Dynamic concurrent processes

A concurrent process is a residual process that, in each state, exposes one finite sequential
interaction episode, its step. Completing the step yields the next residual state. A step is
an `Interaction.TypeTree` whose nodes carry metadata from a node context `Γ`, such as who
controls each move and what each party observes, together with a map from complete paths to the
next state. Unbounded and cyclic behavior lives in the residual state type, while each step stays
finite. One step can itself be a short protocol, for example a scheduler choice followed by a
payload choice.

The file works at two levels. `StepOver Γ P` and `ProcessOver P Γ` are generic in the node
context `Γ`. `Step Party P` and `Process P Party` fix the node context to `StepContext Party`,
whose value at a node is a `NodeProfile Party X`: the controllers of each move and the local view
of each party. A process is a `PFunctor.DynSystem` over the step polynomial
`StepOver.toPFunctor Γ`, and the dynamical-system results apply to processes directly. The
structural-tree frontend (`Interaction.Concurrent.Tree.toProcess`) and the flat machine frontend
(`Interaction.Concurrent.Machine.toProcess`) compile into processes.

## Main definitions

* `Interaction.Concurrent.NodeProfile`: the controllers and per-party views attached to one node.
* `Interaction.Concurrent.StepContext`: the node context whose value at a node is a
  `NodeProfile`.
* `Interaction.Concurrent.StepOver`: one finite step episode with node metadata in `Γ` and a
  continuation to the next state.
* `Interaction.Concurrent.StepOver.toPFunctor`: the polynomial whose application to `P` is
  `StepOver Γ P`.
* `Interaction.Concurrent.ProcessOver`: a process with state space `P` and steps over `Γ`, as a
  dynamical system over `StepOver.toPFunctor Γ`.
* `Interaction.Concurrent.ProcessOver.mapContext`: a process with its node metadata mapped along
  a context morphism.
* `Interaction.Concurrent.ProcessOver.interleave`: two processes run in one, with a scheduler
  node that picks which one takes the next step.
* `Interaction.Concurrent.ProcessOver.SafetySpec`: a process with initial states, assumptions
  and a safety predicate.
* `Interaction.Concurrent.ProcessOver.Behavior`: the terminal coalgebra of the step polynomial,
  the type of possibly infinite trees of steps.
* `Interaction.Concurrent.Step.controllerPath`: the list of controllers along one complete step
  path.
* `Interaction.Concurrent.Process`: a process whose node metadata is `StepContext Party`.

## Main statements

* `Interaction.Concurrent.StepOver.equivObj`: `StepOver Γ P` is the application of
  `StepOver.toPFunctor Γ` to `P`.
* `Interaction.Concurrent.ProcessOver.mapContext_eq_wrap`: mapping the node context is wrapping
  the dynamical system along a lens.
* `Interaction.Concurrent.ProcessOver.interleave_eq_wrap_choiceProd`: interleaving is the
  dynamical-system choice product of the two processes, wrapped along the scheduler lens.
-/

public section

universe u v w w₂ w₃

namespace Interaction
open PFunctor.FreeM.Displayed (Decoration)
namespace Concurrent

/--
`NodeAuthority Party X` records the controller-attribution part of node-local
semantic data: which parties are credited as controllers of each move
`x : X`.

This is one of the two independent layers of `NodeProfile`. It is a separate
structure so that an argument that depends only on controller attribution
(corruption policies, scheduler accountability, party-side responsibility
arguments) can take a `NodeAuthority` parameter without fixing any observation
structure.
-/
structure NodeAuthority (Party : Type u) (X : Type w) where
  /-- `controllers x` is the ordered list of parties credited as controllers of
  the move `x : X`. -/
  controllers : X → List Party := fun _ => []

/--
`NodeView Party X` records the view-attribution part of node-local
semantic data: what each party `me : Party` locally observes of the
chosen move `x : X`, expressed as a `Multiparty.ViewMode X`.

This is the second of the two independent layers of `NodeProfile`. It is a
separate structure so that an argument that depends only on local views
(information-flow arguments, projection and trace semantics, view-equivalence
proofs) can take a `NodeView` parameter without fixing any controller
attribution.

`NodeView` is not `Interaction.Multiparty.Observation X`, defined in
`PolyFun/Interaction/Multiparty/Observation.lean`. `NodeView` assigns a view to
each party at one node. An `Observation X` is one observation function
`X → Obs` packaged with its codomain `Obs`.
-/
structure NodeView (Party : Type u) (X : Type w) where
  /-- `views me` is the local view that party `me` has of the chosen move,
  expressed as a `Multiparty.ViewMode X`. -/
  views : Party → Multiparty.ViewMode X

/--
`NodeProfile Party X` records the local semantic data attached to one
sequential interaction node whose move space is `X`.

It bundles two orthogonal layers:

* `NodeAuthority Party X`: `controllers x` is the controller-path contribution
  of choosing the move `x : X`;
* `NodeView Party X`: `views me` assigns to party `me` its local view
  of the chosen move.

The two layers are separate parent structures. In many systems the first
controller in `controllers x` has local view `.pick`, but `NodeProfile` does not
require it. A coherence law of this kind can be stated as a separate
well-formedness predicate.

Because `NodeProfile` `extends` both parents, the accessors `node.controllers`
and `node.views` and the structure literal `{ controllers := ..., views := ... }`
work as if the fields were declared inline. The parent projections
`node.toNodeAuthority` and `node.toNodeView` restrict attention to one layer.
-/
structure NodeProfile (Party : Type u) (X : Type w)
    extends NodeAuthority Party X, NodeView Party X

/--
The closed-world node context of the concurrent semantics.

At a node with move space `X`, the context value is the `NodeProfile Party X`
that records:

* which parties are controllers of the chosen move, and
* what each party locally observes of that move.

`Step Party` and `Process P Party` are `StepOver` and `ProcessOver` at this
context.
-/
abbrev StepContext (Party : Type u) := fun X => NodeProfile Party X

/--
`StepOver Γ P` is one finite sequential interaction episode whose nodes are
decorated by realized context `Γ`, and whose completion produces the next
residual process state `P`.

Fields:

* `tree` is the shape of the sequential interaction episode;
* `semantics` decorates that sequential tree by node-local context `Γ`;
* `next` maps a complete path of that episode to the next residual
  process state.

The important point is that a `StepOver` is **not** restricted to a single
atomic event. One concurrent step may itself be a short sequential protocol:
for example, a scheduler choice followed by a payload choice, or a small
request/response exchange treated as one logical concurrent transition.

Use `StepOver` when a global step should keep its finite sequential structure
instead of being flattened into atomic transitions.

Polynomial reading: `StepOver Γ P` is the application to `P` of the polynomial functor
`StepOver.toPFunctor Γ` whose positions are `Γ`-decorated type trees and whose
directions over a position are paths of its underlying tree. The
`Equiv` `StepOver.equivObj` exhibits this on the nose by regrouping the
`(tree, semantics, next)` fields. The position type is itself equivalent to
`Interaction.TypeTree.Decorated Γ` via `Interaction.TypeTree.decoratedEquiv`,
identifying `StepOver` as a polynomial substrate built directly on top of
`Γ.toPFunctor`. The structure form is preserved as the working API because
its named fields support clean `{ tree := ..., semantics := ..., next := ... }`
construction at every call site, and projections such as `(mapContext f s).tree`
are definitionally equal to `s.tree`.
-/
structure StepOver (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) (P : Type v) where
  /-- The shape of the finite sequential interaction episode of this step. -/
  tree : Interaction.TypeTree.{w}
  /-- The decoration of `tree` by node-local context `Γ`. -/
  semantics : PFunctor.FreeM.Displayed.Decoration Γ tree
  /-- Maps a complete path through `tree` to the next residual process state. -/
  next : PFunctor.FreeM.Path tree → P

namespace StepOver

/--
Map the node-local context carried by a step along a realized context morphism.

This changes only the metadata decorating the step protocol. The underlying
sequential interaction tree and the continuation `next` are left unchanged.
-/
@[expose]
def mapContext
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    {P : Type v}
    (f : Interaction.TypeTree.Node.ContextHom Γ Δ)
    (step : StepOver Γ P) : StepOver Δ P where
  tree := step.tree
  semantics := PFunctor.FreeM.Displayed.Decoration.map f step.tree step.semantics
  next := step.next

end StepOver

/-- `StepOver Γ` is functorial in the continuation type: `map f` post-composes `f` after
the `next` continuation, preserving the interaction protocol and its decoration. -/
instance {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} : Functor (StepOver.{v, w, w₂} Γ) where
  map f s := { tree := s.tree, semantics := s.semantics, next := f ∘ s.next }

instance {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} :
    LawfulFunctor (StepOver.{v, w, w₂} Γ) where
  id_map _ := rfl
  comp_map _ _ _ := rfl
  map_const := rfl

namespace StepOver

/-! ### Polynomial bridge

`StepOver Γ P` is the application to `P` of the polynomial functor
`StepOver.toPFunctor Γ` whose positions are `Γ`-decorated type trees and whose
direction family at each position is the type of complete paths of
the underlying tree. The `Equiv` `StepOver.equivObj` regroups the
`(tree, semantics, next)` fields into the polynomial form
`(position, continuation)`; both roundtrips are definitionally `rfl`.

The position type `Σ tree, Decoration Γ tree` is itself equivalent to
`Interaction.TypeTree.Decorated Γ` via `Interaction.TypeTree.decoratedEquiv`,
which is the free monad on `Γ.toPFunctor` at the unit payload. This bridge
identifies `StepOver` as a polynomial substrate sitting directly on top of
`Γ.toPFunctor` while preserving the structure form's ergonomic call sites
and definitional projection equalities. -/

/-- The polynomial functor whose application to `P` is `StepOver Γ P`.

A position is a `Γ`-decorated type tree: a pair of an interaction shape
`tree : TypeTree` and a `Decoration Γ tree` of per-node `Γ`-metadata on it.
A direction over such a position is a complete path of `tree`.

Up to `Interaction.TypeTree.decoratedEquiv`, positions are exactly
`Interaction.TypeTree.Decorated Γ`, the free term of `Γ.toPFunctor` at the
unit payload. -/
@[expose, reducible]
def toPFunctor (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :
    PFunctor.{max (w+1) w₂, w} where
  A := Σ tree : Interaction.TypeTree.{w}, PFunctor.FreeM.Displayed.Decoration Γ tree
  B := fun p => PFunctor.FreeM.Path p.1

/-- The polynomial lens induced by mapping the metadata decorating every node
of a step. Its position map applies `Decoration.map`; its direction pullback is
the identity because the underlying type tree is unchanged. -/
@[expose]
def mapContextLens
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    (f : Interaction.TypeTree.Node.ContextHom Γ Δ) :
    PFunctor.Lens (toPFunctor Γ) (toPFunctor Δ) where
  toFunA position :=
    ⟨position.1, PFunctor.FreeM.Displayed.Decoration.map
      f position.1 position.2⟩
  toFunB _ direction := direction

/-- `StepOver Γ P` is exactly `(StepOver.toPFunctor Γ).Obj P`, exhibiting
the step-over structure as a polynomial application.

The forward direction regroups the `(tree, semantics, next)` fields into
the polynomial form `(position, continuation)`, and the inverse unpacks
them again. Both roundtrips are definitionally `rfl`. -/
@[expose, simps]
def equivObj {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} {P : Type v} :
    StepOver.{v, w, w₂} Γ P ≃ (StepOver.toPFunctor Γ).Obj P where
  toFun s := ⟨⟨s.tree, s.semantics⟩, s.next⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The position type of `StepOver.toPFunctor Γ` is the same data as a
`Γ`-decorated type tree, via `Interaction.TypeTree.decoratedEquiv`. This is the
bridge that identifies the `StepOver` polynomial as a substrate built on
top of `Γ.toPFunctor`. -/
def equivPositions (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :
    (StepOver.toPFunctor Γ).A ≃ Interaction.TypeTree.Decorated Γ :=
  Interaction.TypeTree.decoratedEquiv.symm

end StepOver

/--
`ProcessOver P Γ` is a continuation-based concurrent process with residual
state space `P`, whose current step episodes are decorated by realized context
`Γ`: a dynamical system over the step polynomial `StepOver.toPFunctor Γ`.

From any residual process state `p : P`, the process exposes exactly one
step protocol `step p : StepOver Γ P`. Running that step to completion
produces the next residual state.

A `ProcessOver` is a system whose behavior unfolds as a sequence of finite step
protocols. Structural trees (`Tree.toProcess`) and flat machines
(`Machine.toProcess`) compile into processes, each with its own choice of
node-local context.

Being a `PFunctor.DynSystem`, the whole dynamical-system toolkit applies to
processes directly: the coalgebra structure map (`DynSystem.out`, with its
coalgebra packaging `DynSystem.coalg`), terminal-coalgebra behavior and
observational equivalence (`DynSystem.behavior`, `DynSystem.ObsEq`), finite
and infinite orbits (`DynSystem.Prefix`, `DynSystem.Run`), and transition
metadata (`DynSystem.EventMap`, `DynSystem.SafetySpec`, …). The `StepOver`-shaped
views of the coalgebra structure map are `ProcessOver.step` and
`ProcessOver.ofStep`.
-/
abbrev ProcessOver (P : Type v) (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :=
  PFunctor.DynSystem P (StepOver.toPFunctor Γ)

namespace ProcessOver

/-- The type of residual process states: the process's state-space parameter,
exposed under its dynamical name for dot notation at use sites. -/
-- The process argument exists only to support dot notation; the state space is
-- fully determined by the parameter `P`.
abbrev Proc {P : Type v} {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (_process : ProcessOver.{v, w, w₂} P Γ) : Type v :=
  P

/-- The step protocol exposed at each residual state, whose completion yields
the next state: the `StepOver`-shaped view of the coalgebra structure map.

Reducible so that it unfolds during unification and instance search. -/
@[expose, reducible]
def step {P : Type v} {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (process : ProcessOver.{v, w, w₂} P Γ) (p : process.Proc) :
    StepOver Γ process.Proc :=
  ⟨(process.expose p).1, (process.expose p).2, process.update p⟩

/-- Build a process from a state space and a step-protocol assignment. This is
the `StepOver`-shaped constructor inverse to `ProcessOver.step`; both round
trips hold definitionally (`step_ofStep`, `ofStep_step`).

Reducible so that it unfolds during unification and instance search. -/
@[expose, reducible]
def ofStep {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (Proc : Type v) (step : Proc → StepOver Γ Proc) : ProcessOver.{v, w, w₂} Proc Γ :=
  PFunctor.DynSystem.mk'
    (fun p => ⟨(step p).tree, (step p).semantics⟩)
    (fun p => (step p).next)

@[simp] theorem step_ofStep
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (Proc : Type v) (f : Proc → StepOver Γ Proc) :
    (ofStep Proc f).step = f := rfl

@[simp] theorem ofStep_step
    {P : Type v} {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (process : ProcessOver.{v, w, w₂} P Γ) :
    ofStep process.Proc process.step = process := rfl

/-- Processes with pointwise-equal step assignments on the same state space are
equal. -/
theorem ofStep_congr
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Proc : Type v} {f g : Proc → StepOver Γ Proc}
    (h : ∀ p, f p = g p) : ofStep Proc f = ofStep Proc g :=
  congrArg _ (funext h)

/--
Map the node-local context carried by a process along a realized context
morphism.

This changes only the metadata exposed at each step. The residual state space
and transition structure are preserved.
-/
@[expose]
def mapContext
    {P : Type v}
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    (f : Interaction.TypeTree.Node.ContextHom Γ Δ)
    (process : ProcessOver P Γ) : ProcessOver P Δ :=
  ofStep process.Proc fun p => (process.step p).mapContext f

/-- Mapping a process context is exactly dynamical-system wrapping along the
polynomial lens induced by the context morphism. -/
theorem mapContext_eq_wrap
    {P : Type v}
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    (f : Interaction.TypeTree.Node.ContextHom Γ Δ)
    (process : ProcessOver P Γ) :
    process.mapContext f = process.wrap (StepOver.mapContextLens f) := rfl

/--
Binary-choice interleaving of two processes with different node contexts.

Given processes `p₁` over `Γ₁` and `p₂` over `Γ₂`, context morphisms mapping
each into a common target context `Δ`, and a scheduler decoration in `Δ` for
the `ULift Bool` choice node, produce a single `ProcessOver (P₁ × P₂) Δ` whose state
space is `p₁.Proc × p₂.Proc`.

At each step, a scheduler node chooses left (`true`) or right (`false`), then
the selected subprocess's step protocol runs with its decoration mapped into
`Δ`. Only the selected component of the product state advances.
-/
@[expose]
def interleave
    {P₁ P₂ : Type v}
    {Γ₁ Γ₂ Δ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (p₁ : ProcessOver.{v, w, w₂} P₁ Γ₁)
    (p₂ : ProcessOver.{v, w, w₂} P₂ Γ₂)
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Δ)
    (schedulerCtx : Δ (ULift.{w} Bool)) : ProcessOver.{v, w, w₂} (P₁ × P₂) Δ :=
  ofStep (p₁.Proc × p₂.Proc) fun (s₁, s₂) =>
    let step₁ := p₁.step s₁
    let step₂ := p₂.step s₂
    { tree := .node (ULift.{w} Bool) fun
        | ⟨true⟩ => step₁.tree
        | ⟨false⟩ => step₂.tree
      semantics :=
        ⟨schedulerCtx, fun
          | ⟨true⟩ => PFunctor.FreeM.Displayed.Decoration.map f₁ step₁.tree step₁.semantics
          | ⟨false⟩ => PFunctor.FreeM.Displayed.Decoration.map f₂ step₂.tree step₂.semantics⟩
      next := fun
        | ⟨⟨true⟩, tr⟩ => (step₁.next tr, s₂)
        | ⟨⟨false⟩, tr⟩ => (s₁, step₂.next tr) }

/-- Post-composing `mapContext g` distributes over `interleave`: the result is
the same interleaving with each injection post-composed with `g`. -/
theorem mapContext_interleave
    {P₁ P₂ : Type v}
    {Γ₁ Γ₂ Δ Δ' : Interaction.TypeTree.Node.Context.{w, w₂}}
    (p₁ : ProcessOver.{v, w, w₂} P₁ Γ₁) (p₂ : ProcessOver.{v, w, w₂} P₂ Γ₂)
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Δ)
    (sched : Δ (ULift.{w} Bool))
    (g : Interaction.TypeTree.Node.ContextHom Δ Δ') :
    (p₁.interleave p₂ f₁ f₂ sched).mapContext g =
      p₁.interleave p₂
        (Interaction.TypeTree.Node.ContextHom.comp g f₁)
        (Interaction.TypeTree.Node.ContextHom.comp g f₂)
        (g _ sched) := by
  simp only [mapContext, interleave, StepOver.mapContext]
  refine ofStep_congr fun ⟨s₁, s₂⟩ => ?_
  dsimp only [ofStep, PFunctor.DynSystem.expose_mk', PFunctor.DynSystem.update_mk']
  congr 1
  rw [PFunctor.FreeM.Displayed.Decoration.map_liftBind]
  congr 1; funext ⟨b⟩
  cases b
  · exact PFunctor.FreeM.Displayed.Decoration.map_comp
        (P := Interaction.TypeTree.basePFunctor) (α := PUnit.{w+1})
        g f₂ _ _
  · exact PFunctor.FreeM.Displayed.Decoration.map_comp
        (P := Interaction.TypeTree.basePFunctor) (α := PUnit.{w+1})
        g f₁ _ _

/-- Pre-composing both operands with `mapContext` distributes into the
`interleave` injections via `ContextHom.comp`. -/
theorem interleave_mapContext
    {P₁ P₂ : Type v}
    {Γ₁ Γ₁' Γ₂ Γ₂' Δ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (p₁ : ProcessOver.{v, w, w₂} P₁ Γ₁) (p₂ : ProcessOver.{v, w, w₂} P₂ Γ₂)
    (g₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Γ₁')
    (g₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Γ₂')
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁' Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂' Δ)
    (sched : Δ (ULift.{w} Bool)) :
    (p₁.mapContext g₁).interleave (p₂.mapContext g₂) f₁ f₂ sched =
      p₁.interleave p₂
        (Interaction.TypeTree.Node.ContextHom.comp f₁ g₁)
        (Interaction.TypeTree.Node.ContextHom.comp f₂ g₂)
        sched := by
  simp only [mapContext, interleave, StepOver.mapContext]
  refine ofStep_congr fun ⟨s₁, s₂⟩ => ?_
  dsimp only [ofStep, PFunctor.DynSystem.expose_mk', PFunctor.DynSystem.update_mk']
  congr 1
  · congr 1; funext ⟨b⟩
    cases b
    · exact PFunctor.FreeM.Displayed.Decoration.map_comp
        (P := Interaction.TypeTree.basePFunctor) (α := PUnit.{w+1})
        f₂ g₂ _ _
    · exact PFunctor.FreeM.Displayed.Decoration.map_comp
        (P := Interaction.TypeTree.basePFunctor) (α := PUnit.{w+1})
        f₁ g₁ _ _
  · funext ⟨⟨b⟩, tr⟩; cases b <;> rfl

/-- Specialization of `interleave_mapContext` when only the left operand
is pre-composed with `mapContext`. -/
theorem interleave_mapContext_left
    {P₁ P₂ : Type v}
    {Γ₁ Γ₁' Γ₂ Δ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (p₁ : ProcessOver.{v, w, w₂} P₁ Γ₁) (p₂ : ProcessOver.{v, w, w₂} P₂ Γ₂)
    (g₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Γ₁')
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁' Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Δ)
    (sched : Δ (ULift.{w} Bool)) :
    (p₁.mapContext g₁).interleave p₂ f₁ f₂ sched =
      p₁.interleave p₂
        (Interaction.TypeTree.Node.ContextHom.comp f₁ g₁)
        f₂
        sched := by
  simp only [mapContext, interleave, StepOver.mapContext]
  refine ofStep_congr fun ⟨s₁, s₂⟩ => ?_
  dsimp only [ofStep, PFunctor.DynSystem.expose_mk', PFunctor.DynSystem.update_mk']
  congr 1
  · congr 1; funext ⟨b⟩
    cases b <;> dsimp
    exact PFunctor.FreeM.Displayed.Decoration.map_comp
        (P := Interaction.TypeTree.basePFunctor) (α := PUnit.{w+1})
        f₁ g₁ _ _
  · funext ⟨⟨b⟩, tr⟩; cases b <;> rfl

/-- Specialization of `interleave_mapContext` when only the right operand
is pre-composed with `mapContext`. -/
theorem interleave_mapContext_right
    {P₁ P₂ : Type v}
    {Γ₁ Γ₂ Γ₂' Δ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (p₁ : ProcessOver.{v, w, w₂} P₁ Γ₁) (p₂ : ProcessOver.{v, w, w₂} P₂ Γ₂)
    (g₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Γ₂')
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂' Δ)
    (sched : Δ (ULift.{w} Bool)) :
    p₁.interleave (p₂.mapContext g₂) f₁ f₂ sched =
      p₁.interleave p₂
        f₁
        (Interaction.TypeTree.Node.ContextHom.comp f₂ g₂)
        sched := by
  simp only [mapContext, interleave, StepOver.mapContext]
  refine ofStep_congr fun ⟨s₁, s₂⟩ => ?_
  dsimp only [ofStep, PFunctor.DynSystem.expose_mk', PFunctor.DynSystem.update_mk']
  congr 1
  · congr 1; funext ⟨b⟩
    cases b <;> dsimp
    exact PFunctor.FreeM.Displayed.Decoration.map_comp
        (P := Interaction.TypeTree.basePFunctor) (α := PUnit.{w+1})
        f₂ g₂ _ _
  · funext ⟨⟨b⟩, tr⟩; cases b <;> rfl

/--
The wiring lens implementing scheduler-tagged interleaving: at a pair of
decorated step type trees, the position is one `ULift Bool` scheduler node whose
branches are the two trees with decorations mapped into the common context,
and a path of that node projects back to the chosen side's path.

`interleave` is the `wrap` of `choiceProd` along this lens
(`interleave_eq_wrap_choiceProd`).
-/
def interleaveLens
    {Γ₁ Γ₂ Δ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Δ)
    (schedulerCtx : Δ (ULift.{w} Bool)) :
    PFunctor.Lens
      (PFunctor.prod (StepOver.toPFunctor Γ₁) (StepOver.toPFunctor Γ₂))
      (StepOver.toPFunctor Δ) where
  toFunA := fun (a₁, a₂) =>
    ⟨.node (ULift.{w} Bool) fun
        | ⟨true⟩ => a₁.1
        | ⟨false⟩ => a₂.1,
      ⟨schedulerCtx, fun
        | ⟨true⟩ => PFunctor.FreeM.Displayed.Decoration.map f₁ a₁.1 a₁.2
        | ⟨false⟩ => PFunctor.FreeM.Displayed.Decoration.map f₂ a₂.1 a₂.2⟩⟩
  toFunB := fun (_, _) => fun
    | ⟨⟨true⟩, tr⟩ => .inl tr
    | ⟨⟨false⟩, tr⟩ => .inr tr

/-- `interleave` factors through the dynamical-system layer: it is the
asynchronous choice `choiceProd` of the two processes, wrapped along the
scheduler wiring lens `interleaveLens`. -/
theorem interleave_eq_wrap_choiceProd
    {P₁ P₂ : Type v}
    {Γ₁ Γ₂ Δ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (p₁ : ProcessOver.{v, w, w₂} P₁ Γ₁)
    (p₂ : ProcessOver.{v, w, w₂} P₂ Γ₂)
    (f₁ : Interaction.TypeTree.Node.ContextHom Γ₁ Δ)
    (f₂ : Interaction.TypeTree.Node.ContextHom Γ₂ Δ)
    (schedulerCtx : Δ (ULift.{w} Bool)) :
    p₁.interleave p₂ f₁ f₂ schedulerCtx
      = PFunctor.DynSystem.wrap (interleaveLens f₁ f₂ schedulerCtx)
          (PFunctor.DynSystem.choiceProd p₁ p₂) := by
  refine Eq.trans (ofStep_congr fun (s₁, s₂) => ?_)
    (ofStep_step (PFunctor.DynSystem.wrap (interleaveLens f₁ f₂ schedulerCtx)
      (PFunctor.DynSystem.choiceProd p₁ p₂)))
  change _ = StepOver.mk _ _ _
  refine congrArg (StepOver.mk _ _) ?_
  funext tr
  obtain ⟨⟨b⟩, tail⟩ := tr
  cases b <;> rfl

/--
A stable external label for each complete step path of a process: the
dynamical-system `EventMap` at the step polynomial, where a transition is a
complete step path.

The point of an `EventMap` is to attach one comparison-friendly label to a
whole step, independently of how much internal sequential structure that step
contains.
-/
abbrev EventMap {P : Type v} {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (process : ProcessOver.{v, w, w₂} P Γ) (Event : Type w₃) :=
  PFunctor.DynSystem.EventMap process Event

/--
A stable ticket for each complete step path of a process: the
dynamical-system `TicketMap` at the step polynomial.

Fairness and liveness are stated in terms of tickets. A ticket names a step
with one type for all states, while the type of frontier events changes from
state to state.
-/
abbrev TicketMap {P : Type v} {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (process : ProcessOver.{v, w, w₂} P Γ) (Ticket : Type w₃) :=
  PFunctor.DynSystem.TicketMap process Ticket

/--
`StepRel left right` relates concrete process steps: each argument
contains the source process state together with the complete path chosen
at that state. It specializes dynamical-system `StepRel` to the step
polynomial; including the source states lets relations inspect the contexts in
which dependent paths are available.

Refinement proofs match steps through such a relation. It assumes no controller
or observation structure. Relations on controllers or observations are special
cases, obtained by projecting the contexts into `StepContext`.
-/
abbrev StepRel
    {P₁ P₂ : Type v}
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    (left : ProcessOver P₁ Γ) (right : ProcessOver P₂ Δ) :=
  PFunctor.DynSystem.StepRel left right

namespace StepRel

/-- Reverse a step-matching relation by flipping its two path
arguments. -/
abbrev reverse
    {P₁ P₂ : Type v}
    {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    {Δ : Interaction.TypeTree.Node.Context.{w, w₃}}
    {left : ProcessOver P₁ Γ} {right : ProcessOver P₂ Δ}
    (rel : StepRel left right) :
    StepRel right left :=
  PFunctor.DynSystem.StepRel.reverse rel

end StepRel

set_option linter.checkUnivs false in
/--
`ProcessOver.Labeled` is a process equipped with a stable external event label
for each complete step path: the dynamical-system `Labeled` bundle at the
step polynomial. The underlying process is `Labeled.toProcess`.
-/
-- The process state/message universes and the event-label universe are independent.
abbrev Labeled (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :=
  PFunctor.DynSystem.Labeled.{v} (StepOver.toPFunctor Γ)

/-- The underlying process of a labeled process. -/
abbrev Labeled.toProcess {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (labeled : Labeled Γ) : ProcessOver labeled.State Γ :=
  labeled.toDynSystem

set_option linter.checkUnivs false in
/--
`ProcessOver.Ticketed` is a process equipped with a stable ticket for each
complete step path: the dynamical-system `Ticketed` bundle at the step
polynomial. The underlying process is `Ticketed.toProcess`.

Fairness and liveness conditions are stated in terms of these tickets.
-/
-- The process state/message universes and the ticket universe are independent.
abbrev Ticketed (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :=
  PFunctor.DynSystem.Ticketed.{v} (StepOver.toPFunctor Γ)

/-- The underlying process of a ticketed process. -/
abbrev Ticketed.toProcess {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : Ticketed Γ) : ProcessOver ticketed.State Γ :=
  ticketed.toDynSystem

/--
`ProcessOver.SafetySpec Γ` is a process-level safety-verification problem:
dynamics, initial states, ambient assumptions, and a safety predicate. The
underlying process is `SafetySpec.toProcess`.
-/
abbrev SafetySpec (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :=
  PFunctor.DynSystem.SafetySpec.{v} (StepOver.toPFunctor Γ)

/-- The underlying process of a verification-oriented system. -/
abbrev SafetySpec.toProcess {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : SafetySpec Γ) : ProcessOver system.State Γ :=
  system.toDynSystem

/-- The residual state space of a system's underlying process. -/
abbrev SafetySpec.Proc {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : SafetySpec Γ) : Type _ :=
  system.toProcess.Proc

/-- The step protocol of a system's underlying process. -/
abbrev SafetySpec.step {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (system : SafetySpec Γ) (p : system.Proc) : StepOver Γ system.Proc :=
  system.toProcess.step p

/-! ### Polynomial-coalgebra behavior

`StepOver.toPFunctor Γ` exhibits one episode of `Γ`-decorated
interaction as a polynomial functor. Its terminal coalgebra is the M-type
`PFunctor.M (StepOver.toPFunctor Γ)`: the type of all possibly-infinite
trees of step protocols.

Since a `ProcessOver P Γ` is a dynamical system over this polynomial, the
terminal-coalgebra semantics comes directly from the dynamical-system layer:
`process.behavior : process.Proc → Behavior Γ` is `PFunctor.DynSystem.behavior`,
its defining equation is `DynSystem.dest_behavior`, the "bisimulation by
uniqueness" principle is `DynSystem.behavior_unique`, and equality of behavior
trees is the canonical observational equivalence `DynSystem.ObsEq`. A
same-interface `DynSystem.IsSimulation` implies this equality; mutual safety
refinement instead expresses two-way existential trace matching and is not a
coalgebraic bisimulation. -/

/-- The terminal coalgebra of `StepOver.toPFunctor Γ`: the type of
possibly-infinite trees of `Γ`-decorated step protocols. Each such tree
records one complete observable behavior of a `ProcessOver P Γ` from a
chosen seed state, the target of `PFunctor.DynSystem.behavior`. -/
abbrev Behavior (Γ : Interaction.TypeTree.Node.Context.{w, w₂}) :
    Type (max (w + 1) w₂) :=
  PFunctor.M (StepOver.toPFunctor Γ)

end ProcessOver

/--
The closed-world specialization of `StepOver`.

Here the node context is fixed to `StepContext Party`: every node carries
the usual controller-path and local-view data for that party universe.
-/
abbrev Step (Party : Type u) (P : Type v) :=
  StepOver (StepContext Party) P

namespace Step

/-- Recursively walk a path alongside its decoration, concatenating the
controller list recorded at each visited node into the accumulated path.

Auxiliary for `Step.controllerPath`. -/
private def controllerPathAux {Party : Type u} :
    {tree : Interaction.TypeTree.{w}} →
    PFunctor.FreeM.Displayed.Decoration (StepContext Party) tree →
    PFunctor.FreeM.Path tree →
    List Party
  | .done, _, _ => []
  | .node _ _, ⟨node, restSemantics⟩, ⟨x, tail⟩ =>
      node.controllers x ++ controllerPathAux (restSemantics x) tail

/--
`controllerPath step tr` is the controller sequence exposed by the concrete
step path `tr`.

Every visited node contributes the controller list recorded for the chosen
move at that node. These per-node contributions are concatenated along the
whole step path.

So if a step internally consists of, say, "the scheduler chooses a branch,
then Alice chooses a payload", the controller path records both pieces in
order.
-/
def controllerPath {Party : Type u} {P : Type v} (step : Step Party P) :
    PFunctor.FreeM.Path step.tree → List Party :=
  fun tr => controllerPathAux step.semantics tr

/--
`currentController? step tr` is the head of the controller path exposed by the
concrete path `tr`, if such a controller exists.

This is the most immediate "who controlled this step?" projection. It is only
the first controller because one step may internally contain several
controlled subchoices.
-/
def currentController? {Party : Type u} {P : Type v} (step : Step Party P)
    (tr : PFunctor.FreeM.Path step.tree) : Option Party :=
  step.controllerPath tr |>.head?
end Step

namespace StepOver

/--
Closed-world controller-path projection for a `StepOver` specialized to
`StepContext Party`.

This projection lets closed-world code write
`(process.step p).controllerPath tr` directly.
-/
abbrev controllerPath {Party : Type u} {P : Type v}
    (step : StepOver (StepContext Party) P) :
    PFunctor.FreeM.Path step.tree → List Party :=
  Step.controllerPath step

/--
Closed-world current-controller projection for a `StepOver` specialized to
`StepContext Party`.
-/
abbrev currentController? {Party : Type u} {P : Type v}
    (step : StepOver (StepContext Party) P)
    (tr : PFunctor.FreeM.Path step.tree) : Option Party :=
  Step.currentController? step tr

end StepOver

/--
The closed-world specialization of `ProcessOver`, with residual state space
`P`.

Every node of its steps carries the controllers of each move and the local view
of each party.
-/
-- The `Party` universe and the process's state/message universes are independent.
abbrev Process (P : Type v) (Party : Type u) :=
  ProcessOver P (StepContext Party)

namespace Process

/--
A stable external label for each complete closed-world process step.
-/
abbrev EventMap {P : Type v} {Party : Type u}
    (process : Process P Party) (Event : Type w₂) :=
  ProcessOver.EventMap process Event

/--
A stable ticket for each complete closed-world process step.
-/
abbrev TicketMap {P : Type v} {Party : Type u}
    (process : Process P Party) (Ticket : Type w₂) :=
  ProcessOver.TicketMap process Ticket

/--
The closed-world specialization of `ProcessOver.StepRel`.
-/
abbrev StepRel {P₁ P₂ : Type v} {Party : Type u}
    (left : Process P₁ Party) (right : Process P₂ Party) :=
  ProcessOver.StepRel left right

set_option linter.checkUnivs false in
/--
`Process.Labeled` is a closed-world process together with a stable event label
for each complete step path.
-/
-- The `Party` universe and the event/process universes are independent.
abbrev Labeled (Party : Type u) :=
  ProcessOver.Labeled (StepContext Party)

set_option linter.checkUnivs false in
/--
`Process.Ticketed` is a closed-world process together with a stable ticket for
each complete step path.

Fairness and liveness conditions are stated in terms of these tickets.
-/
-- The `Party` universe and the ticket/process universes are independent.
abbrev Ticketed (Party : Type u) :=
  ProcessOver.Ticketed (StepContext Party)

set_option linter.checkUnivs false in
/--
`Process.SafetySpec` is a closed-world process-level safety-verification
problem.

Its parent field `toMachine` holds the dynamics, read as a process by
`ProcessOver.SafetySpec.toProcess`. The remaining fields are verification
metadata on top of that semantics:

* `Init` marks initial residual states;
* `Assumptions` records ambient assumptions on states;
* `Safe` is the state predicate to be established.

This keeps the semantic object and the proof obligations separate while still
bundling them in one place for refinement and liveness statements.
-/
-- The `Party` universe and the process's state/message universes are independent.
abbrev SafetySpec (Party : Type u) :=
  ProcessOver.SafetySpec (StepContext Party)

end Process
end Concurrent
end Interaction

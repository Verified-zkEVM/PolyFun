/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.Node
public import PolyFun.Interaction.Basic.Syntax

/-!
# Functorial local syntax over interaction trees

A `ShapeOver l Agent Γ` is local syntax (`Interaction.SyntaxOver`, in
`PolyFun/Interaction/Basic/Syntax.lean`) together with a map on continuations: a function on the
continuation payloads at a node transforms the local node object, with the agent, the control
position, the node data and the runtime directions unchanged. This map is exactly the extra
structure needed for generic output transport, such as `Interaction.ShapeOver.mapOutput` in
`PolyFun/Interaction/Basic/StrategyOver.lean`.

Many interaction objects are syntax without being shapes in this sense. If recursive
continuations are hidden under an opaque outer constructor, a generic continuation map may not
exist. For this reason `SyntaxOver` is the base layer, and `ShapeOver` is the stronger interface
used when continuations can be mapped.

## Main definitions

* `Interaction.ShapeOver`: local syntax with a map on continuations.
* `Interaction.ShapeOver.forAgent`: restrict a shape to one agent.
* `Interaction.ShapeOver.comap`: reindex a shape along a map of node data.

## Implementation notes

`ShapeOver` keeps the suffix form because it is the functorial refinement of syntax. A
`TypeTree.Decoration.Over`, by contrast, is dependent data over a fixed base decoration value.
-/

public section

universe a vΓ vΔ vΛ w uA uB uA₂ uB₂

namespace Interaction

open PFunctor

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}

/--
`ShapeOver l Agent Γ` is functorial local syntax over an arbitrary control
polynomial executed through a runtime lens `l`.

It refines `SyntaxOver l Agent Γ` with a node-level continuation map. At a
control position `pos : P.A`, recursive continuations are indexed by runtime
directions `Q.B (l.toFunA pos)`, and the lens determines which control child
each runtime direction selects.
-/
structure ShapeOver
    (l : PFunctor.Lens P Q)
    (Agent : Type a)
    (Γ : P.A → Type vΓ) extends SyntaxOver l Agent Γ where
  /--
  Transform the recursive continuation payload of one local node object.
  The agent, control position, node-local context, and runtime move shape are
  unchanged.
  -/
  map :
    {agent : Agent} →
    {pos : P.A} →
    {γ : Γ pos} →
    {A B : Q.B (l.toFunA pos) → Type w} →
    (∀ d, A d → B d) →
    Node agent pos γ A →
    Node agent pos γ B

namespace ShapeOver

variable {l : PFunctor.Lens P Q}
variable {Agent : Type a} {Γ : P.A → Type vΓ}

instance : Coe (ShapeOver l Agent Γ) (SyntaxOver l Agent Γ) where
  coe := ShapeOver.toSyntaxOver

/--
Restrict a participant-indexed shape to one fixed agent.

The resulting singleton-agent shape has the same node objects and continuation
map as `shape` at `agent`; the dummy `PUnit` agent argument is ignored.
-/
@[expose]
def forAgent (shape : ShapeOver l Agent Γ) (agent : Agent) :
    ShapeOver l PUnit Γ where
  toSyntaxOver := SyntaxOver.forAgent shape.toSyntaxOver agent
  map f node := shape.map (agent := agent) f node

/--
Reindex a functorial local syntax object contravariantly along a node metadata
map.
-/
@[expose]
def comap {Δ : P.A → Type vΔ}
    (f : ∀ pos, Γ pos → Δ pos) (shape : ShapeOver l Agent Δ) :
    ShapeOver l Agent Γ where
  toSyntaxOver := SyntaxOver.comap f shape.toSyntaxOver
  map h := shape.map h

@[simp]
theorem comap_id (shape : ShapeOver l Agent Γ) :
    comap (fun _ γ => γ) shape = shape := by
  cases shape
  rfl

theorem comap_comp {Δ : P.A → Type vΔ} {Λ : P.A → Type vΛ}
    (shape : ShapeOver l Agent Λ)
    (g : ∀ pos, Δ pos → Λ pos) (f : ∀ pos, Γ pos → Δ pos) :
    comap f (comap g shape) = comap (fun pos => g pos ∘ f pos) shape := by
  cases shape
  rfl

end ShapeOver

end Interaction

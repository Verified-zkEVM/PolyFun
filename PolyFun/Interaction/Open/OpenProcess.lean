/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `PortBoundary.tensor`, `PortBoundary.swap`, `PortBoundary.sum`
import all PolyFun.Interaction.Interface
public import PolyFun.PFunctor.Trace
public import PolyFun.Control.Bisimulation
public import PolyFun.Interaction.Basic.Sampler
public import PolyFun.Interaction.Concurrent.Process
public import PolyFun.Interaction.Interface
public import Batteries.Tactic.Lint

/-!
# Open concurrent processes with boundary traffic

This file defines the semantic bridge between the closed-world concurrent
process core (`ProcessOver`, `StepOver`) and the open-world layer needed for
UC-style composition.

The key idea is simple: a closed concurrent step already records controller
paths and local views at each node. An **open** concurrent step additionally
records how each node may receive traffic from, or emit traffic to, an
external boundary.

The structural data has four layers:

* `BoundaryAction Δ X` records, at one protocol node with move space `X`,
  whether the node is externally activated and what outbound packets the
  chosen move contributes.
* `OpenNodeProfile Party Δ X` extends `NodeProfile Party X`
  by one `BoundaryAction` field.
* `OpenNodeContext Party Δ` is the resulting realized node context.
* `OpenProcess m Party Δ` adds an intrinsic `m`-valued sampler at each step.

The closed-world layer is recovered by the canonical forgetful projection
`OpenNodeContext.forget`, which drops the boundary action and retains only
the `NodeProfile`. This means every `OpenProcess` can be viewed as a plain
closed `Process` through `OpenProcess.toProcess`.

Activation equivalence (`OpenProcessActivationEquiv`) compares two open processes by their
activation-labelled transition systems, up to delay bisimulation. It is the coarse structural
equivalence under which the composition laws of the process model hold.

## Main definitions

* `Interaction.Open.BoundaryAction`: the activation flag and emitted packets of one node.
* `Interaction.Open.OpenNodeProfile`: a `NodeProfile` with a boundary action.
* `Interaction.Open.OpenNodeContext`: the open-world node context at a boundary.
* `Interaction.Open.OpenStep`: the open-world specialization of `StepOver`.
* `Interaction.Open.OpenProcess`: an open concurrent process with a per-state sampler.
* `Interaction.Open.OpenProcess.mapBoundary`: adapts the exposed boundary of an open process.
* `Interaction.Open.OpenProcess.interleave`: binary-choice interleaving of two open processes.
* `Interaction.Open.IsSilentStep`: a complete step in which no node along the chosen path is
  externally activated.
* `Interaction.Open.OpenProcessActivationEquiv`: delay-bisimulation equivalence of the
  activation-labelled transition systems.

## Main statements

* `Interaction.Open.OpenProcess.toProcess_interleave`: interleaving projects to the structural
  interleaving of the underlying processes.
* `Interaction.Open.OpenProcessActivationEquiv.of_step_match`: builds activation equivalence
  from immediate activation-preserving step matches, where a silent step may be absorbed.

## Implementation notes

Boundary actions are structurally mappable along `PortBoundary.Hom` via
`BoundaryAction.mapBoundary`. The `isActivated` flag is invariant under
boundary adaptation (only `emit` transforms), which ensures functoriality.
The query-level decoding of how input messages determine node moves belongs
in the runtime/execution layer, not the structural boundary action.

The `emit` field is presented as a `PFunctor.Trace Δ.Out X` (the free-monoid
trace on `Δ.Out`-events indexed by the node's move space `X`). This makes the
structural boundary operations land directly in the generic `Trace` API:
`mapBoundary` is `Trace.mapChart` on the output chart, and `wireLeft` /
`wireRight` are `Trace.mapPartial` on the appropriate sum projections. The
empty-emission default is the trace-monoid unit `1`, which is definitionally
the constant-`[]` trace.

`OpenNodeContext.boundaryTrace` reads the emitted-packet trace from a
decorated step path. Routing and buffering are interpreted by the generic
`Interaction.Execution` layer; probabilistic execution is not defined in this file.
-/

public section

universe u v v₁ v₂ v₃ w w'

namespace Interaction
open PFunctor.FreeM.Displayed (Decoration)
namespace Open

open Concurrent

/--
`BoundaryAction Δ X` records the boundary traffic associated with one
protocol node whose move space is `X`, against an open boundary `Δ`.

Fields:

* `isActivated` flags whether this node is driven by external boundary
  input (`true`) or by the internal protocol dynamics (`false`).
* `emit` is the `PFunctor.Trace Δ.Out X` recording, for each chosen move
  `x : X`, the finite ordered list of outbound packets contributed on
  `Δ.Out`. The default is the monoid unit `1`, which is definitionally
  the constant-`[]` trace.

The activation flag is a structural marker. The query-level information
about *how* an input message determines the node's move belongs in the
runtime/execution layer: charts (used by `PortBoundary.Hom`) can map
packets but cannot map queries, so the structural boundary action records
only the fact of activation, not the decoding.

The `emit` field records only the protocol's own direct output. Runtime-level
concerns (buffering, duplication, scheduling, delivery) belong in a separate
`Runtime` layer and are not encoded here.
-/
structure BoundaryAction (Δ : PortBoundary) (X : Type w) where
  /-- Flags whether this node is driven by external boundary input (`true`)
  or by the internal protocol dynamics (`false`). -/
  isActivated : Bool := false
  /-- The outbound traffic on `Δ.Out`: for each chosen move `x : X`, the finite
  ordered list of outbound packets the node contributes. Defaults to the
  monoid unit `1`, definitionally the constant-`[]` trace. -/
  emit : PFunctor.Trace Δ.Out X := 1

namespace BoundaryAction

/--
A purely internal node: not externally activated and no outbound packets.
-/
@[expose]
def internal (Δ : PortBoundary) (X : Type w) : BoundaryAction Δ X where
  isActivated := false
  emit := 1

/--
A boundary-activated node that emits no outbound packets.
-/
def activated (Δ : PortBoundary) (X : Type w) : BoundaryAction Δ X where
  isActivated := true

/--
An internally driven node that emits outbound packets.
-/
def outputOnly {Δ : PortBoundary} {X : Type w}
    (e : PFunctor.Trace Δ.Out X) : BoundaryAction Δ X where
  emit := e

/--
Transform a boundary action along a boundary adaptation.

The activation flag is preserved (it does not depend on the boundary
presentation). The emitted-trace is pushed forward along the output chart
`φ.onOut` via `PFunctor.Trace.mapChart`.
-/
@[expose]
def mapBoundary {Δ₁ Δ₂ : PortBoundary} {X : Type w}
    (φ : PortBoundary.Hom Δ₁ Δ₂) (b : BoundaryAction Δ₁ X) : BoundaryAction Δ₂ X where
  isActivated := b.isActivated
  emit := PFunctor.Trace.mapChart φ.onOut b.emit

@[simp]
theorem mapBoundary_id {Δ : PortBoundary} {X : Type w} (b : BoundaryAction Δ X) :
    mapBoundary (PortBoundary.Hom.id Δ) b = b := by
  simp [mapBoundary, PortBoundary.Hom.id, Interface.Hom.id]

@[simp]
theorem mapBoundary_comp {Δ₁ Δ₂ Δ₃ : PortBoundary} {X : Type w}
    (g : PortBoundary.Hom Δ₂ Δ₃) (f : PortBoundary.Hom Δ₁ Δ₂) (b : BoundaryAction Δ₁ X) :
    mapBoundary g (mapBoundary f b) = mapBoundary (PortBoundary.Hom.comp g f) b := by
  simp [mapBoundary, PortBoundary.Hom.comp, Interface.Hom.comp,
    PFunctor.Trace.mapChart_comp]

/--
Embed a boundary action on the left factor into the tensor boundary.

The trace is pushed forward along the left-injection chart
`Interface.Hom.inl Δ₁.Out Δ₂.Out` via `PFunctor.Trace.mapChart`. The
activation flag is preserved.
-/
def embedInlTensor {Δ₁ : PortBoundary} (Δ₂ : PortBoundary) {X : Type w} (b : BoundaryAction Δ₁ X) :
    BoundaryAction (PortBoundary.tensor Δ₁ Δ₂) X where
  isActivated := b.isActivated
  emit := PFunctor.Trace.mapChart (Interface.Hom.inl Δ₁.Out Δ₂.Out) b.emit

/--
Embed a boundary action on the right factor into the tensor boundary.

The trace is pushed forward along the right-injection chart
`Interface.Hom.inr Δ₁.Out Δ₂.Out` via `PFunctor.Trace.mapChart`. The
activation flag is preserved.
-/
def embedInrTensor (Δ₁ : PortBoundary) {Δ₂ : PortBoundary} {X : Type w} (b : BoundaryAction Δ₂ X) :
    BoundaryAction (PortBoundary.tensor Δ₁ Δ₂) X where
  isActivated := b.isActivated
  emit := PFunctor.Trace.mapChart (Interface.Hom.inr Δ₁.Out Δ₂.Out) b.emit

/--
Transform a boundary action on `tensor Δ₁ Γ` into one on `tensor Δ₁ Δ₂`
by keeping only the left-summand (Δ₁) packets and re-injecting them
into the left summand of the combined output. Right-summand (Γ) packets
are dropped (they become internal traffic handled by the runtime).

Implemented as `PFunctor.Trace.mapPartial` on the appropriate index-level
partial map.
-/
def wireLeft {Δ₁ Γ : PortBoundary} (Δ₂ : PortBoundary) {X : Type w}
    (b : BoundaryAction (PortBoundary.tensor Δ₁ Γ) X) :
    BoundaryAction (PortBoundary.tensor Δ₁ Δ₂) X where
  isActivated := b.isActivated
  emit := PFunctor.Trace.mapPartial
    (P := (PortBoundary.tensor Δ₁ Γ).Out)
    (Q := (PortBoundary.tensor Δ₁ Δ₂).Out)
    (fun
      | ⟨Sum.inl a₁, m⟩ => some ⟨Sum.inl a₁, m⟩
      | ⟨Sum.inr _, _⟩ => none) b.emit

/--
Transform a boundary action on `tensor (swap Γ) Δ₂` into one on
`tensor Δ₁ Δ₂` by keeping only the right-summand (Δ₂) packets and
re-injecting them into the right summand of the combined output.
Left-summand (swap Γ) packets are dropped (internal traffic).

Implemented as `PFunctor.Trace.mapPartial` on the appropriate index-level
partial map.
-/
def wireRight (Δ₁ : PortBoundary) {Γ Δ₂ : PortBoundary} {X : Type w}
    (b : BoundaryAction (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂) X) :
    BoundaryAction (PortBoundary.tensor Δ₁ Δ₂) X where
  isActivated := b.isActivated
  emit := PFunctor.Trace.mapPartial
    (P := (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂).Out)
    (Q := (PortBoundary.tensor Δ₁ Δ₂).Out)
    (fun
      | ⟨Sum.inl _, _⟩ => none
      | ⟨Sum.inr a₂, m⟩ => some ⟨Sum.inr a₂, m⟩) b.emit

/--
Close a boundary action by dropping all external traffic.

The result lives on `PortBoundary.empty`. It keeps the activation flag of `b`
and has no emission.
This is used by `plug` to internalize all boundary interactions. The
emitted-trace is the monoid unit `1`, which is definitionally the constant-`[]`
trace.
-/
@[expose]
def closed {Δ : PortBoundary} {X : Type w} (b : BoundaryAction Δ X) :
    BoundaryAction PortBoundary.empty X where
  isActivated := b.isActivated
  emit := 1

@[simp]
theorem mapBoundary_embedInlTensor {Δ₁ Δ₁' : PortBoundary} {Δ₂ Δ₂' : PortBoundary} {X : Type w}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂') (b : BoundaryAction Δ₁ X) :
    (b.embedInlTensor Δ₂).mapBoundary (PortBoundary.Hom.tensor f₁ f₂) =
      (b.mapBoundary f₁).embedInlTensor Δ₂' := by
  simp only [mapBoundary, embedInlTensor, PortBoundary.Hom.tensor]
  congr 1
  rw [← PFunctor.Trace.mapChart_comp, ← PFunctor.Trace.mapChart_comp]
  exact congrArg (PFunctor.Trace.mapChart · b.emit)
    (Interface.Hom.comp_sum_inl f₁.onOut f₂.onOut)

@[simp]
theorem mapBoundary_embedInrTensor {Δ₁ Δ₁' : PortBoundary} {Δ₂ Δ₂' : PortBoundary} {X : Type w}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂') (b : BoundaryAction Δ₂ X) :
    (b.embedInrTensor Δ₁).mapBoundary (PortBoundary.Hom.tensor f₁ f₂) =
      (b.mapBoundary f₂).embedInrTensor Δ₁' := by
  simp only [mapBoundary, embedInrTensor, PortBoundary.Hom.tensor]
  congr 1
  rw [← PFunctor.Trace.mapChart_comp, ← PFunctor.Trace.mapChart_comp]
  exact congrArg (PFunctor.Trace.mapChart · b.emit)
    (Interface.Hom.comp_sum_inr f₁.onOut f₂.onOut)

@[simp]
theorem closed_mapBoundary {Δ₁ Δ₂ : PortBoundary} {X : Type w} (φ : PortBoundary.Hom Δ₁ Δ₂)
    (b : BoundaryAction Δ₁ X) : (b.mapBoundary φ).closed = b.closed := rfl

@[simp]
theorem mapBoundary_wireLeft {Δ₁ Δ₁' Γ : PortBoundary} {Δ₂ Δ₂' : PortBoundary} {X : Type w}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂')
    (b : BoundaryAction (PortBoundary.tensor Δ₁ Γ) X) :
    (b.wireLeft Δ₂).mapBoundary (PortBoundary.Hom.tensor f₁ f₂) =
      (b.mapBoundary
        (PortBoundary.Hom.tensor f₁ (PortBoundary.Hom.id Γ))).wireLeft Δ₂' := by
  simp only [wireLeft, mapBoundary, PortBoundary.Hom.tensor, PortBoundary.Hom.id]
  congr 1
  simp only [PFunctor.Trace.mapChart, PFunctor.Trace.mapPartial_mapPartial]
  congr 1
  funext packet
  rcases packet with ⟨port, message⟩
  cases port <;> rfl

@[simp]
theorem mapBoundary_wireRight {Δ₁ Δ₁' : PortBoundary} {Γ Δ₂ Δ₂' : PortBoundary} {X : Type w}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂')
    (b : BoundaryAction (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂) X) :
    (b.wireRight Δ₁).mapBoundary (PortBoundary.Hom.tensor f₁ f₂) =
      (b.mapBoundary
        (PortBoundary.Hom.tensor
          (PortBoundary.Hom.id (PortBoundary.swap Γ)) f₂)).wireRight Δ₁' := by
  simp only [wireRight, mapBoundary, PortBoundary.Hom.tensor, PortBoundary.Hom.id]
  congr 1
  simp only [PFunctor.Trace.mapChart, PFunctor.Trace.mapPartial_mapPartial]
  congr 1
  funext packet
  rcases packet with ⟨port, message⟩
  cases port <;> rfl

end BoundaryAction

/--
`OpenNodeProfile Party Δ X` extends `NodeProfile Party X` with one
`BoundaryAction Δ X` recording the node's interaction with an external
boundary.

This is the per-node data that distinguishes an open process from a closed
one: the closed part (`controllers`, `views`) describes internal control and
observation, while `boundary` describes the node's interface with the outside
world.
-/
structure OpenNodeProfile (Party : Type u) (Δ : PortBoundary) (X : Type w)
    extends NodeProfile Party X where
  /-- The node's interaction with the external boundary. Defaults to the
  purely internal action `.internal Δ X`. -/
  boundary : BoundaryAction Δ X := .internal Δ X

namespace OpenNodeProfile

/--
Build an `OpenNodeProfile` from a closed `NodeProfile` by marking the node
as purely internal (no boundary traffic).
-/
def ofClosed {Party : Type u} {Δ : PortBoundary} {X : Type w}
    (ns : NodeProfile Party X) : OpenNodeProfile Party Δ X where
  toNodeProfile := ns

/--
Transform the boundary action of an open node profile along a boundary
adaptation, preserving the closed-world node profile.
-/
def mapBoundary {Party : Type u} {Δ₁ Δ₂ : PortBoundary} {X : Type w}
    (φ : PortBoundary.Hom Δ₁ Δ₂) (ons : OpenNodeProfile Party Δ₁ X) :
    OpenNodeProfile Party Δ₂ X where
  toNodeProfile := ons.toNodeProfile
  boundary := ons.boundary.mapBoundary φ

@[simp]
theorem mapBoundary_id {Party : Type u} {Δ : PortBoundary} {X : Type w}
    (ons : OpenNodeProfile Party Δ X) : mapBoundary (PortBoundary.Hom.id Δ) ons = ons := by
  cases ons; simp [mapBoundary, BoundaryAction.mapBoundary_id]

@[simp]
theorem mapBoundary_comp {Party : Type u} {Δ₁ Δ₂ Δ₃ : PortBoundary} {X : Type w}
    (g : PortBoundary.Hom Δ₂ Δ₃) (f : PortBoundary.Hom Δ₁ Δ₂) (ons : OpenNodeProfile Party Δ₁ X) :
    mapBoundary g (mapBoundary f ons) = mapBoundary (PortBoundary.Hom.comp g f) ons := by
  cases ons; simp [mapBoundary, BoundaryAction.mapBoundary_comp]

end OpenNodeProfile

/--
The open-world node context for processes with boundary `Δ`.

At a node with move space `X`, the context value is
`OpenNodeProfile Party Δ X`: the usual controller-path and local-view data,
plus a `BoundaryAction` describing the node's external traffic.

## Polynomial reading

`OpenNodeContext Party Δ` is, up to the named-field-vs-pair identification
exhibited by `OpenNodeContext.toProductView` and `OpenNodeContext.ofProductView`,
the non-dependent context product

```
TypeTree.Node.Context.prod (StepContext Party) (fun X => BoundaryAction Δ X)
```

That is, the open node context is the polynomial product of the closed
`StepContext Party` and the boundary-action context `fun X => BoundaryAction Δ X`,
with both factors carried independently at each move space `X`. The
hand-rolled context-homs below (`forget`, `embed`, `map`, `inlTensor`,
`inrTensor`, `wireLeft`, `wireRight`, `close`) are concrete instances of
the universal projection / pairing maps for this product, specialized to
the particular boundary-action transformations they perform. The structure
form `OpenNodeProfile extends NodeProfile` is preserved as the working
API because it gives clean `{ toNodeProfile := ..., boundary := ... }`
construction sites and definitional projections used pervasively below.
-/
abbrev OpenNodeContext (Party : Type u) (Δ : PortBoundary) :=
  fun (X : Type w) => OpenNodeProfile Party Δ X

namespace OpenNodeContext

/-! ### Polynomial-product bridge

Exhibit `OpenNodeContext Party Δ` as the non-dependent polynomial product
of the closed `StepContext Party` and the boundary-action context, and
prove that the bridge is a definitional isomorphism (round trips reduce
to `rfl` by `Prod.mk.eta` and structure eta). The product view lets one
phrase universal-property arguments without repeatedly pattern-matching
on `OpenNodeProfile` literals; the structural API below is the working
form. -/

/-- The polynomial-product view of `OpenNodeContext`. Lives in the same
universes as `OpenNodeContext Party Δ` itself: the first universe is the
move-space universe `w`, and the second is whatever Lean infers for
`NodeProfile Party X × BoundaryAction Δ X`. -/
abbrev productView (Party : Type u) (Δ : PortBoundary) : TypeTree.Node.Context.{w} :=
  TypeTree.Node.Context.prod (StepContext Party)
    (fun X : Type w => BoundaryAction Δ X)

/--
Forward direction of the polynomial-product bridge: read off the
`(NodeProfile, BoundaryAction)` pair from an `OpenNodeProfile`. -/
@[expose]
def toProductView (Party : Type u) (Δ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party Δ : TypeTree.Node.Context.{w}) (productView.{u, w} Party Δ) :=
  fun _ ons => (ons.toNodeProfile, ons.boundary)

/--
Inverse direction of the polynomial-product bridge: reassemble an
`OpenNodeProfile` from a `(NodeProfile, BoundaryAction)` pair. -/
@[expose]
def ofProductView (Party : Type u) (Δ : PortBoundary) : TypeTree.Node.ContextHom
      (productView.{u, w} Party Δ) (OpenNodeContext Party Δ : TypeTree.Node.Context.{w}) :=
  fun _ p => { toNodeProfile := p.1, boundary := p.2 }

@[simp]
theorem toProductView_ofProductView (Party : Type u) (Δ : PortBoundary) :
    TypeTree.Node.ContextHom.comp (toProductView.{u, w} Party Δ) (ofProductView Party Δ) =
      TypeTree.Node.ContextHom.id (productView Party Δ) := by
  funext X p
  cases p
  rfl

@[simp]
theorem ofProductView_toProductView (Party : Type u) (Δ : PortBoundary) :
    TypeTree.Node.ContextHom.comp (ofProductView.{u, w} Party Δ) (toProductView Party Δ) =
      TypeTree.Node.ContextHom.id (OpenNodeContext Party Δ) := by
  funext X ons
  cases ons
  simp [TypeTree.Node.ContextHom.comp, TypeTree.Node.ContextHom.id,
    toProductView, ofProductView]

/--
The forgetful map from the open-world context to the closed-world context.

This drops the `BoundaryAction` and retains only the `NodeProfile`
(controllers and local views).
-/
@[expose]
def forget (Party : Type u) (Δ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party Δ : TypeTree.Node.Context.{w}) (StepContext Party) :=
  fun _ ons => ons.toNodeProfile

/--
The embedding from the closed-world context into the open-world context.

This marks every node as purely internal (no boundary traffic).
-/
@[expose]
def embed (Party : Type u) (Δ : PortBoundary) : TypeTree.Node.ContextHom (StepContext Party)
      (OpenNodeContext Party Δ : TypeTree.Node.Context.{w}) :=
  fun _ ns => .ofClosed ns

/--
The context hom induced by a boundary adaptation.

This transforms every node's boundary action along `φ` while preserving
the closed-world node semantics.
-/
@[expose]
def map (Party : Type u) {Δ₁ Δ₂ : PortBoundary} (φ : PortBoundary.Hom Δ₁ Δ₂) :
    TypeTree.Node.ContextHom (OpenNodeContext Party Δ₁ : TypeTree.Node.Context.{w})
      (OpenNodeContext Party Δ₂ : TypeTree.Node.Context.{w}) :=
  fun _ ons => ons.mapBoundary φ

@[simp]
theorem map_id (Party : Type u) (Δ : PortBoundary) :
    OpenNodeContext.map.{u, w} Party (PortBoundary.Hom.id Δ) = TypeTree.Node.ContextHom.id _ := by
  funext X ons; simp [map, TypeTree.Node.ContextHom.id]

theorem map_comp (Party : Type u) {Δ₁ Δ₂ Δ₃ : PortBoundary}
    (g : PortBoundary.Hom Δ₂ Δ₃) (f : PortBoundary.Hom Δ₁ Δ₂) : TypeTree.Node.ContextHom.comp
      (OpenNodeContext.map.{u, w} Party g) (OpenNodeContext.map Party f) =
      OpenNodeContext.map Party (PortBoundary.Hom.comp g f) := by
  funext X ons; simp [map, TypeTree.Node.ContextHom.comp,
    OpenNodeProfile.mapBoundary_comp]

/--
Embed the left factor's open-world context into the tensor boundary context.

This injects emitted packets into the left summand of the combined output
interface while preserving the closed-world node semantics.
-/
def inlTensor (Party : Type u) (Δ₁ : PortBoundary) (Δ₂ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party Δ₁ : TypeTree.Node.Context.{w})
      (OpenNodeContext Party (PortBoundary.tensor Δ₁ Δ₂) : TypeTree.Node.Context.{w}) :=
  fun _ ons => {
    toNodeProfile := ons.toNodeProfile
    boundary := ons.boundary.embedInlTensor Δ₂
  }

/--
Embed the right factor's open-world context into the tensor boundary context.

This injects emitted packets into the right summand of the combined output
interface while preserving the closed-world node semantics.
-/
def inrTensor (Party : Type u) (Δ₁ : PortBoundary) (Δ₂ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party Δ₂ : TypeTree.Node.Context.{w})
      (OpenNodeContext Party (PortBoundary.tensor Δ₁ Δ₂) : TypeTree.Node.Context.{w}) :=
  fun _ ons => {
    toNodeProfile := ons.toNodeProfile
    boundary := ons.boundary.embedInrTensor Δ₁
  }

/--
Wire the left factor: transform `OpenNodeContext Party (tensor Δ₁ Γ)` into
`OpenNodeContext Party (tensor Δ₁ Δ₂)` by filtering out internal (Γ) packets
and keeping only external (Δ₁) packets.
-/
def wireLeft (Party : Type u) (Δ₁ Γ Δ₂ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party (PortBoundary.tensor Δ₁ Γ) : TypeTree.Node.Context.{w})
      (OpenNodeContext Party (PortBoundary.tensor Δ₁ Δ₂) : TypeTree.Node.Context.{w}) :=
  fun _ ons => {
    toNodeProfile := ons.toNodeProfile
    boundary := ons.boundary.wireLeft Δ₂
  }

/--
Wire the right factor: transform
`OpenNodeContext Party (tensor (swap Γ) Δ₂)` into
`OpenNodeContext Party (tensor Δ₁ Δ₂)` by filtering out internal
(swap Γ) packets and keeping only external (Δ₂) packets.
-/
def wireRight (Party : Type u) (Δ₁ Γ Δ₂ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂) :
        TypeTree.Node.Context.{w})
      (OpenNodeContext Party (PortBoundary.tensor Δ₁ Δ₂) : TypeTree.Node.Context.{w}) :=
  fun _ ons => {
    toNodeProfile := ons.toNodeProfile
    boundary := ons.boundary.wireRight Δ₁
  }

/--
Close the boundary: transform `OpenNodeContext Party Δ` into
`OpenNodeContext Party empty` by dropping all boundary traffic.
Used by `plug` to internalize all external interactions.
-/
def close (Party : Type u) (Δ : PortBoundary) : TypeTree.Node.ContextHom
      (OpenNodeContext Party Δ : TypeTree.Node.Context.{w})
      (OpenNodeContext Party PortBoundary.empty : TypeTree.Node.Context.{w}) :=
  fun _ ons => {
    toNodeProfile := ons.toNodeProfile
    boundary := ons.boundary.closed
  }

theorem map_tensor_comp_inlTensor (Party : Type u) {Δ₁ Δ₁' Δ₂ Δ₂' : PortBoundary}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂') : TypeTree.Node.ContextHom.comp
      (map.{u, w} Party (PortBoundary.Hom.tensor f₁ f₂)) (inlTensor Party Δ₁ Δ₂) =
    TypeTree.Node.ContextHom.comp (inlTensor Party Δ₁' Δ₂') (map Party f₁) := by
  funext X ons
  simp [map, inlTensor, TypeTree.Node.ContextHom.comp,
    OpenNodeProfile.mapBoundary]

theorem map_tensor_comp_inrTensor (Party : Type u) {Δ₁ Δ₁' Δ₂ Δ₂' : PortBoundary}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂') : TypeTree.Node.ContextHom.comp
      (map.{u, w} Party (PortBoundary.Hom.tensor f₁ f₂)) (inrTensor Party Δ₁ Δ₂) =
    TypeTree.Node.ContextHom.comp (inrTensor Party Δ₁' Δ₂') (map Party f₂) := by
  funext X ons
  simp [map, inrTensor, TypeTree.Node.ContextHom.comp,
    OpenNodeProfile.mapBoundary]

theorem close_comp_map (Party : Type u) {Δ₁ Δ₂ : PortBoundary} (φ : PortBoundary.Hom Δ₁ Δ₂) :
    TypeTree.Node.ContextHom.comp (close.{u, w} Party Δ₂) (map Party φ) = close Party Δ₁ := by
  funext X ons
  simp [close, map, TypeTree.Node.ContextHom.comp,
    OpenNodeProfile.mapBoundary, BoundaryAction.closed, BoundaryAction.mapBoundary]

theorem map_tensor_comp_wireLeft (Party : Type u) {Δ₁ Δ₁' Γ Δ₂ Δ₂' : PortBoundary}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂') : TypeTree.Node.ContextHom.comp
      (map.{u, w} Party (PortBoundary.Hom.tensor f₁ f₂)) (wireLeft Party Δ₁ Γ Δ₂) =
    TypeTree.Node.ContextHom.comp (wireLeft Party Δ₁' Γ Δ₂')
      (map Party (PortBoundary.Hom.tensor f₁ (PortBoundary.Hom.id Γ))) := by
  funext X ons
  simp [map, wireLeft, TypeTree.Node.ContextHom.comp,
    OpenNodeProfile.mapBoundary]

theorem map_tensor_comp_wireRight (Party : Type u) {Δ₁ Δ₁' Γ Δ₂ Δ₂' : PortBoundary}
    (f₁ : PortBoundary.Hom Δ₁ Δ₁') (f₂ : PortBoundary.Hom Δ₂ Δ₂') : TypeTree.Node.ContextHom.comp
      (map.{u, w} Party (PortBoundary.Hom.tensor f₁ f₂)) (wireRight Party Δ₁ Γ Δ₂) =
    TypeTree.Node.ContextHom.comp (wireRight Party Δ₁' Γ Δ₂')
      (map Party (PortBoundary.Hom.tensor
        (PortBoundary.Hom.id (PortBoundary.swap Γ)) f₂)) := by
  funext X ons
  simp [map, wireRight, TypeTree.Node.ContextHom.comp,
    OpenNodeProfile.mapBoundary]

/-! #### The context-homs above as polynomial-product operations

The following identities exhibit the hand-rolled `OpenNodeContext`
context-homs above as concrete instances of the universal projections,
pairing maps, and product maps for the polynomial product `productView`.
The named API forms remain the working surface, and the equalities below let
one switch between the two presentations on demand. -/

/-- `forget` is the first projection of the polynomial product, postcomposed
with the bridge `toProductView`. -/
theorem forget_eq_prodFst_comp_toProductView (Party : Type u) (Δ : PortBoundary) :
    forget.{u, w} Party Δ = TypeTree.Node.ContextHom.comp
        (TypeTree.Node.Context.prodFst (StepContext Party)
          (fun X : Type w => BoundaryAction Δ X))
        (toProductView Party Δ) := by
  funext X ons
  cases ons
  rfl

/-- `embed` is the pairing of the identity on `StepContext` with the
constant `internal` boundary action, transported back along the bridge. -/
theorem embed_eq_ofProductView_comp_prodPair (Party : Type u) (Δ : PortBoundary) :
    embed.{u, w} Party Δ = TypeTree.Node.ContextHom.comp (ofProductView Party Δ)
        (TypeTree.Node.Context.prodPair
          (TypeTree.Node.ContextHom.id (StepContext Party))
          (fun X _ => BoundaryAction.internal Δ X)) := by
  funext X node
  cases node
  rfl

/-- `map φ` factors as the polynomial-product map of the identity on
`StepContext` and the boundary-action transport
`fun X => BoundaryAction.mapBoundary φ`. -/
theorem map_eq_ofProductView_comp_prodMap_comp_toProductView
    (Party : Type u) {Δ₁ Δ₂ : PortBoundary} (φ : PortBoundary.Hom Δ₁ Δ₂) : map.{u, w} Party φ =
      TypeTree.Node.ContextHom.comp
        (TypeTree.Node.ContextHom.comp
          (ofProductView Party Δ₂)
          (TypeTree.Node.Context.prodMap
            (TypeTree.Node.ContextHom.id (StepContext Party))
            (fun X (b : BoundaryAction Δ₁ X) => b.mapBoundary φ)))
        (toProductView Party Δ₁) := by
  funext X ons
  cases ons
  rfl

end OpenNodeContext

/-! ## Boundary trace extraction -/

/--
Extract the finite boundary-output trace emitted by a decorated open-process
interaction path.

The `BoundaryAction.emit` field is indexed by the move chosen at each node;
a path supplies exactly those moves. The result is the ordered product
of all emitted packets along the root-to-leaf path of the step.

This is structural: it reads only the boundary actions already present in the
open-process decoration. Runtime concerns such as buffering, delivery, and
routing across internal wires are intentionally left to the execution layer.
-/
def OpenNodeContext.boundaryTrace {Party : Type u} {Δ : PortBoundary} : (spec : TypeTree.{w}) →
    Decoration (OpenNodeContext Party Δ) spec → TypeTree.Path spec → PFunctor.TraceList Δ.Out
  | .done, _, _ => 1
  | .node _ rest, ⟨node, next⟩, ⟨x, tr⟩ =>
      node.boundary.emit x * OpenNodeContext.boundaryTrace (rest x) (next x) tr

/-- A completed open node contributes no boundary actions. -/
@[simp]
theorem OpenNodeContext.boundaryTrace_done {Party : Type u} {Δ : PortBoundary}
    (semantics : Decoration (OpenNodeContext.{u, w} Party Δ)
      (TypeTree.done : TypeTree.{w}))
    (path : TypeTree.Path (TypeTree.done : TypeTree.{w})) :
    OpenNodeContext.boundaryTrace (Party := Party) (Δ := Δ) TypeTree.done semantics path =
      (1 : PFunctor.TraceList Δ.Out) := by
  rfl

/-! The raw and `TypeTree`-facing node equations are both public so callers can
rewrite without depending on which transparent representation Lean exposes. -/

/-- A raw free-monad node emits the head boundary action and continues along
the chosen tail. -/
@[simp]
theorem OpenNodeContext.boundaryTrace_lift_bind {Party : Type u} {Δ : PortBoundary}
    {X : Type w} (rest : X → TypeTree.{w})
    (semantics : Decoration (OpenNodeContext.{u, w} Party Δ) (TypeTree.node X rest))
    (x : X) (path : TypeTree.Path (rest x)) :
    OpenNodeContext.boundaryTrace (Party := Party) (Δ := Δ)
        (@PFunctor.FreeM.lift TypeTree.basePFunctor X >>= rest) semantics ⟨x, path⟩ =
      semantics.1.boundary.emit x *
        OpenNodeContext.boundaryTrace (Party := Party) (Δ := Δ)
          (rest x) (semantics.2 x) path := by
  rcases semantics with ⟨node, next⟩
  rfl

/-- A `TypeTree.node` emits the head boundary action and continues along the
chosen tail. -/
theorem OpenNodeContext.boundaryTrace_node {Party : Type u} {Δ : PortBoundary}
    {X : Type w} (rest : X → TypeTree.{w})
    (semantics : Decoration (OpenNodeContext.{u, w} Party Δ) (TypeTree.node X rest))
    (x : X) (path : TypeTree.Path (rest x)) :
    OpenNodeContext.boundaryTrace (Party := Party) (Δ := Δ)
        (TypeTree.node X rest) semantics ⟨x, path⟩ =
      semantics.1.boundary.emit x *
        OpenNodeContext.boundaryTrace (Party := Party) (Δ := Δ)
          (rest x) (semantics.2 x) path := by
  rcases semantics with ⟨node, next⟩
  rfl

/--
The open-world specialization of `StepOver`.

Here the node context carries `OpenNodeProfile Party Δ`, so every node
records both the usual controller/view data and its boundary traffic against
`Δ`.
-/
abbrev OpenStep (Party : Type u) (Δ : PortBoundary) (P : Type v) :=
  StepOver (OpenNodeContext Party Δ : TypeTree.Node.Context.{0}) P

namespace OpenStep

/-- The boundary-output trace emitted by a completed open step path. -/
def boundaryTrace {Party : Type u} {Δ : PortBoundary} {P : Type v}
    (step : OpenStep Party Δ P) (tr : TypeTree.Path step.tree) : PFunctor.TraceList Δ.Out :=
  OpenNodeContext.boundaryTrace step.tree step.semantics tr

/-- The boundary trace of an open step is the trace of its decorated interaction tree. -/
theorem boundaryTrace_eq {Party : Type u} {Δ : PortBoundary} {P : Type v}
    (step : OpenStep Party Δ P) (tr : TypeTree.Path step.tree) :
    boundaryTrace step tr = OpenNodeContext.boundaryTrace step.tree step.semantics tr := by
  rfl

end OpenStep

/--
An `m`-parametric open concurrent process exposing boundary `Δ`.

`OpenProcess m Party Δ` bundles:

* `Proc`: the residual state space of the process;
* `step`: for each state, the protocol step observed by the open world
  (move tree `tree`, node-local semantics, and continuation `next`);
* `stepSampler`: a per-state `TypeTree.Sampler m (step s).tree` resolving
  each move of the step protocol in the intermediate monad `m`.

Each state of an open process carries its own nodewise-monadic
sampler as first-class data. `openTheory m` compositionally assembles
the per-step samplers of composite processes through `par`, `wire`,
and `plug` via `TypeTree.Sampler.interleave`. `OpenProcessSamplerEquiv`, in
`PolyFun/Interaction/Open/OpenProcessSamplerEquiv.lean`, reads the sampler off
the process rather than taking it as a separate argument.

## Universe conventions

The type-tree / move-type universe is `w`, the input universe of
`m : Type w → Type w'`, because `TypeTree.Sampler m tree` requires
`tree : TypeTree.{w}`. The `Party` universe `u`, the state universe `v` and
the result universe `w'` of `m` remain free.

## Recovering the structural layer

`op.toProcess : ProcessOver ...` projects onto the underlying
`ProcessOver`, feeding the structural lemmas in `Concurrent/Process.lean`
and the activation-equivalence infrastructure below.
-/
structure OpenProcess (m : Type w → Type w') (Party : Type u) (Δ : PortBoundary) where
  /-- Residual state space of the process. -/
  Proc : Type v
  /-- Protocol step observed at state `s`. -/
  step : Proc → StepOver (OpenNodeContext.{u, w} Party Δ) Proc
  /-- Per-state nodewise-monadic sampler that resolves each move of the step
  protocol in the intermediate monad `m`. -/
  stepSampler : ∀ s, TypeTree.Sampler.{w, w'} m (step s).tree

namespace OpenProcess

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the boundary-remapping lemmas below rewrite through nodewise decoration maps
there. `implicit_reducible` (unlike `reducible`) stays invisible to simp
validation and instance search. -/
attribute [local implicit_reducible] PFunctor.FreeM.Displayed.Decoration.localMap
  PFunctor.FreeM.Displayed.LocalMap.toHom PFunctor.FreeM.Displayed.LocalMap.toHomFun

/-- Structural projection onto the underlying `ProcessOver`, dropping
the per-state sampler. The closed-world `ProcessOver` lemmas from
`Concurrent/Process.lean` apply through this projection. -/
@[expose, reducible]
def toProcess {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (op : OpenProcess.{u, v, w, w'} m Party Δ) :
    ProcessOver op.Proc (OpenNodeContext.{u, w} Party Δ) :=
  ProcessOver.ofStep op.Proc op.step

/--
Forget the boundary layer and view an open process as a plain closed-world
process.

This is the canonical projection: it drops all `BoundaryAction` data from
every node while preserving the process structure, controller paths, and
local views. The sampler is also discarded, so the result is a bare
`ProcessOver` over the closed-world context.
-/
def toClosed {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (op : OpenProcess.{u, v, w, w'} m Party Δ) : Process.{u, v, w} op.Proc Party :=
  op.toProcess.mapContext (OpenNodeContext.forget.{u, w} Party Δ)

/--
Embed a closed-world process as an open process with no boundary traffic,
using a user-supplied per-state sampler.

Every node is marked as purely internal: `isActivated = false` and `emit`
produces no packets. The caller must supply the nodewise sampler because
the closed-world process carries no monadic information.
-/
def ofClosed {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    {P : Type v} (p : Process.{u, v, w} P Party)
    (sampler : ∀ s, TypeTree.Sampler.{w, w'} m (p.step s).tree) :
    OpenProcess.{u, v, w, w'} m Party Δ where
  Proc := (p.mapContext (OpenNodeContext.embed.{u, w} Party Δ)).Proc
  step := (p.mapContext (OpenNodeContext.embed.{u, w} Party Δ)).step
  stepSampler := sampler

/--
Adapt the exposed boundary of an open process along a structural boundary
morphism.

This transforms every node's boundary action along `φ` (translating emitted
packets, preserving activation flags) while leaving the process structure,
closed-world node semantics, and per-step samplers unchanged. The sampler
carries over verbatim because `StepOver.mapContext` preserves `step.tree`.
-/
@[expose]
def mapBoundary {m : Type w → Type w'} {Party : Type u} {Δ₁ Δ₂ : PortBoundary}
    (φ : PortBoundary.Hom Δ₁ Δ₂) (op : OpenProcess.{u, v, w, w'} m Party Δ₁) :
    OpenProcess.{u, v, w, w'} m Party Δ₂ where
  Proc := op.Proc
  step := fun s => (op.step s).mapContext (OpenNodeContext.map.{u, w} Party φ)
  stepSampler := op.stepSampler

/-- Boundary adaptation is dynamical-system wrapping along the polynomial lens
induced by the corresponding open-node context morphism. -/
theorem toProcess_mapBoundary
    {m : Type w → Type w'} {Party : Type u} {Δ₁ Δ₂ : PortBoundary}
    (φ : PortBoundary.Hom Δ₁ Δ₂)
    (op : OpenProcess.{u, v, w, w'} m Party Δ₁) :
    (op.mapBoundary φ).toProcess =
      op.toProcess.wrap
        (StepOver.mapContextLens (OpenNodeContext.map.{u, w} Party φ)) := rfl

/--
Binary-choice interleaving of two open processes, targeting a common
boundary `Δ` via structural injections `f₁`, `f₂` and a scheduling node
context `schedulerCtx : OpenNodeContext Party Δ (ULift Bool)`.

Structure on `Proc` and `step` is delegated to the underlying
`Concurrent.ProcessOver.interleave`; the per-state sampler is assembled
by `TypeTree.Sampler.interleave`, which threads the scheduler sampler
`schedulerSampler : m (ULift Bool)` above the per-branch samplers so that
the resulting step carries a well-typed nodewise-monadic sampler.

This is the single ingredient shared by `openTheory.par`, `openTheory.wire`,
and `openTheory.plug`: those operations differ only in which injection
pair `f₁`, `f₂` they supply.
-/
@[expose]
def interleave {m : Type w → Type w'} {Party : Type u} {Δ₁ Δ₂ Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    (f₁ : TypeTree.Node.ContextHom
      (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ))
    (f₂ : TypeTree.Node.ContextHom
      (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ))
    (schedulerCtx : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool))
    (schedulerSampler : m (ULift.{w, 0} Bool)) : OpenProcess.{u, v, w, w'} m Party Δ where
  Proc := p₁.Proc × p₂.Proc
  step := (p₁.toProcess.interleave p₂.toProcess f₁ f₂ schedulerCtx).step
  stepSampler := fun (s₁, s₂) =>
    TypeTree.Sampler.interleave schedulerSampler
      (p₁.stepSampler s₁) (p₂.stepSampler s₂)

/-- Interleaving projects to the structural interleaving of the underlying
closed-world processes, discarding only the assembled sampler. -/
theorem toProcess_interleave
    {m : Type w → Type w'} {Party : Type u} {Δ₁ Δ₂ Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁)
    (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    (f₁ : TypeTree.Node.ContextHom
      (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ))
    (f₂ : TypeTree.Node.ContextHom
      (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ))
    (schedulerCtx : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool))
    (schedulerSampler : m (ULift.{w, 0} Bool)) :
    (p₁.interleave p₂ f₁ f₂ schedulerCtx schedulerSampler).toProcess =
      p₁.toProcess.interleave p₂.toProcess f₁ f₂ schedulerCtx := rfl

end OpenProcess

set_option linter.checkUnivs false in
/--
`OpenProcess.SafetySpec` augments an open process by the standard verification
predicates used throughout PolyFun. The verification predicates are about
the structural `ProcessOver` layer, so `OpenProcess.SafetySpec` is monad- and
sampler-agnostic and refers to the underlying `ProcessOver.SafetySpec`.
-/
-- `OpenProcess.SafetySpec`'s two universes are the independent party universe (`u`) and the
-- move-space universe (`w`) of the open node context; kept separate for generality.
abbrev OpenProcess.SafetySpec (Party : Type u) (Δ : PortBoundary) :=
  ProcessOver.SafetySpec (OpenNodeContext.{u, w} Party Δ)

/-! ## Silent steps and activation-labelled transition systems -/

/-- A path through a decorated open-process type tree is **silent** when
every visited node is not externally activated (`isActivated = false`).
Checking only `isActivated` (rather than also requiring `emit x = []`)
ensures the predicate is invariant under *all* context morphisms, including
`wireLeft` / `wireRight` which filter shared-boundary packets via
`List.filterMap`. -/
def IsSilentDecoration {Party : Type u} {Δ : PortBoundary} : {spec : Interaction.TypeTree.{w}} →
    PFunctor.FreeM.Displayed.Decoration (OpenNodeContext.{u, w} Party Δ) spec → spec.Path → Prop
  | .done, _, _ => True
  | .node _ _, ⟨ons, drest⟩, ⟨x, tr⟩ =>
      ons.boundary.isActivated = false ∧ IsSilentDecoration (drest x) tr

/-- A complete step of an open process is **silent** when no node along the
chosen path is externally activated. -/
def IsSilentStep {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (p : OpenProcess.{u, v, w, w'} m Party Δ) (s : p.Proc) (tr : (p.step s).tree.Path) : Prop :=
  IsSilentDecoration (p.step s).semantics tr

/-- `IsSilentDecoration` is invariant under context morphisms that preserve
`isActivated`. All morphisms in the open-process framework (including
`mapBoundary`, `embedInlTensor`, `embedInrTensor`, `wireLeft`, `wireRight`,
and `closed`) preserve `isActivated`. -/
theorem isSilentDecoration_iff_map {Party : Type u} {Δ₁ Δ₂ : PortBoundary}
    (f : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ₂))
    (hAct : ∀ (X : Type w) (ons : OpenNodeContext Party Δ₁ X),
      (f X ons).boundary.isActivated = ons.boundary.isActivated) :
    {spec : TypeTree.{w}} →
    (d : PFunctor.FreeM.Displayed.Decoration (OpenNodeContext Party Δ₁) spec) → (tr : spec.Path) →
    IsSilentDecoration (Decoration.map f spec d) tr ↔ IsSilentDecoration d tr
  | .done, _, _ => Iff.rfl
  | .node _ _, ⟨ons, drest⟩, ⟨x, tr⟩ => by
    simp only [IsSilentDecoration, Decoration.map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [hAct] at h1,
        (isSilentDecoration_iff_map f hAct (drest x) tr).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [hAct],
        (isSilentDecoration_iff_map f hAct (drest x) tr).mpr h2⟩

/-- `IsSilentStep` is invariant under `OpenProcess.mapBoundary`: remapping
the boundary does not change which paths are silent, because all
boundary maps preserve `isActivated`. -/
theorem isSilentStep_mapBoundary_iff {m : Type w → Type w'} {Party : Type u} {Δ₁ Δ₂ : PortBoundary}
    (φ : PortBoundary.Hom Δ₁ Δ₂) (p : OpenProcess.{u, v, w, w'} m Party Δ₁) (s : p.Proc)
    (tr : (p.step s).tree.Path) : IsSilentStep (p.mapBoundary φ) s tr ↔ IsSilentStep p s tr := by
  apply isSilentDecoration_iff_map
  intro X ons
  simp [OpenNodeContext.map, OpenNodeProfile.mapBoundary, BoundaryAction.mapBoundary]

/-! ## Activation-labelled transition systems -/

/-- The labelled transition system of an open process when the only exposed
observation is whether a complete path is externally activated. Silent
paths receive label `none`; every activated path receives the
single visible label `some ()`. Packet/action identity and sampler effects are
deliberately absent from this structural observation. -/
@[expose]
noncomputable def OpenProcess.activationLTS
    {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (p : OpenProcess.{u, v, w, w'} m Party Δ) : Control.LTS Unit := by
  classical
  exact
    { State := p.Proc
      Move s := (p.step s).tree.Path
      next s tr := (p.step s).next tr
      label s tr := if IsSilentStep p s tr then none else some () }

@[simp] theorem OpenProcess.activationLTS_label_of_silent
    {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (p : OpenProcess.{u, v, w, w'} m Party Δ) (s : p.Proc)
    (tr : (p.step s).tree.Path) (h : IsSilentStep p s tr) : p.activationLTS.label s tr = none := by
  simp [OpenProcess.activationLTS, h]

@[simp] theorem OpenProcess.activationLTS_label_of_not_silent
    {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (p : OpenProcess.{u, v, w, w'} m Party Δ) (s : p.Proc)
    (tr : (p.step s).tree.Path) (h : ¬ IsSilentStep p s tr) :
    p.activationLTS.label s tr = some () := by
  simp [OpenProcess.activationLTS, h]

/-- Two open processes are activation equivalent when their activation-labelled
transition systems are delay-bisimulation equivalent. Silent scheduler steps
may be absorbed or matched by finite silent prefixes, while an activated step
must be matched by an activated step after such a prefix.

This remains only a structural coherence notion: it does not retain packet or
action labels and does not compare `stepSampler` effects, so it is not itself a
UC security observation. -/
def OpenProcessActivationEquiv {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v₁, w, w'} m Party Δ)
    (p₂ : OpenProcess.{u, v₂, w, w'} m Party Δ) : Prop :=
  Control.DelayBisimulationEquivalent p₁.activationLTS p₂.activationLTS

namespace OpenProcessActivationEquiv

variable {m : Type w → Type w'} {Party : Type u} {Δ : PortBoundary}

/-- Every open process is activation equivalent to itself. -/
@[refl] protected theorem refl (p : OpenProcess.{u, v, w, w'} m Party Δ) :
    OpenProcessActivationEquiv p p :=
  Control.DelayBisimulationEquivalent.refl p.activationLTS

/-- Activation equivalence is symmetric. -/
@[symm] protected theorem symm {p₁ : OpenProcess.{u, v₁, w, w'} m Party Δ}
    {p₂ : OpenProcess.{u, v₂, w, w'} m Party Δ} (h : OpenProcessActivationEquiv p₁ p₂) :
    OpenProcessActivationEquiv p₂ p₁ :=
  Control.DelayBisimulationEquivalent.symm h

/-- Activation equivalence is transitive. -/
@[trans] protected theorem trans {p₁ : OpenProcess.{u, v₁, w, w'} m Party Δ}
    {p₂ : OpenProcess.{u, v₂, w, w'} m Party Δ} {p₃ : OpenProcess.{u, v₃, w, w'} m Party Δ}
    (h₁₂ : OpenProcessActivationEquiv p₁ p₂) (h₂₃ : OpenProcessActivationEquiv p₂ p₃) :
    OpenProcessActivationEquiv p₁ p₃ :=
  Control.DelayBisimulationEquivalent.trans h₁₂ h₂₃

/-- Build activation equivalence from immediate activation-preserving matches,
allowing a silent step to be absorbed instead. This is the convenient proof
interface for structural scheduler laws; the result itself uses the canonical
generic delay-bisimulation notion. -/
theorem of_step_match
    {p₁ : OpenProcess.{u, v₁, w, w'} m Party Δ}
    {p₂ : OpenProcess.{u, v₂, w, w'} m Party Δ}
    (rel : p₁.Proc → p₂.Proc → Prop)
    (leftTotal : ∀ s₁, ∃ s₂, rel s₁ s₂)
    (rightTotal : ∀ s₂, ∃ s₁, rel s₁ s₂)
    (forwardSilent : ∀ s₁ s₂, rel s₁ s₂ →
      ∀ tr₁ : (p₁.step s₁).tree.Path, IsSilentStep p₁ s₁ tr₁ →
        (∃ tr₂ : (p₂.step s₂).tree.Path, IsSilentStep p₂ s₂ tr₂ ∧
          rel ((p₁.step s₁).next tr₁) ((p₂.step s₂).next tr₂)) ∨
        rel ((p₁.step s₁).next tr₁) s₂)
    (forwardVisible : ∀ s₁ s₂, rel s₁ s₂ →
      ∀ tr₁ : (p₁.step s₁).tree.Path, ¬ IsSilentStep p₁ s₁ tr₁ →
        ∃ tr₂ : (p₂.step s₂).tree.Path, ¬ IsSilentStep p₂ s₂ tr₂ ∧
          rel ((p₁.step s₁).next tr₁) ((p₂.step s₂).next tr₂))
    (backwardSilent : ∀ s₁ s₂, rel s₁ s₂ →
      ∀ tr₂ : (p₂.step s₂).tree.Path, IsSilentStep p₂ s₂ tr₂ →
        (∃ tr₁ : (p₁.step s₁).tree.Path, IsSilentStep p₁ s₁ tr₁ ∧
          rel ((p₁.step s₁).next tr₁) ((p₂.step s₂).next tr₂)) ∨
        rel s₁ ((p₂.step s₂).next tr₂))
    (backwardVisible : ∀ s₁ s₂, rel s₁ s₂ →
      ∀ tr₂ : (p₂.step s₂).tree.Path, ¬ IsSilentStep p₂ s₂ tr₂ →
        ∃ tr₁ : (p₁.step s₁).tree.Path, ¬ IsSilentStep p₁ s₁ tr₁ ∧
          rel ((p₁.step s₁).next tr₁) ((p₂.step s₂).next tr₂)) :
    OpenProcessActivationEquiv p₁ p₂ := by
  refine ⟨rel, ⟨?_, ?_⟩, leftTotal, rightTotal⟩
  · rintro s₁ s₂ hrel label _ ⟨tr₁, hlabel, rfl⟩
    by_cases hsilent₁ : IsSilentStep p₁ s₁ tr₁
    · rw [p₁.activationLTS_label_of_silent s₁ tr₁ hsilent₁] at hlabel
      subst label
      rcases forwardSilent s₁ s₂ hrel tr₁ hsilent₁ with
        ⟨tr₂, hsilent₂, hrel'⟩ | hstay
      · exact ⟨_, .single ⟨tr₂,
          p₂.activationLTS_label_of_silent s₂ tr₂ hsilent₂, rfl⟩,
          hrel'⟩
      · exact ⟨s₂, .refl, hstay⟩
    · rw [p₁.activationLTS_label_of_not_silent s₁ tr₁ hsilent₁] at hlabel
      subst label
      obtain ⟨tr₂, hvisible₂, hrel'⟩ :=
        forwardVisible s₁ s₂ hrel tr₁ hsilent₁
      exact ⟨_, ⟨s₂, .refl,
        ⟨tr₂, p₂.activationLTS_label_of_not_silent s₂ tr₂ hvisible₂, rfl⟩⟩,
        hrel'⟩
  · rintro s₂ s₁ hrel label _ ⟨tr₂, hlabel, rfl⟩
    by_cases hsilent₂ : IsSilentStep p₂ s₂ tr₂
    · rw [p₂.activationLTS_label_of_silent s₂ tr₂ hsilent₂] at hlabel
      subst label
      rcases backwardSilent s₁ s₂ hrel tr₂ hsilent₂ with
        ⟨tr₁, hsilent₁, hrel'⟩ | hstay
      · exact ⟨_, .single ⟨tr₁,
          p₁.activationLTS_label_of_silent s₁ tr₁ hsilent₁, rfl⟩,
          hrel'⟩
      · exact ⟨s₁, .refl, hstay⟩
    · rw [p₂.activationLTS_label_of_not_silent s₂ tr₂ hsilent₂] at hlabel
      subst label
      obtain ⟨tr₁, hvisible₁, hrel'⟩ :=
        backwardVisible s₁ s₂ hrel tr₂ hsilent₂
      exact ⟨_, ⟨s₁, .refl,
        ⟨tr₁, p₁.activationLTS_label_of_not_silent s₁ tr₁ hvisible₁, rfl⟩⟩,
        hrel'⟩

end OpenProcessActivationEquiv

end Open
end Interaction

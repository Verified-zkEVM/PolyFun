/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.BundledMonad
public import PolyFun.Interaction.Basic.Syntax

/-!
# Local syntax from ownership profiles

At many protocol nodes one agent acts and the others follow the chosen move. This file builds
local syntax (`Interaction.SyntaxOver`) for such protocols from two pieces of data:

* a perspective function, which says whether an agent owns a node or observes another agent's
  move there;
* a local view for each agent, which gives the agent's node object when it owns the node and when
  it observes someone else's move.

The resulting syntax suits two-party and multiparty protocols in which every node has one acting
party and the other parties follow the chosen move with their passive continuations.

## Main definitions

* `Interaction.Ownership.Perspective`: whether an agent owns or observes a node.
* `Interaction.Ownership.LocalView`: an agent's node object as owner and as observer.
* `Interaction.Ownership.LocalView.monadic`, `Interaction.Ownership.LocalView.publicCoin`: the
  monadic view, and the public-coin view whose owner exposes the sampler for its move.
* `Interaction.Ownership.syntaxOver`: local syntax over a tree executed through a lens, built from
  a perspective function and local views.
* `Interaction.Ownership.monadicSyntax`: owner and observer syntax with a monad at each node.
* `Interaction.TypeTree.Ownership.syntaxOver`, `Interaction.TypeTree.Ownership.monadicSyntax`:
  the same constructions for plain type trees.
* `Interaction.TypeTree.Ownership.LocalRunner`: how to run the owner and observer node objects of
  a local view in a monad.

## Implementation notes

The file has two parallel APIs. `Interaction.Ownership` builds syntax over any control polynomial
executed through a lens `l`, with node objects indexed by runtime directions.
`Interaction.TypeTree.Ownership` builds syntax for plain type trees through the identity lens on
`TypeTree.basePFunctor`, keeps move spaces and node objects in one universe `u`, and adds
`LocalRunner`. Each API has its own `Perspective` and `LocalView` types.
-/

public section

universe u a vΓ

namespace Interaction

namespace Ownership

open PFunctor

universe uA uB uA₂ uB₂ w

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}
variable (l : PFunctor.Lens P Q)

/-- Whether an agent owns a node or observes another agent's move there. -/
inductive Perspective where
  | owner
  | observer

/--
`LocalView Move` describes one agent's node object shape at a node whose
runtime directions have type `Move`.
-/
structure LocalView (Move : Type uB₂) where
  /-- Node object shape when the agent owns the node, as a function of the
  local continuation family. -/
  own : (Move → Type w) → Type w
  /-- Node object shape when the agent observes another agent's move at the
  node, as a function of the local continuation family. -/
  other : (Move → Type w) → Type w

/-- Select the local node shape determined by an ownership perspective. -/
@[expose]
def LocalView.node {Move : Type uB₂} (view : LocalView.{uB₂, w} Move) :
    Perspective → (Move → Type w) → Type w
  | .owner, Cont => view.own Cont
  | .observer, Cont => view.other Cont

/-- The standard monadic owner/passive local view. An owner returns, in the monad `bm.M`, a move
together with its continuation. An observer gives, for every move, its continuation in `bm.M`. -/
def LocalView.monadic (bm : BundledMonad.{w, w}) (Move : Type w) : LocalView.{w, w} Move where
  own Cont := bm.M ((d : Move) × Cont d)
  other Cont := (d : Move) → bm.M (Cont d)

/--
Public-coin owner/passive local view. An owner gives a sampler `bm.M Move` for its move and,
separately, a continuation for every move. A replay can therefore ignore the sampler and follow a
given public move. An observer is as in `LocalView.monadic`.
-/
def LocalView.publicCoin (bm : BundledMonad.{w, w}) (Move : Type w) : LocalView.{w, w} Move where
  own Cont := bm.M Move × ((d : Move) → Cont d)
  other Cont := (d : Move) → bm.M (Cont d)

variable {Agent : Type a} {Γ : P.A → Type vΓ}

/--
Build lens-indexed local syntax from a node-local ownership profile and
participant-local views.
-/
def syntaxOver (perspective : {pos : P.A} → Γ pos → Agent → Perspective)
    (view : {pos : P.A} → (γ : Γ pos) → Agent → LocalView.{uB₂, w} (Q.B (l.toFunA pos))) :
    SyntaxOver l Agent Γ where
  Node agent _ γ Cont :=
    (view γ agent).node (perspective γ agent) Cont

/-- Owner/observer syntax over a tree executed through a lens, with the monad `monad γ agent` at
each node and agent. The owner returns, in that monad, a runtime direction with its continuation.
An observer gives, for every runtime direction, its continuation in that monad. -/
@[expose]
def monadicSyntax (perspective : {pos : P.A} → Γ pos → Agent → Perspective)
    (monad : {pos : P.A} → Γ pos → Agent → BundledMonad.{max uB₂ w, max uB₂ w}) :
    SyntaxOver l Agent Γ where
  Node agent pos γ Cont :=
    match perspective γ agent with
    | .owner =>
      (monad γ agent).M ((d : Q.B (l.toFunA pos)) × Cont d)
    | .observer =>
      (d : Q.B (l.toFunA pos)) → (monad γ agent).M (Cont d)

end Ownership

namespace TypeTree
namespace Ownership

variable {Agent : Type a}
variable {Γ : Node.Context}

/-- Whether an agent owns a node or observes another agent's move there. -/
inductive Perspective where
  | owner
  | observer

/--
`LocalView X` is the local participant interface at one move space `X`.

It separates the node shape seen by an agent when that agent owns the node
from the node shape seen when someone else owns the node.

The owned shape is intentionally unconstrained here. In particular, the common
base owned-node form
`m ((x : X) × Cont x)`
is just one important specialization of `LocalView`, not a hard-coded part of
the generic syntax core.
-/
structure LocalView (X : Type u) where
  /-- The node representation used when the agent owns the current node. -/
  own : (X → Type u) → Type u
  /-- The node representation used when some other agent owns the current node. -/
  other : (X → Type u) → Type u

/-- Select the local node shape determined by an ownership perspective. -/
@[expose]
def LocalView.node {X : Type u} (view : LocalView X) : Perspective → (X → Type u) → Type u
  | .owner, Cont => view.own Cont
  | .observer, Cont => view.other Cont

/--
The standard monadic owner/passive local view.

Owners produce an effectful move and continuation. Observers react
effectfully to every possible move.
-/
def LocalView.monadic (bm : BundledMonad.{u, u}) (X : Type u) : LocalView X where
  own Cont := bm.M ((x : X) × Cont x)
  other Cont := (x : X) → bm.M (Cont x)

/--
Public-coin owner/passive local view.

The observing side has the same shape as in `LocalView.monadic`. The owning
side exposes the sampler separately from the continuation family, so replay can
ignore the sampler and follow a prescribed public move.
-/
def LocalView.publicCoin (bm : BundledMonad.{u, u}) (X : Type u) : LocalView X where
  own Cont := bm.M X × ((x : X) → Cont x)
  other Cont := (x : X) → bm.M (Cont x)

/--
`LocalRunner m V` gives the operational interpretation of a local view `V`
inside an ambient monad `m`.

It explains:
* how an owned node produces the chosen move together with the matching
  continuation;
* how a passive node follows a move chosen elsewhere.
-/
structure LocalRunner (m : Type u → Type u) {X : Type u} (V : LocalView X) where
  /-- Execute an owned node, producing the chosen move and continuation. -/
  runOwn : {Cont : X → Type u} → V.own Cont → m ((x : X) × Cont x)
  /-- Execute a passive node after the owner has chosen move `x`. -/
  runOther : {Cont : X → Type u} → V.other Cont → (x : X) → m (Cont x)

/--
Build a `SyntaxOver` from a node-local ownership profile and participant-local
views.

Concrete protocols should define `perspective` by pattern matching on their
node metadata and agent constructors. This keeps owner/observer node shapes in
the definitional hot path and avoids equality tests such as
`if agent = owner γ`.
-/
def syntaxOver (perspective : ∀ {X}, Γ X → Agent → Perspective)
    (view : ∀ {X}, (γ : Γ X) → Agent → LocalView X) :
    SyntaxOver (PFunctor.Lens.id TypeTree.basePFunctor) Agent Γ where
  Node agent _ γ Cont :=
    (view γ agent).node (perspective γ agent) Cont

/-- Monadic owner/passive syntax over plain `TypeTree` trees. -/
@[expose]
def monadicSyntax (perspective : ∀ {X}, Γ X → Agent → Perspective)
    (monad : ∀ {X}, Γ X → Agent → BundledMonad.{u, u}) :
    SyntaxOver (PFunctor.Lens.id TypeTree.basePFunctor) Agent Γ where
  Node agent X γ Cont :=
    match perspective γ agent with
    | .owner => (monad γ agent).M ((x : X) × Cont x)
    | .observer => (x : X) → (monad γ agent).M (Cont x)

end Ownership
end TypeTree
end Interaction

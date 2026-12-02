/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.Interaction.Basic.Node
public import Batteries.Tactic.Lint

/-!
# Generic local syntax over interaction trees

Local syntax says what kind of object an agent holds at one node of a protocol. A
`SyntaxOver l Agent Γ` gives this type as a function of the agent, the control position of the
node, the node data available there (of type `Γ pos`), and the family of continuations after each
possible move. The protocol is a tree over a control polynomial `P`, executed through a lens
`l : PFunctor.Lens P Q`. Continuations are indexed by the runtime directions of `Q`, and the lens
maps each runtime direction back to the control branch it selects.

`SyntaxOver` does not require a map on continuations. Many interaction nodes hide their recursive
continuations under an outer constructor, such as a monad, a query, a state transition or another
effect. Such nodes are valid local syntax, but they need not support a generic continuation map.
`Interaction.ShapeOver`, in `PolyFun/Interaction/Basic/Shape.lean`, adds that map when the syntax
supports it, and `Interaction.StrategyOver`, in `PolyFun/Interaction/Basic/StrategyOver.lean`,
turns one-node syntax into a strategy for a whole tree.

Syntax is contravariant in node data: a map `Γ → Δ` turns syntax over `Δ` into syntax over `Γ`
(`Interaction.SyntaxOver.comap`). A simple node context is `fun _ => Role`, which records who
controls each node.

## Main definitions

* `Interaction.SyntaxOver`: the type of the local object that each agent holds at each node.
* `Interaction.SyntaxOver.comap`: reindex syntax along a map of node data.
* `Interaction.SyntaxOver.forAgent`: restrict syntax to one agent.
* `Interaction.TypeTree.Syntax`: syntax on plain type trees with no node data.

## Implementation notes

`SyntaxOver` is the base notion of local syntax. `ShapeOver` uses the same suffix to signal that
it is the functorial refinement of syntax, with continuation reindexing as part of the interface.
-/

public section

universe u a vΓ vΔ vΛ w uA uB uA₂ uB₂ t

namespace Interaction

open PFunctor

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}
variable {α : Type t}

/--
`SyntaxOver l Agent Γ` is local syntax over an arbitrary control polynomial
executed through a runtime lens `l`.

At control position `pos : P.A`, node metadata has type `Γ pos`, while the
local continuation family is indexed by runtime directions
`Q.B (l.toFunA pos)`. The lens maps each runtime direction back to the
abstract control branch used for recursion.
-/
structure SyntaxOver
    (l : PFunctor.Lens P Q)
    (Agent : Type a)
    (Γ : P.A → Type vΓ) where
  /-- The local node object at control position `pos` for the given agent and
  node metadata `γ`, as a function of the runtime continuation family. -/
  Node :
    (agent : Agent) →
    (pos : P.A) →
    (γ : Γ pos) →
    (Q.B (l.toFunA pos) → Type w) →
    Type w

namespace SyntaxOver

variable {l : PFunctor.Lens P Q}
variable {Agent : Type a}
variable {Γ : P.A → Type vΓ}

/--
Reindex a local syntax object contravariantly along a node metadata map.

If `f : Γ → Δ`, then any syntax over `Δ` can be viewed as syntax over `Γ` by
translating the local metadata value before passing it to the original syntax.
-/
@[expose]
def comap {Δ : P.A → Type vΔ}
    (f : ∀ pos, Γ pos → Δ pos) (syn : SyntaxOver l Agent Δ) :
    SyntaxOver l Agent Γ where
  Node agent pos γ Cont := syn.Node agent pos (f pos γ) Cont

@[simp]
theorem comap_id (syn : SyntaxOver l Agent Γ) : comap (fun _ γ => γ) syn = syn := rfl

theorem comap_comp {Δ : P.A → Type vΔ} {Λ : P.A → Type vΛ}
    (syn : SyntaxOver l Agent Λ) (g : ∀ pos, Δ pos → Λ pos) (f : ∀ pos, Γ pos → Δ pos) :
    comap f (comap g syn) = comap (fun pos => g pos ∘ f pos) syn := rfl

/--
Restrict a participant-indexed syntax to one fixed agent.

The resulting singleton-agent syntax has the same node objects as `syn` at
`agent`; the dummy `PUnit` agent argument is ignored.
-/
@[expose]
def forAgent (syn : SyntaxOver l Agent Γ) (agent : Agent) :
    SyntaxOver l PUnit Γ where
  Node _ pos γ Cont := syn.Node agent pos γ Cont

end SyntaxOver


namespace TypeTree

variable {Agent : Type a}
variable {Γ : Node.Context.{u, vΓ}}

set_option linter.checkUnivs false in
/--
`Syntax Agent` is the specialization of generic `SyntaxOver` to plain `TypeTree`
trees with no node-local context.

This is the right facade when the protocol tree carries no node metadata at
all.
-/
-- `Syntax`'s universes are the independent agent universe and the `TypeTree`
-- position / node-context metadata universes of the underlying `SyntaxOver`;
-- kept separate for generality.
abbrev Syntax (Agent : Type a) :=
  SyntaxOver (PFunctor.Lens.id TypeTree.basePFunctor) Agent Node.Context.empty

end TypeTree
end Interaction

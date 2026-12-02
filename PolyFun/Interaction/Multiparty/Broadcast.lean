/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Multiparty.Core

/-!
# Broadcast multiparty interaction

In the broadcast model, each node has one acting party, and every other party observes the same
chosen move. One party speaks at each step, and all parties continue along the same public path.
This file specializes the view modes of `PolyFun/Interaction/Multiparty/Core.lean` to this model.

The node data is the acting party. A participant's strategy comes from a resolver, a function
from acting parties to `ViewMode`. For concrete finite party types, resolvers are meant to be
written by pattern matching, which keeps the resulting strategy types reducing definitionally.

## Main definitions

* `Interaction.Multiparty.Broadcast.PartyDecoration`: the acting party at every node of a tree.
* `Interaction.Multiparty.Broadcast.Strategy`: one participant's strategy in the broadcast model,
  given a resolver.
-/

public section

universe u v

namespace Interaction
namespace Multiparty
namespace Broadcast

/--
A `PartyDecoration Party spec` labels each internal node of `spec` by its
unique acting party.

The intended semantics are broadcast / public-path:
the labeled party chooses the next move, and every other participant observes
that same move and continues along the corresponding branch.
-/
abbrev PartyDecoration (Party : Type v) (spec : TypeTree.{u}) : Type (max u v) :=
  PFunctor.FreeM.Displayed.Decoration (P := TypeTree.basePFunctor) (α := PUnit.{u+1})
    (fun _ => Party) spec

/--
`Broadcast.Strategy m spec parties resolve Output` is the local endpoint type
for one fixed participant in the broadcast model.

At each node, the acting party recorded by `parties` is passed to `resolve`,
which determines how the fixed participant locally sees that node.

Typical broadcast resolvers use only:
* `ViewMode.pick` at the participant's own nodes, and
* `ViewMode.observe` at all other nodes.

The definition takes any resolver into `ViewMode`, not only this one.
-/
abbrev Strategy
    (m : Type u → Type u)
    {Party : Type v}
    (spec : TypeTree) (parties : PartyDecoration Party spec)
    (resolve : ∀ {X : Type u}, Party → ViewMode X)
    (Output : PFunctor.FreeM.Path spec → Type u) :=
  Multiparty.Strategy m (resolve := fun X owner => resolve (X := X) owner) spec parties Output

end Broadcast
end Multiparty
end Interaction

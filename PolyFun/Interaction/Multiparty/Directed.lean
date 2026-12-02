/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Multiparty.Core

/-!
# Directed point-to-point multiparty interaction

In the directed model, each node carries an ordered pair of parties, a sender and a receiver. The
sender chooses the next move, the receiver observes it, and the other parties are hidden from that
node unless a richer resolver says otherwise. Unlike the broadcast model, only one party other
than the sender receives the chosen move, and the remaining parties need not learn which branch
was taken at that step. This file specializes the view modes of
`PolyFun/Interaction/Multiparty/Core.lean` to this model.

## Main definitions

* `Interaction.Multiparty.Directed.EdgeDecoration`: the sender and receiver at every node of a
  tree.
* `Interaction.Multiparty.Directed.Strategy`: one participant's strategy in the directed model,
  given a resolver from sender and receiver to `ViewMode`.
-/

public section

universe u

namespace Interaction
namespace Multiparty
namespace Directed

/--
An `EdgeDecoration Party spec` labels each internal node of `spec` by an
ordered pair `(src, dst)` of parties.

The intended semantics are directed point-to-point communication:
`src` chooses the next move, `dst` receives that move, and all other parties
are locally hidden at that node unless a richer resolver specifies a partial
observation kernel via `ViewMode.react`.
-/
abbrev EdgeDecoration (Party : Type u) (spec : TypeTree.{u}) : Type u :=
  PFunctor.FreeM.Displayed.Decoration (P := TypeTree.basePFunctor) (α := PUnit.{u+1})
    (fun _ => Party × Party) spec

/--
`Directed.Strategy m spec edges resolve Output` is the local endpoint type for
one fixed participant in the directed communication model.

At each node, the ordered pair `(src, dst)` recorded by `edges` is passed to
`resolve`, which determines whether the fixed participant is:
* the active sender,
* the designated full observer,
* or a hidden or partially informed outsider.

For concrete finite party types, resolvers are intended to be defined by
pattern matching on `(src, dst)`. This preserves definitional reduction of the
resulting endpoint types, especially in examples and endpoint computations.
-/
abbrev Strategy
    (m : Type u → Type u)
    {Party : Type u}
    (spec : TypeTree) (edges : EdgeDecoration Party spec)
    (resolve : ∀ {X : Type u}, Party → Party → ViewMode X)
    (Output : PFunctor.FreeM.Path spec → Type u) :=
  Multiparty.Strategy m
    (resolve := fun X edge => resolve (X := X) edge.1 edge.2) spec edges Output

end Directed
end Multiparty
end Interaction

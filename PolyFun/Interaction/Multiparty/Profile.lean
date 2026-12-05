/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Multiparty.Core

/-!
# Per-party view profiles for multiparty interaction

A view profile gives every party its own view of a node: at a node with move space `X`, it assigns
each party a `ViewMode X` (the view modes of `PolyFun/Interaction/Multiparty/Core.lean`). One
global move can then give different parties different local observations. The strategy of one
party comes from projecting every node's profile to that party.

View profiles describe multiparty nodes directly, with:
* one party that picks the move locally (`ViewMode.pick`);
* parties that observe the full move (`ViewMode.observe`);
* parties that observe only a kernel of the move (`ViewMode.react ⟨..⟩`); and
* parties that observe nothing at all (`ViewMode.hidden`).

## Main definitions

* `Interaction.Multiparty.Profile.ViewProfile`: the node context that assigns every party a view
  mode.
* `Interaction.Multiparty.Profile.Decoration`: a view profile at every node of a tree.
* `Interaction.Multiparty.Profile.Strategy`: the strategy of one party under the view profiles of
  a tree.
-/

public section

universe u

namespace Interaction
open PFunctor.FreeM.Displayed (Decoration)
namespace Multiparty
namespace Profile

/--
`ViewProfile Party X` assigns to each party its local view of a node whose move
space is `X`.

This is the intended structured node-local metadata for adversarial and
multiparty interaction: one actual global move may give different local
observations to different parties.
-/
abbrev ViewProfile (Party : Type u) : TypeTree.Node.Context.{u, u + 1} :=
  fun X => Party → ViewMode X

/--
A `Decoration Party spec` assigns one local-view profile to every node of
`spec`.

At a node with move space `X`, the attached profile says, for each party, how
that party locally sees the chosen move `x : X`.
-/
abbrev Decoration (Party : Type u) (spec : TypeTree.{u}) : Type (u + 1) :=
  PFunctor.FreeM.Displayed.Decoration (P := TypeTree.basePFunctor) (α := PUnit.{u + 1})
    (ViewProfile Party) spec

/--
`Profile.Strategy m me spec views Output` is the local endpoint type of the
fixed party `me` under the local-view profiles recorded by `views`.

This is obtained by projecting each node's full per-party profile to the view
of `me`, then reusing the generic multiparty `Strategy`.
-/
abbrev Strategy
    (m : Type u → Type u)
    {Party : Type u}
    (me : Party)
    (spec : TypeTree) (views : Decoration Party spec)
    (Output : PFunctor.FreeM.Path spec → Type u) :=
  Multiparty.Strategy m (resolve := fun _ profile => profile me) spec views Output

end Profile
end Multiparty
end Interaction

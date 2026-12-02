/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Free.Polynomial

/-!
# Interaction type trees and paths

A `TypeTree` describes the shape of a sequential interaction: the type of the move exchanged at
each round, and how later rounds depend on earlier moves. A `Path` through a `TypeTree` records
one complete play, a concrete move at every node from the root to a leaf. The dependence of later
rounds on earlier moves is part of the protocol shape, as in sumcheck and FRI, where later
messages and checks are indexed by the preceding path.

A `TypeTree` says nothing about who makes each move or how moves are computed. Other files in
`PolyFun/Interaction/Basic/` add these layers:

* `Node.lean`: node contexts and telescope-style node schemas.
* `Decoration.lean`: data attached to every node of a fixed tree.
* `Syntax.lean` and `Interaction.lean`: `Interaction.SyntaxOver`, the local syntax of one node,
  and `Interaction.InteractionOver`, the local execution law, over node contexts.
* `Shape.lean`: `Interaction.ShapeOver`, syntax whose recursive continuations admit a generic map.
* `Strategy.lean`: one-player strategies with monadic effects.
* `Append.lean`, `Replicate.lean`, `Chain.lean`: sequential composition and iteration.

The other directories of `PolyFun/Interaction/` build on this file:

* `Basic/`: type trees, node contexts, decorations, syntax, strategies and composition.
* `TwoParty/`: sender and receiver roles, and paired focal and counterpart strategies.
* `Multiparty/`: local views, observation kernels, broadcast and directed communication.
* `Concurrent/`: structural concurrency, frontiers, processes, runs, fairness and refinement.
* `Interface.lean`: typed request and reply interfaces, and directed boundaries.
* `Execution/`: reactive processes, request networks, routing and execution assemblies.
* `Open/`: open composition, contexts, observations and generic emulation judgments.

Measure interpretations are in separate `Measure` modules. A `TypeTree` describes a well-founded
protocol shape. The datatype `ITree` of potentially infinite computations is in `PolyFun/ITree/`.

## Main definitions

* `Interaction.TypeTree`: the shape of a sequential interaction, as the free monad on
  `Interaction.TypeTree.basePFunctor` at the unit payload.
* `Interaction.TypeTree.done`, `Interaction.TypeTree.node`: the finished interaction, and one
  round followed by a continuation for each move.
* `Interaction.TypeTree.Path`: a complete play through a tree.
* `Interaction.TypeTree.basePFunctor`: the polynomial whose positions are move types.
* `Interaction.TypeTree.stepPoly`: the polynomial whose positions are trees and whose directions
  are their complete paths.
* `Interaction.TypeTree.substMonoid`: trees as a substitution monoid, with unit `done` and with
  multiplication that grafts a tree at every path.
* `Interaction.TypeTree.ofList`: one round per type in a list, with the same continuation
  after every move of a round.

## Implementation notes

`TypeTree` is built on the polynomial-functor library in `PolyFun/PFunctor`:

```
TypeTree := PFunctor.FreeM TypeTree.basePFunctor PUnit
```

where `TypeTree.basePFunctor : PFunctor.{u+1, u}` has positions `Type u` (every node carries a
move type) and the identity as its child family (continuations are indexed by moves). This
polynomial generates the shape of an interaction tree without payload. Shapes that carry a payload
replace the unit payload of `PFunctor.FreeM` with a nontrivial type `α` (see `Strategy` and
`StepOver`).

`TypeTree.done` and `TypeTree.node` are tagged with `@[match_pattern]`, and
`Interaction.TypeTree.casesOn` and `Interaction.TypeTree.recOn` are the default `cases` and
`induction` eliminators. Definitions and proofs can therefore use the interaction constructors as
patterns while the free monad stays the underlying representation.

## References

* Hancock and Setzer [HS00]: recursion over interaction interfaces, and the free interaction
  structure on a polynomial container.
* Altenkirch, Ghani, Hancock, McBride and Morris [AGHMM15], *Indexed Containers*.
* Niu and Spivak [NS24], *Polynomial Functors: A Mathematical Theory of Interaction*, for the
  pairing of `FreeM` and `Cofree`, and Libkind and Spivak [LS25] for its module structure.
* Escardó and Oliva [EO23]: games as type trees.
* McBride [McB10] and Dagand and McBride [DM14]: displayed algebras and ornaments.

See `REFERENCES.md`.
-/

public section

universe u

namespace Interaction

namespace TypeTree

/-- The polynomial functor that generates the shape of an interaction
type tree: positions are move types `Type u`, and the child family at a
position `M : Type u` is `M` itself (one continuation per move).

This is the canonical representation of "an interactive node where the
participant chooses a value of some move type, and the continuation is
selected by that value". It is independent of payload data, controller
attribution, and execution semantics; those layers refine the same
polynomial via `Decoration`, `NodeProfile`, and `StepOver`. -/
@[expose, reducible]
def basePFunctor : PFunctor.{u+1, u} where
  A := Type u
  B := fun X => X

end TypeTree

/-- A `TypeTree` describes the shape of a sequential interaction as a tree.
Each internal node specifies a move space `Moves`, and the rest of the
protocol may depend on the chosen move `x : Moves`.

On its own, a `TypeTree` is intentionally minimal:
it records only the branching structure of the interaction.
It does **not** say
* who controls a node,
* what local data is attached to that node,
* what kind of participant object lives there, or
* how a collection of participants executes the node.

Those additional layers are supplied separately by:
* `TypeTree.Node.Context` / `TypeTree.Node.Schema`, for node-local semantic contexts
  and their telescope-style descriptions;
* `PFunctor.FreeM.Displayed.Decoration`, for concrete nodewise metadata;
* `SyntaxOver`, for the most general local participant syntax over
  realized node contexts;
* `ShapeOver`, for the functorial refinement of such syntax;
* `InteractionOver`, for local execution laws over such syntax.

`TypeTree` is **definitionally** the free monad on `TypeTree.basePFunctor` at the
unit payload, exposing the polynomial substrate that the rest of the
`Interaction` library builds on. The `TypeTree.done` / `TypeTree.node` aliases
are tagged with `@[match_pattern]`, so definitions can use constructor-style
patterns without exposing the underlying `FreeM` representation. -/
abbrev TypeTree : Type (u+1) :=
  PFunctor.FreeM TypeTree.basePFunctor.{u} PUnit.{u+1}

namespace TypeTree

/-- Terminal node: the interaction is over.

This is `PFunctor.FreeM.pure ()` at the polynomial substrate; the
`@[match_pattern]` attribute makes it usable both as a constructor
term and as a `match` pattern. -/
@[expose, match_pattern, reducible]
def done : TypeTree := PFunctor.FreeM.pure PUnit.unit

/-- A round of interaction: a value of type `Moves` is exchanged, then
the protocol continues with `rest x` depending on the chosen move `x`.

This is `PFunctor.FreeM.liftBind Moves rest` at the polynomial substrate;
the `@[match_pattern]` attribute makes it usable both as a constructor
term and as a `match` pattern. -/
@[expose, match_pattern, reducible]
def node (Moves : Type u) (rest : Moves → TypeTree) : TypeTree :=
  PFunctor.FreeM.liftBind Moves rest

/-- Cases eliminator on `TypeTree` exposing the high-level `done` / `node`
alternatives. Registered as the default `cases` eliminator so that
`cases s with | done => ... | node X rest => ...` works transparently
on top of the polynomial substrate. -/
@[elab_as_elim, cases_eliminator]
def casesOn {motive : TypeTree → Sort*} (s : TypeTree) (done : motive TypeTree.done)
    (node : (X : Type u) → (rest : X → TypeTree) → motive (TypeTree.node X rest)) : motive s :=
  match s with
  | .done => done
  | .node X rest => node X rest

/-- Structural recursion eliminator on `TypeTree` exposing the high-level
`done` / `node` alternatives, with an induction hypothesis on every
continuation in the `node` case. Registered as the default `induction`
eliminator so that `induction s with | done => ... | node X rest ih => ...`
works transparently on top of the polynomial substrate. -/
@[elab_as_elim, induction_eliminator]
def recOn {motive : TypeTree → Sort*} (s : TypeTree) (done : motive TypeTree.done)
    (node : (X : Type u) → (rest : X → TypeTree) →
        ((x : X) → motive (rest x)) → motive (TypeTree.node X rest)) : motive s :=
  match s with
  | .done => done
  | .node X rest => node X rest (fun x => recOn (rest x) done node)

/-- A complete play through a `TypeTree`: at each node, a concrete move is
recorded, producing a root-to-leaf path through the interaction tree.
For `.done`, the path is trivial (`PUnit`); for `.node X rest`,
it is a chosen move `x : X` paired with a path for `rest x`. -/
abbrev Path (s : TypeTree.{u}) : Type u :=
  PFunctor.FreeM.Path s

/-- The **undecorated step polynomial** of sequential interaction: positions are
interaction shapes, and the directions at a shape are its complete paths.

This is definitionally the free polynomial on `TypeTree.basePFunctor`. Consequently
its substitution-monoid multiplication is dependent protocol append, and its
backward direction map splits a path at the append boundary. A coalgebra
of `stepPoly` is a system that at each state plays one whole `TypeTree` episode and
continues from the resulting path. -/
abbrev stepPoly : PFunctor.{u + 1, u} :=
  PFunctor.FreeP TypeTree.basePFunctor

/-- The canonical substitution-monoid structure on interaction type trees.

Its unit is `TypeTree.done`; its multiplication grafts a continuation tree at every
complete path of an outer tree. -/
abbrev substMonoid : PFunctor.SubstMonoid.{u + 1, u} :=
  PFunctor.FreeP.substMonoid TypeTree.basePFunctor

theorem substMonoid_one_toFunA (x : PUnit) : TypeTree.substMonoid.one.toFunA x = TypeTree.done :=
  rfl

-- Not `@[simp]`: `substMonoid` is a reducible `abbrev`, so the LHS
-- dsimp-normalizes through the `FreeP.substMonoid` projection lemmas and the
-- `simpNF` linter rejects the attribute. Used by name in `simp only` rewrites.
theorem substMonoid_mul_toFunA (spec : TypeTree) (next : Path spec → TypeTree) :
    TypeTree.substMonoid.mul.toFunA ⟨spec, next⟩ = spec.append next :=
  rfl

-- Not `@[simp]` for the same `simpNF` reason as `substMonoid_mul_toFunA`.
theorem substMonoid_mul_toFunB (spec : TypeTree) (next : Path spec → TypeTree)
    (tr : Path (spec.append next)) :
    TypeTree.substMonoid.mul.toFunB ⟨spec, next⟩ tr =
      PFunctor.FreeM.Path.split spec next tr :=
  rfl

/-- Build one round per move type in a list. Each round has the same continuation for every
move, independent of the moves chosen in earlier rounds. -/
def ofList : List (Type u) → TypeTree
  | [] => .done
  | T :: tl => .node T (fun _ => ofList tl)

end TypeTree
end Interaction

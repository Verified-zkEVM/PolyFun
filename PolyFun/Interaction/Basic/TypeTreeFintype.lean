/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import Mathlib.Data.Fintype.Basic

public import PolyFun.Interaction.Basic.TypeTree

/-!
# Finite and nonempty branching of interaction type trees

`Interaction.TypeTree.Fintype tree` and `Interaction.TypeTree.Nonempty tree` say that every move
space in `tree` is finite, or nonempty. Both are recursive typeclasses, which this file calls
ornaments: each stores a witness for the move space at the root and an ornament for every
continuation, and typeclass synthesis builds them for concrete trees.

The two properties are separate, as in `PFunctor.Fintype`: a finite move space may be empty.
Because a `TypeTree` has a move space at every node, not only at the root, each ornament recurses
into every subtree.

Together, `TypeTree.Fintype tree` and `TypeTree.Nonempty tree` give the assumptions that a
uniform sampler over the tree needs. This file does not depend on any probability monad.

## Main definitions

* `Interaction.TypeTree.Fintype`: every move space of the tree is finite.
* `Interaction.TypeTree.Nonempty`: every move space of the tree is nonempty.
* `Interaction.TypeTree.Fintype.rootFintype`, `Interaction.TypeTree.Fintype.rest`: the witness at
  the root and the ornaments of the continuations.
-/

public section

universe u

namespace Interaction

/-- Recursive finite-branching ornament on an interaction type tree.

The `.done` case holds vacuously. At a `.node X rest`, the ornament
stores a `Fintype X` witness together with a per-branch ornament on every
continuation `rest x`. Typeclass synthesis builds these structurally from
concrete trees via the companion instances below. -/
protected class inductive TypeTree.Fintype : TypeTree.{u} → Type (u + 1) where
  | done : TypeTree.Fintype TypeTree.done
  | node {X : Type u} (hFin : Fintype X)
      {rest : X → TypeTree.{u}} (hRec : ∀ x, TypeTree.Fintype (rest x)) :
      TypeTree.Fintype (TypeTree.node X rest)

namespace TypeTree.Fintype

/-- Canonical `TypeTree.Fintype` instance for the terminal tree. -/
instance instDone : TypeTree.Fintype TypeTree.done := .done

/-- Canonical `TypeTree.Fintype` instance for a node: synthesizes from
`Fintype X` and a per-branch ornament. -/
instance instNode {X : Type u} [hFin : Fintype X]
    {rest : X → TypeTree.{u}} [hRec : ∀ x, TypeTree.Fintype (rest x)] :
    TypeTree.Fintype (TypeTree.node X rest) :=
  .node hFin hRec

/-- Extract the `Fintype` instance for the move space of the root node. -/
@[expose, reducible]
def rootFintype {X : Type u} {rest : X → TypeTree.{u}}
    (h : TypeTree.Fintype (TypeTree.node X rest)) : Fintype X :=
  match h with
  | .node hFin _ => hFin

/-- Extract the ornament for every continuation of the root node. -/
@[expose, reducible]
def rest {X : Type u} {rest : X → TypeTree.{u}}
    (h : TypeTree.Fintype (TypeTree.node X rest)) : ∀ x, TypeTree.Fintype (rest x) :=
  match h with
  | .node _ hRec => hRec

end TypeTree.Fintype

/-- Recursive nonempty-branching ornament on an interaction type tree.

The `.done` case holds vacuously. At a `.node X rest`, the ornament stores a
`Nonempty X` witness and recursively requires every continuation to be
nonempty-branching. This is separate from `TypeTree.Fintype`: a finite move
space may be empty. -/
protected class inductive TypeTree.Nonempty : TypeTree.{u} → Prop where
  | done : TypeTree.Nonempty TypeTree.done
  | node {X : Type u} (hNonempty : Nonempty X)
      {rest : X → TypeTree.{u}} (hRec : ∀ x, TypeTree.Nonempty (rest x)) :
      TypeTree.Nonempty (TypeTree.node X rest)

namespace TypeTree.Nonempty

/-- Canonical `TypeTree.Nonempty` instance for the terminal tree. -/
instance instDone : TypeTree.Nonempty TypeTree.done := .done

/-- Canonical `TypeTree.Nonempty` instance for a node: synthesizes from
`Nonempty X` and a per-branch ornament. -/
instance instNode {X : Type u} [hNonempty : Nonempty X]
    {rest : X → TypeTree.{u}} [hRec : ∀ x, TypeTree.Nonempty (rest x)] :
    TypeTree.Nonempty (TypeTree.node X rest) :=
  .node hNonempty hRec

/-- Extract the `Nonempty` instance for the move space of the root node. -/
theorem rootNonempty {X : Type u} {rest : X → TypeTree.{u}}
    (h : TypeTree.Nonempty (TypeTree.node X rest)) : Nonempty X :=
  match h with
  | .node hNonempty _ => hNonempty

/-- Extract the ornament for every continuation of the root node. -/
theorem rest {X : Type u} {rest : X → TypeTree.{u}}
    (h : TypeTree.Nonempty (TypeTree.node X rest)) : ∀ x, TypeTree.Nonempty (rest x) :=
  match h with
  | .node _ hRec => hRec

end TypeTree.Nonempty

end Interaction

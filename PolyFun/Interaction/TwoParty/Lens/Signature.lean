/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Free.Path
public import PolyFun.Interaction.TwoParty.Role

/-!
# Ownership lenses

This file defines the lens presentation of two-party protocols. The target polynomial
`rolePoly` has positions that pair a role, the owner of the move, with a move type, and its
directions at a position are the moves. A lens from a source polynomial `P` to `rolePoly`
assigns an owner and a move type to each source position. Source directions describe shape
choices, and the backward component of the lens selects a shape branch from a runtime move. A
runtime move may carry more information than the branch it selects.

## Main definitions

* `Interaction.TwoParty.Lens.rolePoly`: the polynomial of roles and move types in `Type u`.
* `Interaction.TwoParty.Lens.ofRoles`: assign roles to the positions of a polynomial and keep
  its directions as moves.
* `Interaction.TwoParty.Lens.owner`, `Interaction.TwoParty.Lens.Move`: the owner and the move
  type at a source position.
* `Interaction.TwoParty.Lens.Participant`: the two agents, `focal` and `counterpart`.
* `Interaction.TwoParty.Lens.Schedule`: which participant's action runs first at each boundary.

## Implementation notes

`Interaction.TwoParty.Lens.Participant` is a separate type from
`Interaction.TwoParty.Participant` in `PolyFun/Interaction/TwoParty/Syntax.lean`, with the same
two constructors.
-/

public section

universe u uA uB

namespace Interaction.TwoParty.Lens

open PFunctor

/-- Polynomial of roles and move carriers in `Type u`. -/
@[expose, implicit_reducible] def rolePoly : PFunctor.{u+1, u} := ⟨Role × Type u, fun r => r.2⟩

/-- Assign roles to the positions of a polynomial without erasing its directions. -/
@[expose] def ofRoles {P : PFunctor.{uA, u}} (roles : P.A → Role) :
    PFunctor.Lens P rolePoly where
  toFunA a := (roles a, P.B a)
  toFunB _ x := x

/-- Owner of the move at a source position. -/
@[expose] def owner {P : PFunctor.{uA, uB}} (l : PFunctor.Lens P rolePoly.{u})
    (a : P.A) : Role := (l.toFunA a).1

/-- Runtime move at a source position, which may carry more information than a branch. -/
@[expose, implicit_reducible] def Move {P : PFunctor.{uA, uB}} (l : PFunctor.Lens P rolePoly.{u})
    (a : P.A) : Type u := (l.toFunA a).2

/-- Participants in a focused interaction. -/
inductive Participant : Type u where
  | focal
  | counterpart
  deriving DecidableEq

/-- Order of the two effect slots at every boundary, including the terminal boundary. -/
inductive Schedule where
  | focalFirst
  | counterpartFirst
  deriving DecidableEq

end Interaction.TwoParty.Lens

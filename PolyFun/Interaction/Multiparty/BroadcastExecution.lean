/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Basic.Interaction
public import PolyFun.Interaction.Basic.Sampler
public import PolyFun.Interaction.Multiparty.Broadcast
-- import all: unfolds `localSyntax`
import all PolyFun.Interaction.Multiparty.Core

/-!
# Running every party of a broadcast protocol

In the broadcast model each node has one acting party, and every other party observes the
chosen move. This file runs all parties together. `syntaxOver` gives each party its node as a
`ViewMode.Action`: it picks at the nodes it owns and observes elsewhere. Each party's endpoints
are therefore its `Broadcast.Strategy` endpoints for the resolver `view · me`
(`strategyOver_syntaxOver`). The owner/observer syntax of `TypeTree.Ownership` does not give
that identification. `deterministic` is the one-step law in which the owner's pick is the move
and every other party follows it.

A deterministic sampler `TypeTree.Sampler Id spec` chooses a move at every node. It is
therefore a pure strategy profile. `project` gives each party its share: the sampler's move and the
continuation below it at the party's own nodes, and the sampler's continuations after every move
elsewhere.
`run_project` shows that running every party's share reproduces `TypeTree.samplePath`. This is
the deterministic, single-run case of endpoint projection for choreographies: one resolved
profile splits into one endpoint per party, and together the endpoints play the same path.

The law uses `Id`. In this model a party may also run effects when it observes a move.
Running the effects of every party in a general monad would need a finite enumeration of the
parties, and a lift of their effects into the law's universe when parties live above the
moves.

`view` decides ownership by equality, so it applies to every party type with decidable
equality, and `deterministic` and `project` are stated for it. For a concrete party type, a
resolver written by pattern matching keeps endpoint types definitionally transparent, as the
examples in `PolyFunTest/Interaction/Multiparty/Examples.lean` show.

## Main definitions

* `Interaction.Multiparty.Broadcast.view`: the view of a party at a node: it picks the move at its
  own nodes and observes it elsewhere.
* `Interaction.Multiparty.Broadcast.syntaxOver`: the local syntax of all parties in the broadcast
  model.
* `Interaction.Multiparty.Broadcast.deterministic`: the one-step law in `Id` in which the owner's
  pick is the move.
* `Interaction.Multiparty.Broadcast.project`: a party's share of a deterministic sampler.

## Main statements

* `Interaction.Multiparty.Broadcast.strategyOver_syntaxOver`: a party's strategies under
  `syntaxOver` are its `Broadcast.Strategy` strategies for the resolver `view · me`.
* `Interaction.Multiparty.Broadcast.run_project`: running every party's share of a deterministic
  sampler reproduces the sampler's path.
-/

public section

universe u v

namespace Interaction
namespace Multiparty
namespace Broadcast

open PFunctor

variable {Party : Type v} [DecidableEq Party]

/-- The broadcast view of `me` at a node owned by `owner`: the owner picks the move, and
every other party observes it. -/
@[expose] def view (owner me : Party) {X : Type u} : ViewMode X :=
  if me = owner then .pick else .observe

theorem view_of_eq {owner me : Party} (h : me = owner) {X : Type u} :
    view owner me (X := X) = .pick :=
  ite_eq_left_iff.2 fun h' => absurd h h'

theorem view_of_ne {owner me : Party} (h : me ≠ owner) {X : Type u} :
    view owner me (X := X) = .observe :=
  ite_eq_right_iff.2 fun h' => absurd h' h

/-- Each party's local node is its broadcast action at the node's owner. -/
@[expose] def syntaxOver (m : Type u → Type u) :
    SyntaxOver (Lens.id TypeTree.basePFunctor) Party (fun _ => Party) where
  Node me X owner Cont := (view owner me (X := X)).Action m Cont

/-- A party's endpoint under `syntaxOver` is its `Broadcast.Strategy` endpoint for the
resolver `view · me`. -/
theorem strategyOver_syntaxOver (m : Type u → Type u) (me : Party) :
    (spec : TypeTree.{u}) → (owners : PartyDecoration Party spec) →
    (Out : PFunctor.FreeM.Path spec → Type u) →
    StrategyOver (syntaxOver m) me spec owners Out =
      Broadcast.Strategy m spec owners (fun owner => view owner me) Out
  | .done, _, _ => rfl
  | .node _ rest, ⟨owner, owners⟩, _ => congrArg (ViewMode.Action (view owner me) m)
    (funext fun x => strategyOver_syntaxOver m me (rest x) (owners x) _)

/-- The owner's node object is a pick. -/
def pickOf {m : Type u → Type u} {X : Type u} {owner : Party} {Cont : X → Type u}
    (node : (syntaxOver (Party := Party) m).Node owner X owner Cont) : m ((x : X) × Cont x) :=
  cast (congrArg (fun view => ViewMode.Action view m Cont) (view_of_eq rfl)) node

/-- Another party's node object observes the move. -/
def observeOf {m : Type u → Type u} {X : Type u} {owner me : Party} (h : me ≠ owner)
    {Cont : X → Type u} (node : (syntaxOver (Party := Party) m).Node me X owner Cont) :
    (x : X) → m (Cont x) :=
  cast (congrArg (fun view => ViewMode.Action view m Cont) (view_of_ne h)) node

/-- A pick is the node object of the node's owner. -/
def ofPick {m : Type u → Type u} {X : Type u} {owner me : Party} (h : me = owner)
    {Cont : X → Type u} (pick : m ((x : X) × Cont x)) :
    (syntaxOver (Party := Party) m).Node me X owner Cont :=
  cast (congrArg (fun view => ViewMode.Action view m Cont) (view_of_eq h)).symm pick

/-- An observer is the node object of every party other than the node's owner. -/
def ofObserve {m : Type u → Type u} {X : Type u} {owner me : Party} (h : me ≠ owner)
    {Cont : X → Type u} (observe : (x : X) → m (Cont x)) :
    (syntaxOver (Party := Party) m).Node me X owner Cont :=
  cast (congrArg (fun view => ViewMode.Action view m Cont) (view_of_ne h)).symm observe

@[simp]
theorem pickOf_ofPick {m : Type u → Type u} {X : Type u} {owner : Party} {Cont : X → Type u}
    (pick : m ((x : X) × Cont x)) :
    pickOf (ofPick (Party := Party) (owner := owner) rfl pick) = pick :=
  eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

@[simp]
theorem observeOf_ofObserve {m : Type u → Type u} {X : Type u} {owner me : Party}
    (h : me ≠ owner) {Cont : X → Type u} (observe : (x : X) → m (Cont x)) :
    observeOf h (ofObserve h observe) = observe :=
  eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- The deterministic broadcast law: the owner's pick is the move, and every other party
follows it. -/
def deterministic : InteractionOver (Lens.id TypeTree.basePFunctor) Party (fun _ => Party)
    (syntaxOver Id) Id where
  interact {_} {owner} {Cont} {_} profile k :=
    match pickOf (profile owner) with
    | ⟨x, next⟩ =>
      k x fun p =>
        if h : p = owner then cast (congrArg (fun q => Cont q x) h.symm) next
        else observeOf h (profile p) x

/-- One step of `deterministic`: the owner's pick gives the move and the owner's continuation,
and every other party's node is applied to the move. -/
theorem deterministic_interact {X : Type u} {owner : Party} {Cont : Party → X → Type u}
    {Result : Type (max u v)} (profile : (p : Party) → (syntaxOver Id).Node p X owner (Cont p))
    (k : (x : X) → ((p : Party) → Cont p x) → Id Result) :
    deterministic.interact (γ := owner) profile k =
      match pickOf (profile owner) with
      | ⟨x, next⟩ =>
        k x fun p =>
          if h : p = owner then cast (congrArg (fun q => Cont q x) h.symm) next
          else observeOf h (profile p) x := by
  simp only [deterministic]
  rfl

/-- A party's share of a deterministic sampler: the sampler's move and the continuation below
it at each node the party owns, and the sampler's continuation after every move elsewhere. -/
def project (me : Party) : (spec : TypeTree.{u}) → (owners : PartyDecoration Party spec) →
    TypeTree.Sampler Id spec → StrategyOver (syntaxOver Id) me spec owners fun _ => PUnit
  | .done, _, _ => ⟨⟩
  | .node _ rest, ⟨owner, owners⟩, ⟨x, sampler⟩ =>
      if h : me = owner then ofPick h ⟨x, project me (rest x) (owners x) (sampler x)⟩
      else ofObserve h fun y => project me (rest y) (owners y) (sampler y)

private theorem pickOf_project (owner : Party) {X : Type u} (rest : X → TypeTree.{u})
    (owners : ∀ x, PartyDecoration Party (rest x)) (x : X)
    (sampler : ∀ x, TypeTree.Sampler Id (rest x)) :
    pickOf (project owner (.node X rest) ⟨owner, owners⟩ ⟨x, sampler⟩) =
      ⟨x, project owner (rest x) (owners x) (sampler x)⟩ := by
  rw [project, dite_eq_left_of_eq_true (eq_self owner), pickOf_ofPick]

private theorem observeOf_project {owner me : Party} (h : me ≠ owner) {X : Type u}
    (rest : X → TypeTree.{u}) (owners : ∀ x, PartyDecoration Party (rest x)) (x : X)
    (sampler : ∀ x, TypeTree.Sampler Id (rest x)) :
    observeOf h (project me (.node X rest) ⟨owner, owners⟩ ⟨x, sampler⟩) =
      fun y => project me (rest y) (owners y) (sampler y) := by
  rw [project, dite_eq_right_of_eq_false (eq_false h), observeOf_ofObserve]

/-- One step of `deterministic` on the parties' shares plays the sampler's move, and every
party continues with its share of the subtree below that move. -/
theorem deterministic_interact_project {X : Type u} (owner : Party) (rest : X → TypeTree.{u})
    (owners : ∀ x, PartyDecoration Party (rest x)) (x : X)
    (sampler : ∀ x, TypeTree.Sampler Id (rest x)) {Result : Type (max u v)}
    (k : (y : X) → ((p : Party) →
      StrategyOver (syntaxOver Id) p (rest y) (owners y) fun _ => PUnit) → Id Result) :
    deterministic.interact (γ := owner)
        (fun p => project p (.node X rest) ⟨owner, owners⟩ ⟨x, sampler⟩) k =
      k x fun p => project p (rest x) (owners x) (sampler x) := by
  rw [deterministic_interact, pickOf_project]
  refine congrArg (k x) (funext fun p => ?_)
  by_cases h : p = owner
  · subst h
    simp
  · simp only [h, ↓reduceDIte, observeOf_project h]

/-- Running every party's share of a deterministic sampler reproduces the sampler's path. -/
theorem run_project : (spec : TypeTree.{u}) → (owners : PartyDecoration Party spec) →
    (sampler : TypeTree.Sampler Id spec) →
    (Id.run (InteractionOver.run owners (fun p => project p spec owners sampler)
      (fun _ _ => PUnit.unit) deterministic)).1 = Id.run (TypeTree.samplePath spec sampler)
  | .done, _, _ => rfl
  | .node X rest, ⟨owner, owners⟩, ⟨x, sampler⟩ => by
    rw [TypeTree.samplePath_id_node, InteractionOver.run_liftBind, deterministic_interact_project]
    exact congrArg (Sigma.mk x) (run_project (rest x) (owners x) (sampler x))

end Broadcast
end Multiparty
end Interaction

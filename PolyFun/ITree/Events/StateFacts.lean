/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Events.State
public import PolyFun.ITree.Bisim.Bind

/-! # Laws for state interpretation

This file proves exact computation rules for `ITree.interpState` and `ITree.runState`, defined
in `PolyFun/ITree/Events/State.lean`. State operations take one silent step, ordinary silent steps
are preserved, and external events remain visible.

## Main statements

* `ITree.interpState_pure`, `ITree.interpState_step`, `ITree.interpState_get`,
  `ITree.interpState_put`, `ITree.interpState_query_external`: the computation rule for each kind
  of node.
* `ITree.interpState_bind`: state interpretation distributes over `bind`, threading the final
  state of the first tree into the continuation.
-/

@[expose] public section

universe uσ uEA uα uβ

namespace ITree

variable {σ : Type uσ} {E : PFunctor.{uEA, uσ}} {α : Type uα}

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the proofs below need `(StateE σ + E).B` at `.inl`/`.inr` events to unfold
there, which goes through the sum functor's `Sum.elim` child family.
`implicit_reducible` restores that without touching simp or typeclass
resolution. -/
attribute [local implicit_reducible] Sum.elim

@[simp] theorem interpState_pure (s : σ) (r : α) :
    interpState (E := E) (pure (F := (StateE σ + E : PFunctor.{max uσ uEA, uσ})) r) s =
      pure (s, r) :=
  eq_pure_of_dest (shape'_corec_apply interpStateStep _)

@[simp] theorem interpState_step (s : σ)
    (t : ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) :
    interpState (step t) s = step (interpState t s) :=
  eq_of_shape'_eq (shape'_corec_apply interpStateStep _)

/-- Answer a read with the current state and continue after one silent step. -/
@[simp] theorem interpState_get (s : σ)
    (k : σ → ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) :
    interpState (query (Sum.inl (α := StateE.Shape σ) (β := E.A) StateE.Shape.get) k) s =
      step (interpState (k s) s) :=
  eq_of_shape'_eq (shape'_corec_apply interpStateStep _)

/-- Run the continuation with the assigned state after one silent step. -/
@[simp] theorem interpState_put (s s' : σ)
    (k : PUnit.{uσ + 1} → ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) :
    interpState (query (Sum.inl (α := StateE.Shape σ) (β := E.A) (StateE.Shape.put s')) k) s =
      step (interpState (k PUnit.unit) s') :=
  eq_of_shape'_eq (shape'_corec_apply interpStateStep _)

@[simp] theorem interpState_query_external (s : σ) (e : E.A)
    (k : E.B e → ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α) :
    interpState (query (Sum.inr (α := StateE.Shape σ) (β := E.A) e) k) s =
      query e (fun b => interpState (k b) s) :=
  eq_of_shape'_eq (shape'_corec_apply interpStateStep _)

/-- State interpretation is the canonical state-transformer monad morphism. -/
theorem interpState_bind {β : Type uβ}
    (t : ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α)
    (k : α → ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) β)
    (s : σ) :
    interpState (bind t k) s =
      bind (interpState t s) (fun p => interpState (k p.2) p.1) := by
  refine bisim_of_step
    (fun p : σ × ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α =>
      interpState (bind p.2 k) p.1)
    (fun p => bind (interpState p.2 p.1) fun q => interpState (k q.2) q.1) ?_ (s, t)
  rintro ⟨s, t⟩
  induction t using shape_cases with
  | pure r =>
      simp only [bind_pure_left, interpState_pure]
      exact .refl _
  | step t =>
      simp only [bind_step, interpState_step]
      exact .step (s, t)
  | query a next =>
      cases a with
      | inl op =>
          cases op with
          | get =>
              simp only [bind_query, interpState_get, bind_step]
              exact .step (s, next s)
          | put s' =>
              simp only [bind_query, interpState_put, bind_step]
              exact .step (s', next PUnit.unit)
      | inr e =>
          simp only [bind_query, interpState_query_external]
          exact .query e fun b => (s, next b)

@[simp] theorem runState_eq_interpState
    (t : ITree (StateE σ + E : PFunctor.{max uσ uEA, uσ}) α)
    (s : σ) :
    runState t s = interpState t s := rfl

end ITree

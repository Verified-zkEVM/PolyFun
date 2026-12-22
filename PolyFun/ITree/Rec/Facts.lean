/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Rec
public import PolyFun.ITree.Sim.Facts

/-! # Laws for recursive ITree procedures

This file proves the characteristic equations for `ITree.interpMrec`, `ITree.mutualRec`, and
`ITree.fixRec`, defined in `PolyFun/ITree/Rec.lean`. The one-step equations are exact because
`ITree.interpMrec` is a direct `ITree.corec`. Recursive calls are guarded by one silent step, and
external events remain visible.

The algebraic laws follow `Interp/RecursionFacts.v` from the Rocq ITree library, adapted to
PolyFun's polynomial event signatures and M-type implementation.

## Main definitions

* `ITree.recursiveHandler`: the handler that answers recursive events with `ITree.mutualRec` and
  forwards external events unchanged.

## Main statements

* `ITree.interpMrec_pure`, `ITree.interpMrec_step`, `ITree.interpMrec_query_recursive`,
  `ITree.interpMrec_query_external`: the one-step equations.
* `ITree.interpMrec_bind`: recursive interpretation commutes with `bind`, as an equality.
* `ITree.mapSpec_interpMrec`: renaming external events after eliminating recursive calls gives
  the same tree as renaming them first, in both the source tree and the recursive bodies.
* `ITree.mutualRec_eq_interpMrec`, `ITree.fixRec_eq_interpMrec`: `ITree.mutualRec` and
  `ITree.fixRec` reduce to `ITree.interpMrec`.
-/

@[expose] public section

universe uDA uEA uGA uB uα uβ uCallA

namespace ITree

variable {D : PFunctor.{uDA, uB}} {E : PFunctor.{uEA, uB}}
  {α : Type uα} {β : Type uβ}

variable (body : ∀ a : D.A,
  ITree (D + E : PFunctor.{max uDA uEA, uB}) (D.B a))

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the proofs below need `(D + E).B` at `.inl`/`.inr` events to unfold there,
which goes through the sum functor's `Sum.elim` child family.
`implicit_reducible` restores that without touching simp or typeclass
resolution. -/
attribute [local implicit_reducible] Sum.elim

@[simp] theorem interpMrec_pure (r : α) :
    interpMrec body
      (pure (F := (D + E : PFunctor.{max uDA uEA, uB})) r) = pure r := by
  have hstep :
      mutualRecStep body
          (pure (F := (D + E : PFunctor.{max uDA uEA, uB})) r) =
        .mk (.pure r) PEmpty.elim := by
    simp [mutualRecStep]
  apply eq_of_shape'_eq
  rw [interpMrec, shape'_corec_eq _ _ hstep]
  unfold ITree.pure
  rw [ITree.shape'_ofShape]
  congr 1
  funext b
  exact b.elim

@[simp] theorem interpMrec_step
    (t : ITree (D + E : PFunctor.{max uDA uEA, uB}) α) :
    interpMrec body (step t) = step (interpMrec body t) := by
  have hstep : mutualRecStep body (step t) =
      .mk .step (fun _ => t) := by
    simp [mutualRecStep]
  apply eq_of_shape'_eq
  rw [interpMrec, shape'_corec_eq _ _ hstep]
  unfold ITree.step
  rw [ITree.shape'_ofShape]
  rfl

/-- Guard a recursive call by one silent step, then interpret its body and continuation. -/
@[simp] theorem interpMrec_query_recursive (d : D.A)
    (k : D.B d → ITree (D + E : PFunctor.{max uDA uEA, uB}) α) :
    interpMrec body (query (.inl d) k) =
      step (interpMrec body (bind (body d) k)) := by
  have hstep : mutualRecStep body (query (.inl d) k) =
      .mk .step (fun _ => bind (body d) k) := by
    simp [mutualRecStep]
  apply eq_of_shape'_eq
  rw [interpMrec, shape'_corec_eq _ _ hstep]
  unfold ITree.step
  rw [ITree.shape'_ofShape]
  rfl

/-- Keep an external query and interpret its continuation at each answer. -/
@[simp] theorem interpMrec_query_external (e : E.A)
    (k : E.B e → ITree (D + E : PFunctor.{max uDA uEA, uB}) α) :
    interpMrec body (query (.inr e) k) =
      query e (fun b => interpMrec body (k b)) := by
  have hstep : mutualRecStep body (query (.inr e) k) =
      .mk (.query e) k := by
    simp [mutualRecStep]
  apply eq_of_shape'_eq
  rw [interpMrec, shape'_corec_eq _ _ hstep]
  unfold ITree.query
  rw [ITree.shape'_ofShape]
  rfl

/-- Recursive interpretation is a monad morphism: it commutes with bind
exactly, including across recursive calls. -/
theorem interpMrec_bind
    (t : ITree (D + E : PFunctor.{max uDA uEA, uB}) α)
    (k : α → ITree (D + E : PFunctor.{max uDA uEA, uB}) β) :
    interpMrec body (bind t k) =
      bind (interpMrec body t) (fun a => interpMrec body (k a)) := by
  refine bisim_of_step (fun u => interpMrec body (bind u k))
    (fun u => bind (interpMrec body u) fun a => interpMrec body (k a)) ?_ t
  intro u
  induction u using shape_cases with
  | pure r =>
      simp only [bind_pure_left, interpMrec_pure]
      exact .refl _
  | step u =>
      simp only [bind_step, interpMrec_step]
      exact .step u
  | query a c =>
      cases a with
      | inl d =>
          simp only [bind_query, interpMrec_query_recursive, bind_step]
          erw [← bind_assoc (body d) c k]
          exact .step (bind (body d) c)
      | inr e =>
          simp only [bind_query, interpMrec_query_external]
          exact .query e c

/-- Recursive interpretation is natural in the untouched external event
signature. Renaming external events before or after eliminating recursive
calls gives exactly the same tree. -/
theorem mapSpec_interpMrec {G : PFunctor.{uGA, uB}}
    (φ : PFunctor.Lens E G)
    (t : ITree (D + E : PFunctor.{max uDA uEA, uB}) α) :
    mapSpec φ (interpMrec body t) =
      interpMrec
        (fun d => mapSpec
          (PFunctor.Lens.sumMap (PFunctor.Lens.id D) φ) (body d))
        (mapSpec (PFunctor.Lens.sumMap (PFunctor.Lens.id D) φ) t) := by
  let sumLens : PFunctor.Lens
      (D + E : PFunctor.{max uDA uEA, uB})
      (D + G : PFunctor.{max uDA uGA, uB}) :=
    PFunctor.Lens.sumMap (PFunctor.Lens.id D) φ
  let mappedBody : ∀ d : D.A,
      ITree (D + G : PFunctor.{max uDA uGA, uB}) (D.B d) :=
    fun d => mapSpec sumLens (body d)
  refine bisim_of_step (fun u => mapSpec φ (interpMrec body u))
    (fun u => interpMrec mappedBody (mapSpec sumLens u)) ?_ t
  intro u
  induction u using shape_cases with
  | pure r =>
      simp only [interpMrec_pure, mapSpec_pure]
      exact .refl _
  | step u =>
      simp only [interpMrec_step, mapSpec_step]
      exact .step u
  | query a c =>
      cases a with
      | inl d =>
          rw [interpMrec_query_recursive, mapSpec_step, mapSpec_query]
          dsimp [sumLens, PFunctor.Lens.sumMap, PFunctor.Lens.id]
          rw [interpMrec_query_recursive]
          have hmap : mapSpec sumLens (bind (body d) c) =
              bind (mappedBody d) (fun b => mapSpec sumLens (c b)) :=
            mapSpec_bind sumLens (body d) c
          erw [← hmap]
          exact .step (bind (body d) c)
      | inr e =>
          rw [interpMrec_query_external, mapSpec_query, mapSpec_query]
          dsimp [sumLens, PFunctor.Lens.sumMap, PFunctor.Lens.id]
          rw [interpMrec_query_external]
          exact .query (φ.toFunA e) fun b => c (φ.toFunB e b)

/-! ### Recursive interpretation as a handler -/

/-- The canonical handler presenting recursive interpretation as ordinary
ITree simulation. Recursive events invoke `mutualRec body`; external events
are forwarded unchanged. This is the polynomial-functor counterpart of the
upstream ITree handler `mrecursive`. -/
@[implicit_reducible]
def recursiveHandler :
    Handler (D + E : PFunctor.{max uDA uEA, uB}) E :=
  Handler.case_ ⟨mutualRec body⟩ (Handler.id E)

@[simp] theorem recursiveHandler_inl (d : D.A) :
    recursiveHandler body (.inl d) = mutualRec body d := rfl

@[simp] theorem recursiveHandler_inr (e : E.A) :
    recursiveHandler body (.inr e) = Handler.id E e := rfl

/-- Interpreting a lifted recursive event agrees with the canonical recursive
handler up to the productivity guard inserted by `interpMrec`. -/
theorem interpMrec_lift_inl (d : D.A) :
    WeakBisim
      (interpMrec body
        (lift (F := (D + E : PFunctor.{max uDA uEA, uB})) (.inl d)))
      (recursiveHandler body (.inl d)) := by
  have hbind :
      bind (body d)
          (fun b : D.B d =>
            pure (F := (D + E : PFunctor.{max uDA uEA, uB})) b) =
        body d :=
    bind_pure_right (body d)
  rw [lift, interpMrec_query_recursive]
  change WeakBisim
    (step (interpMrec body
      (bind (body d) (fun b : D.B d =>
        pure (F := (D + E : PFunctor.{max uDA uEA, uB})) b))))
    (mutualRec body d)
  rw [hbind]
  exact step_weakBisim _

/-- Interpreting a lifted external event forwards it through the canonical
recursive handler. The trees are equal before promotion to weak
bisimulation. -/
theorem interpMrec_lift_inr (e : E.A) :
    WeakBisim
      (interpMrec body
        (lift (F := (D + E : PFunctor.{max uDA uEA, uB})) (.inr e)))
      (recursiveHandler body (.inr e)) := by
  rw [lift, interpMrec_query_external, recursiveHandler_inr]
  simp only [interpMrec_pure, Handler.id, lift]
  exact WeakBisim.refl _

/-- Definition bridge: `mutualRec` is the recursive interpreter applied to
one body invocation. The guarded recursive-query equation is
`interpMrec_query_recursive`. -/
theorem mutualRec_eq_interpMrec (d : D.A) :
    mutualRec body d = interpMrec body (body d) := rfl

/-- Definition bridge reducing `fixRec` to `interpMrec`. Combine this with
`interpMrec_query_recursive` to expose the silent guard on a recursive call. -/
theorem fixRec_eq_interpMrec {α : Type uCallA} {β : Type uB}
    (body : α →
      ITree (CallE α β + E : PFunctor.{max uCallA uEA, uB}) β)
    (a : α) :
    fixRec body a = interpMrec (D := CallE α β) body (body a) := rfl

end ITree

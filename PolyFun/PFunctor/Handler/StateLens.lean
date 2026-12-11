/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Stateful
public import PolyFun.PFunctor.Free.Resumption
public import PolyFun.PFunctor.Free.WP.Charge

/-!
# Stateful lenses: one-query stateful handlers

A `StatefulLens p r σ` is a stateful handler that answers every outer `p`-query with exactly one
inner `r`-query. At handler state `s`, the outer query `x` is forwarded as `pos (x, s)`, and the
inner answer `e` determines the outer answer `answer (x, s) e` and the next handler state
`update (x, s) e`. Its data is exactly that of a lens from the tensor of `p` with the state monomial
`σy^σ` to `r` (`StatefulLens.equivLens`).

Forwarding, logging, counting and relabelling handlers have this shape. A handler that may answer
without an inner query, such as a cache hit, or with several does not.

## Main definitions

* `PFunctor.StatefulLens`: a stateful handler that answers each outer query with one inner query.
* `PFunctor.StatefulLens.equivLens`: stateful lenses are lenses `p ⊗ σy^σ → r`.
* `PFunctor.StatefulLens.mapFreeM`, `PFunctor.StatefulLens.mapResumption`: stateful substitution
  on programs and on resumptions.
* `PFunctor.StatefulLens.toStateful`: a stateful lens as a stateful handler into free programs.
* `PFunctor.StatefulLens.pullHead`: the partial pullback of a tagged inner answer to a tagged outer
  answer and the next handler state.

## Main statements

* `PFunctor.StatefulLens.toResumption_mapFreeM`: substitution on programs and on resumptions
  agree.
* `PFunctor.StatefulLens.mapFreeM_eq_run`: substitution along a stateful lens is
  `Handler.Stateful.run` of its handler.
* `PFunctor.StatefulLens.wpFold_charge_mapFreeM_le`: at any charge on `r`, the substituted program
  costs at most the source program with each call charged the worst case of its forwarded query.
-/

@[expose] public section

universe u

namespace PFunctor

/-- A stateful lens: a handler for the outer interface `p` that forwards every query as one query
of the inner interface `r`, threading a handler state `σ`. -/
structure StatefulLens (p r : PFunctor.{u, u}) (σ : Type u) where
  /-- The inner query issued for an outer query at a handler state. -/
  pos : p.A × σ → r.A
  /-- The outer answer determined by an inner answer. -/
  answer : (query : p.A × σ) → r.B (pos query) → p.B query.1
  /-- The handler state after an inner answer. -/
  update : (query : p.A × σ) → r.B (pos query) → σ

namespace StatefulLens

variable {p r : PFunctor.{u, u}} {σ : Type u}

/-- A stateful lens is a lens from the tensor of `p` with the state monomial `σy^σ` to `r`: the
forward map issues the inner query, and the backward map returns the outer answer together with the
next handler state. -/
def equivLens : StatefulLens p r σ ≃ Lens (tensor p (selfMonomial σ)) r where
  toFun L := ⟨L.pos, fun query answer ↦ (L.answer query answer, L.update query answer)⟩
  invFun l := ⟨l.toFunA, fun query answer ↦ (l.toFunB query answer).1,
    fun query answer ↦ (l.toFunB query answer).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Stateful substitution of a free program along a stateful lens. -/
def mapFreeM (L : StatefulLens p r σ) {β : Type u} : FreeM p β → σ → FreeM r (β × σ)
  | .pure value, state => .pure (value, state)
  | .liftBind position next, state =>
      .liftBind (L.pos (position, state)) fun answer ↦
        L.mapFreeM (next (L.answer (position, state) answer)) (L.update (position, state) answer)

/-- The one-step coalgebra of stateful substitution on resumptions. -/
def mapStep (L : StatefulLens p r σ) {β : Type u} (x : Resumption p β × σ) :
    (β × σ) ⊕ r.Obj (Resumption p β × σ) :=
  Sum.elim (fun value ↦ Sum.inl (value, x.2))
    (fun query ↦ Sum.inr ⟨L.pos (query.1, x.2), fun answer ↦
      (query.2 (L.answer (query.1, x.2) answer), L.update (query.1, x.2) answer)⟩)
    (Resumption.dest x.1)

/-- Stateful substitution of a resumption along a stateful lens. -/
def mapResumption (L : StatefulLens p r σ) {β : Type u} (computation : Resumption p β)
    (state : σ) : Resumption r (β × σ) :=
  Resumption.corec L.mapStep (computation, state)

/-- Stateful substitution commutes with the embedding of free programs into resumptions. -/
theorem toResumption_mapFreeM (L : StatefulLens p r σ) {β : Type u} (program : FreeM p β)
    (state : σ) :
    FreeM.toResumption (L.mapFreeM program state) =
      L.mapResumption (FreeM.toResumption program) state := by
  induction program generalizing state with
  | pure value =>
      apply Resumption.eq_of_dest_eq
      rw [mapResumption, Resumption.dest_corec]
      rfl
  | lift_bind position next ih =>
      change FreeM.toResumption (L.mapFreeM (FreeM.liftBind position next) state) =
        L.mapResumption (FreeM.toResumption (FreeM.liftBind position next)) state
      apply Resumption.eq_of_dest_eq
      rw [mapResumption, Resumption.dest_corec, mapFreeM, FreeM.dest_toResumption_liftBind]
      simp only [mapStep, FreeM.dest_toResumption_liftBind, Sum.elim_inr, Sum.map_inr]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (funext fun answer ↦ ?_))
      exact ih _ _

/-- A stateful lens as a stateful handler into free programs: one inner query per outer query. -/
@[simps]
def toStateful (L : StatefulLens p r σ) : Handler.Stateful (FreeM r) σ p where
  toFun position state :=
    FreeM.liftBind (L.pos (position, state)) fun answer ↦
    FreeM.pure (L.answer (position, state) answer, L.update (position, state) answer)

/-- Stateful substitution along a stateful lens is `Handler.Stateful.run` of its handler. -/
theorem mapFreeM_eq_run (L : StatefulLens p r σ) {β : Type u} (program : FreeM p β) (state : σ) :
    L.mapFreeM program state = L.toStateful.run program state := by
  induction program generalizing state with
  | pure value => rfl
  | lift_bind position next ih =>
      change L.mapFreeM (FreeM.liftBind position next) state =
        L.toStateful.run (FreeM.liftBind position next) state
      rw [Handler.Stateful.run_liftBind]
      change _ = FreeM.bind (FreeM.liftBind _ _) _
      simp only [mapFreeM, FreeM.bind]
      congr 1
      funext answer
      exact ih _ _

/-- **Program-side substitution cost.** Under any per-position charge `c` on the inner interface,
substituting a program along a stateful lens costs at most the source program with each call at
`a` charged the worst forwarded query over handler states. With unit charges, the substituted
program makes at most as many queries as the source on every branch. -/
theorem wpFold_charge_mapFreeM_le (L : StatefulLens p r σ) (c : r.A → ℕ∞) {β : Type u}
    (x : FreeM p β) (state : σ) :
    FreeM.wpFold (OpSpec.charge c) (L.mapFreeM x state) (fun _ => 0) ≤
      FreeM.wpFold (OpSpec.charge fun a => ⨆ st, c (L.pos (a, st))) x (fun _ => 0) := by
  induction x generalizing state with
  | pure value => exact le_rfl
  | lift_bind position next ih =>
    change c (L.pos (position, state)) +
        (⨆ answer, FreeM.wpFold (OpSpec.charge c)
          (L.mapFreeM (next (L.answer (position, state) answer))
            (L.update (position, state) answer)) fun _ => 0) ≤
      (⨆ st, c (L.pos (position, st))) +
        ⨆ b, FreeM.wpFold (OpSpec.charge fun a => ⨆ st, c (L.pos (a, st))) (next b) fun _ => 0
    gcongr
    · exact le_iSup (fun st => c (L.pos (position, st))) state
    · exact iSup_le fun answer => (ih _ _).trans
        (le_iSup (fun b => FreeM.wpFold (OpSpec.charge fun a => ⨆ st, c (L.pos (a, st)))
          (next b) fun _ => 0) _)

/-- The partial pullback of an inner answer. The input is the status of the outer program (a
returned value `inl` or a pending outer query `inr position`), the handler state, and a tagged
inner answer. If the outer program waits on `position` and the inner answer is tagged with the
inner query `pos (position, state)`, the result is the tagged outer answer and the next handler
state. Otherwise, including when the outer program has returned, the result is `none`. -/
def pullHead [DecidableEq r.A] (L : StatefulLens p r σ) (β : Type u) :
    ((β ⊕ p.A) × σ) × r.Idx → Option (p.Idx × σ) := fun x ↦
  x.1.1.elim (fun _ ↦ none) fun position ↦
    if h : x.2.1 = L.pos (position, x.1.2) then
      some (⟨position, L.answer (position, x.1.2) (h ▸ x.2.2)⟩,
        L.update (position, x.1.2) (h ▸ x.2.2))
    else none

end StatefulLens

end PFunctor

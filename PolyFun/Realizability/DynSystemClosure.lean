/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Realizability.DynSystem

/-!
# Closure of dynamical-system realizability under asynchronous choice

Scheduled interleavings of processes are wrappers of the binary choice product
`DynSystem.choiceProd`: at each step the composite exposes both positions and
a direction selects which side advances while the other is frozen. This file
proves that realizability is closed under that composite.

The flattened index space of a product polynomial is a sigma type, which no
`StepClass` mixin represents. `Lens.IsChoiceAdmissible` therefore routes the
partial direction pullback through the *sum of the flattened operand indices*
`p.Idx ⊕ q.Idx`, which `HasSum` represents compositionally; a free `pull?`
field with an enabled-routing law avoids decidable equality on positions,
exactly as in `Lens.IsDynAdmissible`.

## Main definitions

* `PFunctor.Lens.uliftProd`: regroups a product of lifted polynomials into the lift of the
  product.
* `PFunctor.Lens.IsChoiceAdmissible`: admissibility data for transporting two realizations
  across a lens out of a choice product.
* `PFunctor.DynSystem.Realization.choiceProd`: the product-state realization of a wrapped
  asynchronous choice.

## Main statements

* `PFunctor.DynSystem.IsRealizableBy.wrapChoiceProd`: realizability is closed under a wrapped
  asynchronous choice, given a choice-admissibility certificate for the lens.
* `PFunctor.DynSystem.IsRealizableBy.ulift_wrapChoiceProd`: the same closure for systems
  brought into one universe with `DynSystem.ulift`.

## Implementation notes

A two-stage factoring (realize `choiceProd`, then transport along the lens)
is impossible: the intermediate boundary would need a representation of the
sigma-shaped index space. `Realization.choiceProd` therefore fuses the
product-state machine with the lens transport, as `seqComp` fuses its phases
on the returning track.

In `IsRealizableBy.ulift_wrapChoiceProd` the operands and the composite are all
`DynSystem.ulift`s, the certificate is stated for the composition of `Lens.uliftProd` with
`lens.uliftMap`, and the composite state representation `ULift (S × T)` is assembled with
`StepClass.HasULiftProd`. This is the form that applies to systems whose state, positions and
directions live in different universes.
-/

@[expose] public section

universe u v uS uA uB vA vB

namespace PFunctor

/- Lean compares the sigma presentations of polynomial objects and indices at
implicit transparency in the flattened maps below. -/
attribute [local implicit_reducible] PFunctor.Idx PFunctor.ulift PFunctor.Lens.comp
  PFunctor.Lens.uliftMap DynSystem.wrap DynSystem.expose DynSystem.update DynSystem.choiceProd
  DynSystem.ulift

/-! ## The regrouping lens -/

/-- Regroup a product of lifted polynomials into the lift of the product:
positions pair after unlifting, and a lifted composite direction routes to the
side it selects. -/
def Lens.uliftProd (p q : PFunctor.{uA, uB}) :
    Lens
      (PFunctor.prod (PFunctor.ulift.{uA, uB, vA, vB} p)
        (PFunctor.ulift.{uA, uB, vA, vB} q))
      (PFunctor.ulift.{uA, uB, vA, vB} (PFunctor.prod p q)) where
  toFunA x := ULift.up (x.1.down, x.2.down)
  toFunB _ d :=
    d.down.elim (fun d₁ => Sum.inl (ULift.up d₁)) (fun d₂ => Sum.inr (ULift.up d₂))

attribute [local implicit_reducible] Lens.uliftProd

namespace DynSystem

variable {p q r : PFunctor.{u, u}} {S T : Type u}

/-! ## The choice-admissibility certificate -/

/-- Admissibility data for transporting two realizations across a lens out of
a choice product `PFunctor.prod p q ⟹ r`.  The partial pullback lands in the
sum of the flattened operand indices; on every enabled target direction it
routes the lens's dependent pullback to the side it selects, tagged with that
side's exposed position.  No decidable equality on positions is assumed. -/
structure _root_.PFunctor.Lens.IsChoiceAdmissible
    (C : StepClass.{u, v}) [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
    {p q r : PFunctor.{u, u}}
    (left : Boundary C p) (right : Boundary C q) (target : Boundary C r)
    (lens : Lens (PFunctor.prod p q) r) where
  /-- The lens position map is admissible at paired operand positions. -/
  onPos : C.Hom (P.prod left.pos right.pos) target.pos lens.toFunA
  /-- A first-order partial extension of the routed direction pullback. -/
  pull? : (p.A × q.A) × r.Idx → Option (p.Idx ⊕ q.Idx)
  /-- The routed pullback is admissible. -/
  onPull : C.Hom (P.prod (P.prod left.pos right.pos) target.idx)
    (StepClass.HasOption.option (S.sum left.idx right.idx)) pull?
  /-- On every enabled target direction the extension routes the lens's
  dependent pullback, tagged with the exposing side's position. -/
  pull?_enabled : ∀ (a : p.A × q.A) (d : r.B (lens.toFunA a)),
    pull? (a, ⟨lens.toFunA a, d⟩) =
      some ((lens.toFunB a d).elim
        (fun d₁ => Sum.inl ⟨a.1, d₁⟩) (fun d₂ => Sum.inr ⟨a.2, d₂⟩))

/-- Route a flattened target index back through a choice-product lens at a
supplied pair of source positions, choosing classically on the position tag.
The classical constructor for `Lens.IsChoiceAdmissible.pull?`. -/
def _root_.PFunctor.Lens.pullChoicePosIdx [DecidableEq r.A]
    (lens : Lens (PFunctor.prod p q) r) :
    (p.A × q.A) × r.Idx → Option (p.Idx ⊕ q.Idx) := fun input =>
  if h : input.2.1 = lens.toFunA input.1 then
    some ((lens.toFunB input.1 (h ▸ input.2.2)).elim
      (fun d₁ => Sum.inl ⟨input.1.1, d₁⟩) (fun d₂ => Sum.inr ⟨input.1.2, d₂⟩))
  else none

theorem _root_.PFunctor.Lens.pullChoicePosIdx_enabled [DecidableEq r.A]
    (lens : Lens (PFunctor.prod p q) r) (a : p.A × q.A)
    (d : r.B (lens.toFunA a)) :
    lens.pullChoicePosIdx (a, ⟨lens.toFunA a, d⟩) =
      some ((lens.toFunB a d).elim
        (fun d₁ => Sum.inl ⟨a.1, d₁⟩) (fun d₂ => Sum.inr ⟨a.2, d₂⟩)) :=
  dite_eq_left rfl

/-! ## The fused product-state combinator -/

/-- Product-state realization of a wrapped asynchronous choice.  The private
state pairs the two operand states; the update routes the pulled-back
direction to the side it selects and freezes the other component alongside
it. -/
def Realization.choiceProd
    {C : StepClass.{u, v}} [P : C.HasProd] [Su : C.HasSum] [O : C.HasOption]
    [C.IsDistributive]
    {s : DynSystem S p} {t : DynSystem T q}
    {left : Boundary C p} {right : Boundary C q} {target : Boundary C r}
    {lens : Lens (PFunctor.prod p q) r}
    (R₁ : Realization C left s) (R₂ : Realization C right t)
    (hlens : lens.IsChoiceAdmissible C left right target) :
    Realization C target ((s.choiceProd t).wrap lens) where
  state := P.prod R₁.state R₂.state
  expose_mem := (C.comp_mem (P.map_mem R₁.expose_mem R₂.expose_mem) hlens.onPos :)
  update? := fun y =>
    (hlens.pull? ((s.expose y.1.1, t.expose y.1.2), y.2)).bind fun i =>
      i.elim
        (fun i₁ => (R₁.update? (y.1.1, i₁)).map fun n => (n, y.1.2))
        (fun i₂ => (R₂.update? (y.1.2, i₂)).map fun n => (y.1.1, n))
  update_mem := by
    have hpull : C.Hom (P.prod (P.prod R₁.state R₂.state) target.idx)
        (O.option (Su.sum left.idx right.idx))
        fun y => hlens.pull? ((s.expose y.1.1, t.expose y.1.2), y.2) :=
      C.comp_mem (P.pairRight_mem (P.map_mem R₁.expose_mem R₂.expose_mem)) hlens.onPull
    have hleft : C.Hom (P.prod left.idx (P.prod R₁.state R₂.state))
        (O.option (P.prod R₁.state R₂.state))
        fun x => (R₁.update? (x.2.1, x.1)).map fun n => (n, x.2.2) := by
      have hreorder : C.Hom (P.prod left.idx (P.prod R₁.state R₂.state))
          (P.prod (P.prod R₁.state left.idx) R₂.state) fun x => ((x.2.1, x.1), x.2.2) :=
        P.pair_mem (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)) (P.fst_mem _ _))
          (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _))
      exact C.comp_mem hreorder
        (C.comp_mem (P.pairRight_mem R₁.update_mem) (O.omapCtx_mem (C.id_mem _)))
    have hright : C.Hom (P.prod right.idx (P.prod R₁.state R₂.state))
        (O.option (P.prod R₁.state R₂.state))
        fun x => (R₂.update? (x.2.2, x.1)).map fun n => (x.2.1, n) := by
      have hreorder : C.Hom (P.prod right.idx (P.prod R₁.state R₂.state))
          (P.prod (P.prod R₂.state right.idx) R₁.state) fun x => ((x.2.2, x.1), x.2.1) :=
        P.pair_mem (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)) (P.fst_mem _ _))
          (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _))
      exact C.comp_mem hreorder
        (C.comp_mem (P.pairRight_mem R₂.update_mem) (O.omapCtx_mem (P.swap_mem _ _)))
    exact C.comp_mem (P.pair_mem hpull (P.fst_mem _ _))
      (O.obindCtx_mem (StepClass.IsDistributive.elimCtx_mem hleft hright))
  update?_enabled := by
    intro st direction
    refine (congrArg (Option.bind · _)
      (hlens.pull?_enabled (s.expose st.1, t.expose st.2) direction)).trans ?_
    change Sum.elim _ _ (Sum.elim _ _ (lens.toFunB (s.expose st.1, t.expose st.2) direction)) =
      some (Sum.elim _ _ (lens.toFunB (s.expose st.1, t.expose st.2) direction))
    rcases lens.toFunB (s.expose st.1, t.expose st.2) direction with d₁ | d₂
    · exact congrArg (Option.map _) (R₁.update?_enabled st.1 d₁)
    · exact congrArg (Option.map _) (R₂.update?_enabled st.2 d₂)

/-! ## The universe-normalized combinator -/

/-- Universe-normalized closure under a wrapped asynchronous choice, for systems whose
state, positions and directions may live in different universes. The operands and the composite are
`DynSystem.ulift`s, the certificate is stated for the composition of
`Lens.uliftProd` with `lens.uliftMap`, and the composite state representation
`ULift (S × T)` is assembled from the operand representations with
`StepClass.HasULiftProd`. -/
theorem IsRealizableBy.ulift_wrapChoiceProd
    {p q r : PFunctor.{uA, uB}} {S T : Type uS}
    {C : StepClass.{max uS uA uB, v}} [P : C.HasProd] [Su : C.HasSum]
    [O : C.HasOption] [C.IsDistributive]
    [U : C.HasULiftProd.{uS, max uA uB}]
    {s : DynSystem S p} {t : DynSystem T q}
    {left : Boundary C (PFunctor.ulift.{uA, uB, max uS uB, max uS uA} p)}
    {right : Boundary C (PFunctor.ulift.{uA, uB, max uS uB, max uS uA} q)}
    {target : Boundary C (PFunctor.ulift.{uA, uB, max uS uB, max uS uA} r)}
    {lens : Lens (PFunctor.prod p q) r}
    (h₁ : IsRealizableBy C left (DynSystem.ulift s))
    (h₂ : IsRealizableBy C right (DynSystem.ulift t))
    (hlens : (Lens.comp
        lens.uliftMap.{uA, uB, uA, uB, max uS uB, max uS uA,
          max uS uB, max uS uA}
        (Lens.uliftProd p q)).IsChoiceAdmissible C left right target) :
    IsRealizableBy C target (DynSystem.ulift ((s.choiceProd t).wrap lens)) := by
  obtain ⟨R₁⟩ := h₁
  obtain ⟨R₂⟩ := h₂
  let R := R₁.choiceProd R₂ hlens
  have hdown := U.down_mem R₁.state R₂.state
  refine ⟨{
    state := U.uliftProd R₁.state R₂.state
    expose_mem := (C.comp_mem hdown R.expose_mem :)
    update? := fun y => (R.update? ((ULift.up y.1.down.1, ULift.up y.1.down.2), y.2)).map
      fun x : ULift S × ULift T => ULift.up (x.1.down, x.2.down)
    update_mem := C.comp_mem (C.comp_mem (P.pairRight_mem hdown) R.update_mem)
      (O.omap_mem (U.up_mem R₁.state R₂.state))
    update?_enabled := fun st direction => ?_ }⟩
  refine (congrArg (Option.map _) (R.update?_enabled
    (ULift.up st.down.1, ULift.up st.down.2) direction)).trans (congrArg some ?_)
  -- Both updates split on the side that `lens` selects, before or after lifting.
  change ULift.up (Prod.map _ _ (Sum.elim _ _ (Sum.elim _ _
      (lens.toFunB (s.expose st.down.1, t.expose st.down.2) direction.down)))) =
    ULift.up (Sum.elim _ _ (lens.toFunB (s.expose st.down.1, t.expose st.down.2) direction.down))
  rcases lens.toFunB (s.expose st.down.1, t.expose st.down.2) direction.down with d₁ | d₂ <;> rfl

/-- Realizability is closed under a wrapped asynchronous choice, given a
choice-admissibility certificate for the lens. -/
theorem IsRealizableBy.wrapChoiceProd
    {C : StepClass.{u, v}} [C.HasProd] [C.HasSum] [C.HasOption]
    [C.IsDistributive]
    {s : DynSystem S p} {t : DynSystem T q}
    {left : Boundary C p} {right : Boundary C q} {target : Boundary C r}
    {lens : Lens (PFunctor.prod p q) r}
    (h₁ : IsRealizableBy C left s) (h₂ : IsRealizableBy C right t)
    (hlens : lens.IsChoiceAdmissible C left right target) :
    IsRealizableBy C target ((s.choiceProd t).wrap lens) :=
  let ⟨R₁⟩ := h₁
  let ⟨R₂⟩ := h₂
  ⟨R₁.choiceProd R₂ hlens⟩

end DynSystem

end PFunctor

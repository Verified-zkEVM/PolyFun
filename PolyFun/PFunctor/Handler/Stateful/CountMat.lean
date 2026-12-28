/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.CountMat
public import PolyFun.PFunctor.Handler.Stateful.Charge

/-!
# Vector budgets for stateful handlers

A call may cost less in some states, as on a cache hit. A single demand matrix bounding
the cost from every state can still be multiplied along a link of two handlers. The
proof transports the outer certificate into the inner units before linking the two.
-/

@[expose] public section

universe uA uA₂ uA₃ v u u' u'' w

namespace PFunctor.Handler.Stateful

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} [Fintype ι] [DecidableEq ι']
  {ω : Type w} [CommSemiring ω] [PartialOrder ω] [IsOrderedRing ω]

/-- A stateful handler with a matrix of demands valid from every initial state. -/
structure Counted (P : PFunctor.{uA, v}) (Q : PFunctor.{uA₂, v}) (S : Type v)
    (c : P.A → ι → ω) (e : Q.A → ι' → ω) where
  /-- The implementation, with private state. -/
  handler : Stateful (FreeM Q) S P
  /-- One row of target resource demands for each source resource. -/
  lens : Lens (bang (y^ι' : PFunctor.{0, u'})) (y^ι : PFunctor.{0, u})
  /-- The charge of each call is bounded even from a cold start. -/
  certificate : handler.WithinCharge e (demandHom (lens.demand ω) lens.demand_nonneg ∘ c)

namespace Counted

variable {P : PFunctor.{uA, v}} {Q : PFunctor.{uA₂, v}} {R : PFunctor.{uA₃, v}}
  {S T : Type v} {c : P.A → ι → ω} {e : Q.A → ι' → ω} {f : R.A → ι'' → ω}

/-- A stateless handler keeps its demand matrix when lifted over any private state. -/
def lift (D : Handler.Counted P Q c e) : Counted P Q S c e where
  handler := Stateful.lift D.handler
  lens := D.lens
  certificate := Handler.WithinCharge.lift D.certificate

/-- Certify a package directly by a table of natural multiplicities. -/
def ofNatDemand [Fintype ι'] (h : Stateful (FreeM Q) S P) (d : ι → ι' → ℕ)
    (hh : h.WithinCharge e (fun a => ∑ i, c a i • fun j => (d i j : ω))) :
    Counted P Q S c e where
  handler := h
  lens := Lens.ofCountMat d
  certificate := by
    intro a s
    have hd : (Lens.ofCountMat d).demand ω = fun i j => (d i j : ω) := by
      funext i j
      simp [Lens.demand]
    rw [Function.comp_apply, demandHom_apply, hd]
    exact hh a s

/-- The same vector budget applies to a run from any initial state. -/
theorem isChargeBound_run (D : Counted P Q S c e) {α : Type v} {x : FreeM P α}
    {b : ι → ω} (hx : x.IsChargeBound c b) (s : S) :
    (D.handler.run x s).IsChargeBound e (Matrix.vecMul b (Matrix.of (D.lens.demand ω))) := by
  rw [← D.lens.demandHom_demand]
  simpa only [map_zero] using D.certificate.run (hx.map (demandHom _ D.lens.demand_nonneg)) s

variable [Fintype ι'] [DecidableEq ι'']

/-- Link packages, keeping both states and composing their demand lenses. -/
def link (outer : Counted P Q S c e) (inner : Counted Q R T e f) :
    Counted P R (S × T) c f where
  handler := outer.handler.link inner.handler
  lens := Lens.bangComp outer.lens inner.lens
  certificate := by
    have h := (outer.certificate.map
      (demandHom (inner.lens.demand ω) inner.lens.demand_nonneg)).link inner.certificate
    intro a s
    have ha := h a s
    simp only [Function.comp_apply, demandHom_demandHom] at ha
    rw [Function.comp_apply, demandHom_apply, Lens.demand_bangComp]
    exact ha

/-- A run through two packages costs at most the source budget times their matrix product. -/
theorem isChargeBound_run_link (outer : Counted P Q S c e) (inner : Counted Q R T e f)
    {α : Type v} {x : FreeM P α} {b : ι → ω} (hx : x.IsChargeBound c b) (s : S × T) :
    ((outer.handler.link inner.handler).run x s).IsChargeBound f
      (Matrix.vecMul b (Matrix.of (outer.lens.demand ω) * Matrix.of (inner.lens.demand ω))) := by
  rw [← Lens.demand_bangComp_eq_mul]
  exact (outer.link inner).isChargeBound_run hx s

end Counted

end PFunctor.Handler.Stateful

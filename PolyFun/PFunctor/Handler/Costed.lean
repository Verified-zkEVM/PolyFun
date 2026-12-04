/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Charge

/-!
# Costed handlers

A layer of cost accounting is an interface with a charge: `P` priced by `c : P.A → ω`. An
implementation of `P` one layer down, by programs over `Q` priced by `d : Q.A → ω'`, is
*costed* when it comes with an **exchange** `E : ω →+o ω'` that converts prices between the
layers, and every call at `a` is implemented within `E (c a)` (`Handler.Costed`).

* A bound transfers along a costed handler: a program within `B` is simulated within `E B`
  (`Costed.transfer`), and in value form a simulated program costs at most `E` of the
  original's cost (`Costed.cost_liftM_le`).
* Costed handlers compose, composing their exchanges (`Costed.comp`), and the identity
  handler is certified by the identity exchange (`Costed.id`). Certificates therefore chain
  through the layers of a cost argument: a specification implemented by an algorithm, the
  algorithm compiled to instructions, and so on.
* A reduction runs a setup program, then the source program through a costed handler, then a
  finishing program; the handler and the finishing program may use the setup's result, such as
  keys or tables. Its bound is affine in the source budget, `setupCost + E B + finishCost`
  (`CostedReduction.run_isChargeBound`).

The exchange is monotone and additive, so it handles changes of unit (one hash is `k`
compressions), changes of cost type (per-kind counts to weighted totals) and the identity. Costs
that are not additive across a layer, such as a cache answering repeated calls, are handled by the
amortized transfer of `PolyFun.PFunctor.Handler.Charge`.

## Main definitions

* `PFunctor.Handler.Costed`: a free handler with an exchange of prices under which each call is
  implemented within its exchanged price.
* `PFunctor.Handler.Costed.id`, `PFunctor.Handler.Costed.comp`: the identity costed handler and
  the composite of two costed handlers.
* `PFunctor.Handler.CostedReduction`: a setup program, a costed handler and a finishing program,
  each with a budget.
* `PFunctor.Handler.CostedReduction.run`: the reduced program.
* `PFunctor.Handler.CostedReduction.bound`: the affine bound `setupCost + E B + finishCost`.

## Main statements

* `PFunctor.Handler.Costed.transfer`: a program within `B` is simulated within `E B`.
* `PFunctor.Handler.Costed.cost_liftM_le`: the value form of the transfer.
* `PFunctor.Handler.CostedReduction.run_isChargeBound`: a source program within `B` reduces to a
  target program within the reduction's bound.
-/

@[expose] public section

universe uA uA₂ uA₃ uB uB₂ uB₃ w w' w''

namespace PFunctor

namespace Handler

variable {ω : Type w} {ω' : Type w'} {ω'' : Type w''}

section Costed

variable [AddMonoid ω] [Preorder ω] [AddMonoid ω'] [Preorder ω'] [AddMonoid ω''] [Preorder ω'']

/-- A handler implementing `P` by programs over `Q`, with an exchange from `P`'s prices to `Q`'s
under which each call at `a` is implemented within `exchange (c a)`. -/
structure Costed (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₂, uB₂}) (c : P.A → ω)
    (d : Q.A → ω') where
  /-- The implementation of each call. -/
  handler : Handler (FreeM Q) P
  /-- The conversion of prices from `P`'s layer to `Q`'s. -/
  exchange : ω →+o ω'
  /-- Each call is implemented within its exchanged price. -/
  certificate : handler.WithinCharge d (exchange ∘ c)

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}

namespace Costed

/-- The identity handler, certified by the identity exchange. -/
def id (P : PFunctor.{uA, uB}) (c : P.A → ω) : Costed P P c c where
  handler := Handler.id P
  exchange := OrderAddMonoidHom.id ω
  certificate := withinCharge_id c

/-- Costed handlers compose: implement by `f`, then implement `f`'s target by `g`, exchanging
prices through both. -/
def comp [AddLeftMono ω''] [AddRightMono ω''] {Q : PFunctor.{uA₂, uB}} {c : P.A → ω} {d : Q.A → ω'}
    {e : R.A → ω''}
    (g : Costed Q R d e) (f : Costed P Q c d) : Costed P R c e where
  handler := g.handler.comp f.handler
  exchange := g.exchange.comp f.exchange
  certificate a := by
    have h := (f.certificate a).map g.exchange
    rw [map_zero] at h
    exact h.liftM g.handler g.certificate

/-- The exchange of a composite is the composite of the exchanges. -/
@[simp]
theorem comp_exchange [AddLeftMono ω''] [AddRightMono ω''] {Q : PFunctor.{uA₂, uB}} {c : P.A → ω}
    {d : Q.A → ω'} {e : R.A → ω''}
    (g : Costed Q R d e) (f : Costed P Q c d) :
    (g.comp f).exchange = g.exchange.comp f.exchange :=
  rfl

/-- **Transfer.** A program within budget `B`, simulated through a costed handler, is within the
exchanged budget. -/
theorem transfer [AddLeftMono ω'] [AddRightMono ω'] {c : P.A → ω} {d : Q.A → ω'}
    (f : Costed P Q c d)
    {α : Type uB} {x : FreeM P α} {B s : ω} (hx : x.IsChargeBound c B s) :
    (x.liftM f.handler).IsChargeBound d (f.exchange B) (f.exchange s) :=
  (hx.map f.exchange).liftM f.handler f.certificate

end Costed

end Costed

section Value

variable [AddMonoid ω] [CompleteLattice ω] [AddMonoid ω'] [CompleteLattice ω']
  [AddLeftMono ω'] [AddRightMono ω'] [CanonicallyOrderedAdd ω'] [AddSupDistrib ω']
  {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}

/-- **Transfer, value form.** A program simulated through a costed handler costs at most the
exchange of the original's worst-case cost. -/
theorem Costed.cost_liftM_le {c : P.A → ω} {d : Q.A → ω'} (f : Costed P Q c d)
    {α : Type uB} (x : FreeM P α) :
    FreeM.cost d (x.liftM f.handler) ≤ f.exchange (FreeM.cost c x) := by
  refine (FreeM.cost_liftM_le d f.handler x).trans
    ((FreeM.cost_mono (fun a => ?_) x).trans (FreeM.cost_comp_le f.exchange c x))
  have h := FreeM.cost_le_of_isChargeBound (f.certificate a)
  rw [zero_add] at h
  exact h

end Value

section Reduction

variable [AddMonoid ω] [Preorder ω] [AddMonoid ω'] [Preorder ω'] [AddLeftMono ω']
  [AddRightMono ω'] [CanonicallyOrderedAdd ω'] {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}

/-- A reduction from a `P`-program to a `Q`-program: run `setup`, then the source program through
an implementation certified with one exchange, then `finish` on its result. The implementation and
`finish` may use the result of `setup`. Each of the two extra stages has a budget. -/
structure CostedReduction (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₂, uB₂}) (c : P.A → ω)
    (d : Q.A → ω') (σ α β : Type uB) where
  /-- Work before running the source program, producing data for the later stages. -/
  setup : FreeM Q σ
  /-- The implementation of the source calls, given the result of `setup`. -/
  handler : σ → Handler (FreeM Q) P
  /-- The conversion of prices from `P`'s layer to `Q`'s, the same for every setup result. -/
  exchange : ω →+o ω'
  /-- Each call is implemented within its exchanged price, whatever `setup` returned. -/
  certificate : ∀ k, (handler k).WithinCharge d (exchange ∘ c)
  /-- Work after the source program returns, given the result of `setup`. -/
  finish : σ → α → FreeM Q β
  /-- The budget of `setup`. -/
  setupCost : ω'
  /-- The budget of `finish`, uniform in the setup and source results. -/
  finishCost : ω'
  /-- `setup` stays within `setupCost`. -/
  setup_le : setup.IsChargeBound d setupCost
  /-- `finish` stays within `finishCost` for every setup result and source output. -/
  finish_le : ∀ k a, (finish k a).IsChargeBound d finishCost

namespace CostedReduction

variable {c : P.A → ω} {d : Q.A → ω'} {σ α β : Type uB}

/-- The costed handler for one result of `setup`. -/
def toCosted (r : CostedReduction P Q c d σ α β) (k : σ) : Costed P Q c d :=
  ⟨r.handler k, r.exchange, r.certificate k⟩

/-- The reduced program. -/
def run (r : CostedReduction P Q c d σ α β) (x : FreeM P α) : FreeM Q β :=
  FreeM.bind r.setup fun k => FreeM.bind (x.liftM (r.handler k)) (r.finish k)

/-- The reduction's cost transformer: affine in the source budget. -/
def bound (r : CostedReduction P Q c d σ α β) (B : ω) : ω' :=
  r.setupCost + r.exchange B + r.finishCost

omit [CanonicallyOrderedAdd ω'] in
/-- The reduction's bound is monotone in the source budget. -/
theorem bound_mono (r : CostedReduction P Q c d σ α β) : Monotone r.bound :=
  fun _ _ h => add_le_add (add_le_add le_rfl (r.exchange.monotone' h)) le_rfl

/-- **The reduction's bound.** A source program within `B` reduces to a target program within
`setupCost + E B + finishCost`. -/
theorem run_isChargeBound (r : CostedReduction P Q c d σ α β) {x : FreeM P α} {B : ω}
    (hx : x.IsChargeBound c B) : (r.run x).IsChargeBound d (r.bound B) := by
  have hmid : ∀ k, (x.liftM (r.handler k)).IsChargeBound d (r.exchange B) := fun k => by
    have h := (r.toCosted k).transfer hx
    rw [map_zero] at h
    exact h
  have := r.setup_le.bind fun k => (hmid k).bind (r.finish_le k)
  rwa [← add_assoc] at this

end CostedReduction

end Reduction

end Handler

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Complexity.CostGrading.Basic
public import PolyFun.PFunctor.Handler.Costed
public import PolyFun.PFunctor.Handler.Kleisli

/-!
# Charge bounds as a cost grading

Charge bounds grade the Kleisli category of the free programs over `P`: an arrow
`f : α → FreeM P β` has grade `B` when each program `f a` is within the budget `B` under the price
`c` (`FreeM.IsChargeBound`). A pure arrow is within `0`, and a composite within the sum of the
budgets of its parts, so the unit and the overhead are both `0` (`FreeM.chargeGrading`). The
grades are those of a canonically ordered additive monoid, in which `0` is the least grade.

A costed handler is a change of cost model along substitution (`Handler.Costed.gradingHom`): the
functor is `Handler.substFunctor` of its handler, and the map of grades is its exchange. The
exchange is an additive monoid map, so the change of model is both lax and oplax.

## Main definitions

* `PFunctor.FreeM.chargeGrading`: the grading of `KleisliCat (FreeM P)` by charge bounds.
* `PFunctor.Handler.Costed.gradingHom`: a costed handler as a change of cost model.

## Main statements

* `PFunctor.Handler.Costed.lax_gradingHom`, `PFunctor.Handler.Costed.oplax_gradingHom`: the change
  of model of a costed handler is lax and oplax.
-/

@[expose] public section

universe u uA uA' w w'

open CategoryTheory Complexity

namespace PFunctor

variable {ω : Type w} {ω' : Type w'} [AddMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
  [AddLeftMono ω] [AddRightMono ω] [AddMonoid ω'] [Preorder ω'] [CanonicallyOrderedAdd ω']
  [AddLeftMono ω'] [AddRightMono ω']

/-- The grading of the Kleisli category of `FreeM P` by charge bounds under the price `c`: an arrow
has grade `B` when each of its programs is within the budget `B`. The unit and the overhead are
`0`. -/
def FreeM.chargeGrading (P : PFunctor.{uA, u}) (c : P.A → ω) :
    CostGrading (KleisliCat (FreeM P)) ω where
  Costed {α _} f B := ∀ a : α, (f a).IsChargeBound c B
  unit := 0
  overhead := 0
  mono h hle a := (h a).mono hle
  id_mem _ a := FreeM.isChargeBound_pure a
  comp_mem hf hf' a := by rw [add_zero]; exact (hf a).bind hf'

/-- The arrows costed at `B` by `chargeGrading` are those whose programs are within `B`. -/
theorem FreeM.chargeGrading_costed_iff {P : PFunctor.{uA, u}} {c : P.A → ω}
    {α β : KleisliCat (FreeM P)} (f : α ⟶ β) (B : ω) :
    (FreeM.chargeGrading P c).Costed f B ↔ ∀ a : α, (f a : FreeM P β).IsChargeBound c B :=
  Iff.rfl

namespace Handler.Costed

variable {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u}} {c : P.A → ω} {d : Q.A → ω'}

/-- A costed handler as a change of cost model: substitution of its handler, with its exchange as
the map of grades. -/
def gradingHom (f : Handler.Costed P Q c d) :
    GradingHom (FreeM.chargeGrading P c) (FreeM.chargeGrading Q d) where
  F := Handler.substFunctor f.handler
  φ := f.exchange
  mono := f.exchange.monotone'
  map_costed h a := by have := f.transfer (h a); rwa [map_zero] at this

/-- The change of model of a costed handler is lax. -/
theorem lax_gradingHom (f : Handler.Costed P Q c d) : f.gradingHom.Lax :=
  ⟨by simp [gradingHom, FreeM.chargeGrading], fun g g' => by
    simp [gradingHom, FreeM.chargeGrading]⟩

/-- The change of model of a costed handler is oplax. -/
theorem oplax_gradingHom (f : Handler.Costed P Q c d) : f.gradingHom.Oplax :=
  ⟨by simp [gradingHom, FreeM.chargeGrading], fun g g' => by
    simp [gradingHom, FreeM.chargeGrading]⟩

end Handler.Costed

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Cost
public import PolyFunTest.IPFunctor.Scoped.CostD.FirstOrderValue

/-!
# The calls of a term cost no more than its evaluation

On `query () (reverse x)`, with words and reversal as in
`PolyFunTest/IPFunctor/Scoped/CostD/FirstOrderValue.lean`:

* the calls of the denotation are at most the evaluation's cost when a call costs one unit
  (`Tm.cost_den_le`, `Tm.costUnder_den_le`), whatever the steps cost;
* the bound fails for a call priced at zero, so the price must cover the charge;
* it is strict for a program that only ticks, whose erasure makes no call.

The tests fail if the bound stops needing a price that covers the charge, or comes to need a
hypothesis on the price of a step.
-/

public section

namespace PolyFunTest.CostDCallBound

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor
open PolyFunTest.CostDFirstOrder

example (π : Price words ℕ∞) (η : FOEnv words ctx) :
    FreeM.cost (fun _ => (1 : ℕ∞)) (queryTerm.den (toEnv ctx η)) ≤
      queryTerm.cost (fun _ => 1) π (toEnv ctx η) :=
  Tm.cost_den_le (a := .base ()) π trivial le_rfl queryTerm (liftRel_vRel_toEnv ctx η)

example (π : Price words ℕ∞) (η : FOEnv words ctx) :
    FreeM.costUnder (fun _ => (1 : ℕ∞)) onlyEmpty (queryTerm.den (toEnv ctx η)) ≤
      FreeM.costUnder (Sum.elim (fun _ => 1) id) (allowsLeft onlyEmpty)
        (queryTerm.eval π (toEnv ctx η)) :=
  Tm.costUnder_den_le (a := .base ()) π trivial le_rfl onlyEmpty queryTerm
    (liftRel_vRel_toEnv ctx η)

/-- A free call still counts as one call. -/
example (a : oneCall.toPFunctor.A) :
    ¬ FreeM.cost (fun _ => (1 : ℕ∞)) (erase (ω := ℕ∞) (call a)) ≤
      CostD.cost (fun _ => 0) (call (ω := ℕ∞) a) := by
  rw [erase_call, FreeM.cost_lift, cost_call]
  simp

/-- A program that only ticks makes no call. -/
example : FreeM.cost (fun _ => (1 : ℕ∞)) (erase (tick (P := oneCall.toPFunctor) (2 : ℕ∞))) <
    CostD.cost (fun _ => 1) (tick (P := oneCall.toPFunctor) (2 : ℕ∞)) := by
  rw [erase_tick, FreeM.cost_pure, cost_eq_costWith, costWith_tick]
  simp

end PolyFunTest.CostDCallBound

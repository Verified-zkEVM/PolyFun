/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.PFunctor.Free.Cost.QueryCount
public import CslibFrontier.Languages.Probabilistic.QueryCount.Demand
public import PolyFun.PFunctor.Handler.Demand

/-!
# cslib-frontier's demand laws from PolyFun's

cslib-frontier proves its demand laws `Cslib.OracleComp.IsCostBounded.interpret_demand` and
`interpret_interpret_demand` for families of query budgets. Read per resource through
`isChargeBound_pi_iff`, they are PolyFun's vector-charge laws
`PFunctor.Handler.isChargeBound_liftM_demand` and `isChargeBound_liftM_demand_comp`, under the same
hypotheses and with the same budgets. The two examples below restate cslib-frontier's theorems and
prove them from PolyFun's, and each is followed by the same statement closed by cslib-frontier's
lemma. They fail when either library changes the shape of its demand law, so that the two stop
agreeing.
-/

@[expose] public section

namespace PolyFunFrontierTest.QueryCount

open PFunctor Cslib Cslib.OracleComp

universe u v w

variable {Q : Type u} {spec : OracleSpec.{u, v} Q} {α : Type v}

/-- A handler as a handler of free programs. -/
abbrev toHandler {R : Type w} {target : OracleSpec.{w, v} R}
    (handler : (q : Q) → OracleComp target (spec q)) :
    Handler (FreeM (PFunctor.mk R target)) (PFunctor.mk Q spec) :=
  ⟨handler⟩

/-- `IsCostBounded.interpret_demand`, from `Handler.isChargeBound_liftM_demand`. -/
example {I J : Type*} [Fintype I] {R : Type w} {target : OracleSpec.{w, v} R}
    (sourceCost : I → Q → ℕ) (targetCost : J → R → ℕ) (demand : I → J → ℕ)
    {budget : I → ℕ} (handler : (q : Q) → OracleComp target (spec q))
    (step : ∀ q j, IsCostBounded (targetCost j) (handler q) (∑ i, sourceCost i q * demand i j))
    {p : OracleComp spec α} (bound : ∀ i, IsCostBounded (sourceCost i) p (budget i)) (j : J) :
    IsCostBounded (targetCost j) (OracleComp.interpret handler p) (∑ i, budget i * demand i j) := by
  have h := Handler.isChargeBound_liftM_demand (h := toHandler handler) (fun _ _ => Nat.zero_le _)
    (fun q => by
      rw [← forall_isCostBounded_iff_isChargeBound]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using step q)
    (forall_isCostBounded_iff_isChargeBound.1 bound)
  rw [← forall_isCostBounded_iff_isChargeBound] at h
  have hj := h j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  exact hj

/-- The statement above is cslib-frontier's `IsCostBounded.interpret_demand`. -/
example {I J : Type*} [Fintype I] {R : Type w} {target : OracleSpec.{w, v} R}
    (sourceCost : I → Q → ℕ) (targetCost : J → R → ℕ) (demand : I → J → ℕ)
    {budget : I → ℕ} (handler : (q : Q) → OracleComp target (spec q))
    (step : ∀ q j, IsCostBounded (targetCost j) (handler q) (∑ i, sourceCost i q * demand i j))
    {p : OracleComp spec α} (bound : ∀ i, IsCostBounded (sourceCost i) p (budget i)) (j : J) :
    IsCostBounded (targetCost j) (OracleComp.interpret handler p) (∑ i, budget i * demand i j) :=
  IsCostBounded.interpret_demand sourceCost targetCost demand handler step bound j

/-- `IsCostBounded.interpret_interpret_demand`, from `Handler.isChargeBound_liftM_demand_comp`. -/
example {I J K : Type*} [Fintype I] [Fintype J] {R T : Type*} {mid : OracleSpec.{_, v} R}
    {target : OracleSpec.{_, v} T} (sourceCost : I → Q → ℕ) (midCost : J → R → ℕ)
    (targetCost : K → T → ℕ) (d : I → J → ℕ) (e : J → K → ℕ)
    (f : (q : Q) → OracleComp mid (spec q)) (g : (r : R) → OracleComp target (mid r))
    (hf : ∀ q j, IsCostBounded (midCost j) (f q) (∑ i, sourceCost i q * d i j))
    (hg : ∀ r k, IsCostBounded (targetCost k) (g r) (∑ j, midCost j r * e j k))
    {budget : I → ℕ} {p : OracleComp spec α} (hp : ∀ i, IsCostBounded (sourceCost i) p (budget i))
    (k : K) : IsCostBounded (targetCost k) (OracleComp.interpret g (OracleComp.interpret f p))
      (∑ i, budget i * ∑ j, d i j * e j k) := by
  have h := Handler.isChargeBound_liftM_demand_comp (h₁ := toHandler f) (h₂ := toHandler g)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun q => by
      rw [← forall_isCostBounded_iff_isChargeBound]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hf q)
    (fun r => by
      rw [← forall_isCostBounded_iff_isChargeBound]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hg r)
    (forall_isCostBounded_iff_isChargeBound.1 hp)
  rw [Handler.liftM_comp, ← forall_isCostBounded_iff_isChargeBound] at h
  have hk := h k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hk ⊢
  exact hk

/-- The statement above is cslib-frontier's `IsCostBounded.interpret_interpret_demand`. -/
example {I J K : Type*} [Fintype I] [Fintype J] {R T : Type*} {mid : OracleSpec.{_, v} R}
    {target : OracleSpec.{_, v} T} (sourceCost : I → Q → ℕ) (midCost : J → R → ℕ)
    (targetCost : K → T → ℕ) (d : I → J → ℕ) (e : J → K → ℕ)
    (f : (q : Q) → OracleComp mid (spec q)) (g : (r : R) → OracleComp target (mid r))
    (hf : ∀ q j, IsCostBounded (midCost j) (f q) (∑ i, sourceCost i q * d i j))
    (hg : ∀ r k, IsCostBounded (targetCost k) (g r) (∑ j, midCost j r * e j k))
    {budget : I → ℕ} {p : OracleComp spec α} (hp : ∀ i, IsCostBounded (sourceCost i) p (budget i))
    (k : K) : IsCostBounded (targetCost k) (OracleComp.interpret g (OracleComp.interpret f p))
      (∑ i, budget i * ∑ j, d i j * e j k) :=
  IsCostBounded.interpret_interpret_demand sourceCost midCost targetCost d e f g hf hg hp k

end PolyFunFrontierTest.QueryCount

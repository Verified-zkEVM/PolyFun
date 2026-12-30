/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Languages.Probabilistic.QueryCount
-- frontier: CslibFrontier.Computability.Probabilistic.QueryBounds

public import CslibFrontier.Computability.Probabilistic.QueryBounds
public import PolyFun.PFunctor.Free.Cost.Support

/-!
# Query budgets are charge bounds

cslib-frontier's oracle programs `Cslib.OracleComp spec α` are the free programs
`(PFunctor.mk ι spec).FreeM α`, and its query budget `Cslib.OracleComp.IsCostBounded cost p n`
is PolyFun's natural-number charge bound `p.IsChargeBound cost n`
(`Cslib.OracleComp.isCostBounded_iff_isChargeBound`). Both say that the calls on every path cost
at most `n` in total. The budget subtracts each charge from what remains, which is the roll bound
that `PFunctor.FreeM.isChargeBound_iff_isRollBound_nat` relates to the charge bound, so the proof
is one induction on the program.

The other budgets of cslib-frontier are instances:

* a unit-cost budget `IsQueryBounded` is a total roll bound
  (`Cslib.OracleComp.isQueryBounded_iff_isTotalRollBound`);
* a family of budgets, one per resource, is one charge bound with vector charges
  (`Cslib.OracleComp.forall_isCostBounded_iff_isChargeBound`), the form that PolyFun's demand laws
  `PFunctor.Handler.isChargeBound_liftM_demand` and `_comp` take;
* `QueriesSatisfy p` says that every call is in `{q | p q}`
  (`Cslib.OracleComp.queriesSatisfy_iff_callsIn`).

An oracle PPT certificate therefore bounds the external calls of its program as a PolyFun charge
bound, with polynomially long requests
(`Cslib.Probability.IsOraclePPTOn.exists_isChargeBound_and_callsIn`).

## Main statements

* `Cslib.OracleComp.isCostBounded_iff_isChargeBound`: a query budget is a charge bound.
* `Cslib.OracleComp.forall_isCostBounded_iff_isChargeBound`: per-resource budgets are a vector
  charge bound.
* `Cslib.OracleComp.queriesSatisfy_iff_callsIn`: every call satisfies `p` exactly when the
  program calls only positions in `{q | p q}`.
* `Cslib.Probability.IsOraclePPTOn.exists_isChargeBound_and_callsIn`: an oracle PPT program makes
  polynomially many external calls, each with a polynomially long request.
-/

@[expose] public section

universe u v

namespace Cslib.OracleComp

open PFunctor PFunctor.FreeM

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- A query budget is the subtractive roll bound on what remains. -/
private theorem isCostBounded_iff_isRollBound {cost : ι → ℕ} {p : OracleComp spec α} {n : ℕ} :
    IsCostBounded cost p n ↔ p.IsRollBound n (fun q m => cost q ≤ m) (fun q m => m - cost q) := by
  induction p using FreeM.rec generalizing n with
  | pure a => exact iff_of_true (.pure a n) trivial
  | liftBind q cont ih =>
    rw [IsCostBounded.liftBind_iff, isRollBound_liftBind_iff]
    exact and_congr_right fun _ => forall_congr' fun a => ih a

/-- A query budget is a natural-number charge bound with nothing spent. -/
theorem isCostBounded_iff_isChargeBound {cost : ι → ℕ} {p : OracleComp spec α} {n : ℕ} :
    IsCostBounded cost p n ↔ p.IsChargeBound cost n := by
  rw [isCostBounded_iff_isRollBound, isChargeBound_iff_isRollBound_nat]

/-- A bound on the number of calls is a total roll bound. -/
theorem isQueryBounded_iff_isTotalRollBound {p : OracleComp spec α} {n : ℕ} :
    p.IsQueryBounded n ↔ p.IsTotalRollBound n := by
  rw [IsQueryBounded, isCostBounded_iff_isChargeBound, isChargeBound_one_iff_isTotalRollBound]

/-- A family of budgets, one for each resource `i`, is one charge bound with the vector of
charges `fun q i => cost i q`. -/
theorem forall_isCostBounded_iff_isChargeBound {I : Type*} {cost : I → ι → ℕ} {budget : I → ℕ}
    {p : OracleComp spec α} :
    (∀ i, IsCostBounded (cost i) p (budget i)) ↔ p.IsChargeBound (fun q i => cost i q) budget := by
  rw [isChargeBound_pi_iff]
  exact forall_congr' fun _ => isCostBounded_iff_isChargeBound

/-- Every call satisfies `p` exactly when the program calls only positions in `{q | p q}`. -/
theorem queriesSatisfy_iff_callsIn {p : ι → Prop} {x : OracleComp spec α} :
    QueriesSatisfy p x ↔ x.CallsIn {q | p q} := by
  classical
  rw [QueriesSatisfy, isCostBounded_iff_isChargeBound, callsIn_iff_isChargeBound]
  simp only [Set.mem_ofPred_eq]

end Cslib.OracleComp

namespace Cslib.Probability

open PFunctor

/-- **External calls of an oracle PPT program, as a charge bound.** A program with an oracle PPT
certificate makes polynomially many external calls on every path, counted by the charge that is
`1` on external queries and `0` on private samples, and each request it sends has polynomial
length. -/
theorem IsOraclePPTOn.exists_isChargeBound_and_callsIn {Operation α β : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} (h : IsOraclePPTOn input output program) :
    ∃ c d : ℕ, ∀ a,
      FreeM.IsChargeBound (program a) (Sum.elim (fun _ => 0) (fun _ => 1))
        (c * ((input a).length + 1) ^ d) ∧
      FreeM.CallsIn (program a) {q | Sum.elim (fun _ => True)
        (fun request : Operation × List Bool =>
          request.2.length ≤ c * ((input a).length + 1) ^ d) q} := by
  obtain ⟨c, d, h⟩ := h.query_bounds
  exact ⟨c, d, fun a => ⟨OracleComp.isCostBounded_iff_isChargeBound.1 (h a).1,
    OracleComp.queriesSatisfy_iff_callsIn.1 (h a).2⟩⟩

end Cslib.Probability

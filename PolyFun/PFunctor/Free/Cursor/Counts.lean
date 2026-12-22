/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor.Calls
public import PolyFun.PFunctor.Free.Path.Charge

/-!
# Counting the calls of a set of operations

The calls of a set `charged` of operations are counted in several places: in a trace
(`PFunctor.TraceList.occurrencesOf`, and `PFunctor.TraceList.occurrences` for one operation),
along a path (`PFunctor.FreeM.Path.charge`), as a bound on every run
(`PFunctor.FreeM.IsChargeBound`, and the subtractive `PFunctor.FreeM.IsRollBound` that the sums
over cursors take), and exactly (`PFunctor.FreeM.CallsExactly`). Each is the charge of one for each
call of `charged` and zero for any other call, read in a different place. This module proves the
equations between these readings.

## Main statements

* `PFunctor.TraceList.occurrencesOf_eq_charge`: the calls in a trace are its charge.
* `PFunctor.TraceList.occurrences_eq_occurrencesOf`: the calls of one operation are the calls of
  the set that holds only it.
* `PFunctor.FreeM.Cursor.atCall_eq_atCallOf`: the rule that stops before a call of one operation
  is the rule for that set.
* `PFunctor.FreeM.isChargeBound_ite_iff_isRollBound`: the charge bound is the subtractive roll
  bound that `PFunctor.FreeM.wpFold_add_sum_wpFoldCut` and the sums over cursors take.
* `PFunctor.FreeM.callsExactly_iff_forall_charge_eq`: a program makes exactly `n` calls when
  every path has charge `n`, over an interface whose every request has an answer.
* `PFunctor.FreeM.CallsExactly.isChargeBound`: an exact count is a bound.
-/

public section

universe uA uB v

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v}

namespace TraceList

variable (charged : P.A → Prop) [DecidablePred charged]

/-- The calls of `charged` in a trace are its charge at one for each call of `charged`. -/
theorem occurrencesOf_eq_charge (events : TraceList P) :
    occurrencesOf charged events =
      charge (fun event : P.Idx => if charged event.1 then 1 else 0) events := by
  change (FreeMonoid.toList events).countP _ = ((FreeMonoid.toList events).map _).sum
  induction FreeMonoid.toList events with
  | nil => rfl
  | cons event tail ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih, add_comm]
    by_cases h : charged event.1 <;> simp [h]

/-- The calls of one operation are the calls of the set that holds only it. -/
theorem occurrences_eq_occurrencesOf [DecidableEq P.A] (target : P.A) (events : TraceList P) :
    occurrences target events = occurrencesOf (· = target) events :=
  rfl

end TraceList

namespace FreeM

/-- The rule that stops before call `n` of one operation is the rule for the set that holds only
it. -/
theorem Cursor.atCall_eq_atCallOf [DecidableEq P.A] (target : P.A) (n : ℕ) {x : FreeM P α} :
    Cursor.atCall target n (program := x) = Cursor.atCallOf (· = target) n := by
  funext cursor
  rw [Cursor.atCall, Cursor.atCallOf, TraceList.occurrences_eq_occurrencesOf, Bool.decide_and]
  cases head? cursor.residual <;> simp

variable (charged : P.A → Prop) [DecidablePred charged]

/-- **The charge bound at one per call is the subtractive roll bound.** A program has charge at
most `n` at one per call of `charged` exactly when it has a roll bound from budget `n` that
allows a call of `charged` only with budget left and takes one from it. -/
theorem isChargeBound_ite_iff_isRollBound (x : FreeM P α) (n : ℕ) :
    IsChargeBound x (fun a => if charged a then 1 else 0) n ↔
      IsRollBound x n (fun a budget => ¬ charged a ∨ 0 < budget)
        (fun a budget => if charged a then budget - 1 else budget) := by
  rw [isChargeBound_iff_isRollBound_nat]
  refine isRollBound_congr (fun a b => ?_) (fun a b => ?_)
  · by_cases h : charged a <;> simp [h, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  · by_cases h : charged a <;> simp [h]

variable {charged}

/-- Every path of a program that makes exactly `n` calls of `charged` has `n` of them. -/
theorem CallsExactly.charge_eq {x : FreeM P α} {n : ℕ} (h : CallsExactly charged x n)
    (path : Path x) : Path.charge (fun a => if charged a then 1 else 0) x path = n := by
  induction h with
  | pure x => rfl
  | charged hc _ ih =>
    obtain ⟨b, tail⟩ := path
    rw [Path.charge_liftBind, ite_eq_left hc, ih b tail, add_comm]
  | other hc _ ih =>
    obtain ⟨b, tail⟩ := path
    rw [Path.charge_liftBind, ite_eq_right hc, ih b tail, zero_add]

/-- **An exact count is the charge of every path.** Over an interface whose every request has an
answer, a program makes exactly `n` calls of `charged` when every path has `n` of them. -/
theorem callsExactly_iff_forall_charge_eq [∀ a, Nonempty (P.B a)] {x : FreeM P α} {n : ℕ} :
    CallsExactly charged x n ↔
      ∀ path : Path x, Path.charge (fun a => if charged a then 1 else 0) x path = n := by
  refine ⟨fun h => h.charge_eq, fun h => ?_⟩
  induction x using FreeM.rec generalizing n with
  | pure r =>
    obtain rfl : 0 = n := h PUnit.unit
    exact .pure r
  | liftBind a next ih =>
    obtain ⟨b₀⟩ := (inferInstance : Nonempty (P.B a))
    obtain ⟨tail₀⟩ := (programProgress_of_nonempty (next b₀)).nonempty_path
    have h₀ := h ⟨b₀, tail₀⟩
    rw [Path.charge_liftBind] at h₀
    by_cases hc : charged a
    · rw [ite_eq_left hc] at h₀
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine .charged hc fun b => ih b fun tail => ?_
      have hb := h ⟨b, tail⟩
      rw [Path.charge_liftBind, ite_eq_left hc] at hb
      omega
    · refine .other hc fun b => ih b fun tail => ?_
      have hb := h ⟨b, tail⟩
      rw [Path.charge_liftBind, ite_eq_right hc, zero_add] at hb
      exact hb

/-- An exact count of the calls of `charged` is a roll bound with that budget. -/
theorem CallsExactly.isRollBound {x : FreeM P α} {n : ℕ} (h : CallsExactly charged x n) :
    IsRollBound x n (fun a budget => ¬ charged a ∨ 0 < budget)
      (fun a budget => if charged a then budget - 1 else budget) := by
  induction h with
  | pure x => trivial
  | charged hc _ ih =>
    refine (isRollBound_liftBind_iff _ _ _ _ _).2 ⟨Or.inr (Nat.succ_pos _), fun b => ?_⟩
    rw [ite_eq_left hc, Nat.add_sub_cancel]
    exact ih b
  | other hc _ ih =>
    refine (isRollBound_liftBind_iff _ _ _ _ _).2 ⟨Or.inl hc, fun b => ?_⟩
    rw [ite_eq_right hc]
    exact ih b

/-- An exact count of the calls of `charged` is a charge bound at one per call. -/
theorem CallsExactly.isChargeBound {x : FreeM P α} {n : ℕ} (h : CallsExactly charged x n) :
    IsChargeBound x (fun a => if charged a then 1 else 0) n :=
  (isChargeBound_ite_iff_isRollBound charged x n).2 h.isRollBound

end FreeM

end PFunctor

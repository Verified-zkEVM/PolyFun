/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Value
public import PolyFun.PFunctor.Resumption.Truncate

/-!
# Charges on resumptions

A resumption may never return, so its charge bound is a safety property: every finite truncation
stays within budget (`IsChargeBound`). A run that never returns is within budget when all of its
finite prefixes are. The worst-case cost is the supremum of the costs of the truncations (`cost`),
and a budget bounds it when addition distributes over suprema (`isChargeBound_iff_cost_le`).

Both readings reduce to `FreeM` by truncation, so the `FreeM` laws apply to them. On the
embedding of a free program they agree with the `FreeM` bound (`isChargeBound_toResumption_iff`),
and they unfold one call at a time (`isChargeBound_query_iff`).

## Main definitions

* `PFunctor.Resumption.IsChargeBound`: every finite truncation stays within budget.
* `PFunctor.Resumption.cost`: the supremum of the worst-case costs of the truncations.

## Main statements

* `PFunctor.Resumption.isChargeBound_query_iff`: a query is within budget when its charge fits
  and every continuation is within budget from the larger amount spent.
* `PFunctor.Resumption.isChargeBound_toResumption_iff`: on a free program the bound is the
  `FreeM` charge bound.
* `PFunctor.Resumption.isChargeBound_iff_cost_le`: the budget form and the value form agree.
-/

@[expose] public section

universe uA uB uβ w

namespace PFunctor.Resumption

variable {p : PFunctor.{uA, uB}} {β : Type uβ} {ω : Type w}

/-- Every finite truncation of `r` stays within budget `B` under the charge `c`, with `spent`
already spent. A call is charged when it is made, including a call whose answer type is empty,
as in `FreeM.IsChargeBound`. -/
def IsChargeBound [Add ω] [LE ω] [Zero ω] (r : Resumption p β) (c : p.A → ω) (B : ω)
    (spent : ω := 0) : Prop :=
  ∀ k, (truncate k r).IsChargeBound c B spent

/-- The worst-case cost of `r`: the supremum of the costs of its finite truncations. -/
noncomputable def cost [Add ω] [Zero ω] [CompleteLattice ω] (c : p.A → ω)
    (r : Resumption p β) : ω :=
  ⨆ k, FreeM.cost c (truncate k r)

section Bound

variable [Add ω] [Zero ω] [Preorder ω] {c : p.A → ω} {B s : ω}

/-- A resumption that returns at once is within budget when the amount spent is. -/
@[simp]
theorem isChargeBound_pure_iff (result : β) :
    (Resumption.pure (p := p) result).IsChargeBound c B s ↔ s ≤ B := by
  simp [IsChargeBound]

/-- A query at `a` is within budget `B` from `s` when `s + c a ≤ B` and every continuation is
within `B` from `s + c a`. -/
theorem isChargeBound_query_iff [CanonicallyOrderedAdd ω] (a : p.A)
    (next : p.B a → Resumption p β) :
    (query a next).IsChargeBound c B s ↔
      s + c a ≤ B ∧ ∀ b, (next b).IsChargeBound c B (s + c a) := by
  constructor
  · intro h
    have h₁ := h 1
    rw [truncate_query_succ] at h₁
    exact ⟨h₁.1, fun b k => by
      have := h (k + 1)
      rw [truncate_query_succ] at this
      exact this.2 b⟩
  · rintro ⟨ha, hn⟩ (_ | k)
    · rw [truncate_query_zero]
      exact le_self_add.trans ha
    · rw [truncate_query_succ]
      exact ⟨ha, fun b => hn b k⟩

/-- On the embedding of a free program, the safety reading is the `FreeM` charge bound. -/
theorem isChargeBound_toResumption_iff [CanonicallyOrderedAdd ω] (x : FreeM p β) :
    (FreeM.toResumption x).IsChargeBound c B s ↔ x.IsChargeBound c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact isChargeBound_pure_iff a
  | liftBind a r ih =>
    rw [FreeM.toResumption_liftBind, isChargeBound_query_iff, FreeM.isChargeBound_liftBind_iff]
    exact and_congr_right fun _ => forall_congr' fun b => ih b

/-- A resumption within budget has not overspent before its first call. -/
theorem IsChargeBound.spent_le {r : Resumption p β} (h : r.IsChargeBound c B s) : s ≤ B := by
  have h₀ := h 0
  rw [truncate_zero] at h₀
  split at h₀ <;> exact h₀

/-- A larger budget keeps a resumption within budget. -/
theorem IsChargeBound.mono {r : Resumption p β} {B' : ω} (h : r.IsChargeBound c B s)
    (hB : B ≤ B') : r.IsChargeBound c B' s :=
  fun k => (h k).mono hB

end Bound

/-- The safety reading is the value bound, where addition distributes over nonempty suprema. -/
theorem isChargeBound_iff_cost_le [AddMonoid ω] [CompleteLattice ω] [AddLeftMono ω]
    [AddRightMono ω] [CanonicallyOrderedAdd ω] [AddSupDistrib ω] {c : p.A → ω} {B : ω}
    {r : Resumption p β} :
    r.IsChargeBound c B ↔ cost c r ≤ B := by
  simp only [IsChargeBound, cost, iSup_le_iff, FreeM.isChargeBound_iff_cost_le]

end PFunctor.Resumption

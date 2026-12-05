/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Value

/-!
# Charges restricted to reachable results and to the calls made

This file sharpens the laws of the charge bound `PFunctor.FreeM.IsChargeBound`
(`PolyFun/PFunctor/Free/Cost.lean`) and the worst-case cost `PFunctor.FreeM.costWith`
(`PolyFun/PFunctor/Free/Cost/Value.lean`) in two ways: by the results a program can return, and
by the positions it calls.

Sequencing laws need the continuation only where `x` can return.
`IsChargeBound.bind_of_le_support` and `IsChargeBound.bind_support` take the continuation bound on
the support `support x`, and `costWith_le_cost_add_support` / `cost_bind_le_support` restrict the
worst-case cost of the continuation the same way. Conversely, a bound on `x >>= f` bounds the
continuation at every result `x` can return (`IsChargeBound.of_bind_right_of_mem_support`). Along
allowed answers, a bound on `x >>= f` bounds `x` (`IsChargeBoundUnder.of_bind_left`) and the
continuation at every result `x` can return along those answers
(`IsChargeBoundUnder.of_bind_right_of_mem_reachableUnder`).

`PFunctor.FreeM.CallsIn x S` says that every call of `x` is at a position in `S`, and
`PFunctor.FreeM.MayCall x a` says that a call at `a` occurs somewhere in the tree of `x`. Under
`x.CallsIn S`, charges and handlers matter only on `S`:

* `IsChargeBound.congr_charge` and `costWith_congr_charge`: charges agreeing on `S` give the same
  bound and cost;
* `liftM_congr_of_callsIn`: handlers agreeing on `S` give the same run;
* `IsChargeBound.liftM_of_callsIn`: free-handler transfer with step certificates only on `S`.

`callsIn_iff_isChargeBound` reads `CallsIn` as the zero budget for the indicator of the excluded
positions.

## Main statements

- `PFunctor.FreeM.IsChargeBound.bind_support`: budgets add under bind when the continuation is
  bounded only at the results `x` can return.
- `PFunctor.FreeM.IsChargeBound.of_bind_right_of_mem_support`: with a canonical order, a
  bound on a bind also bounds the continuation at every reachable result, from the same
  starting spend.
- `PFunctor.FreeM.IsChargeBoundUnder.of_bind_left`,
  `PFunctor.FreeM.IsChargeBoundUnder.of_bind_right_of_mem_reachableUnder`: along allowed answers,
  a bound on a bind bounds its first part, and its continuation at every result reachable along
  those answers.
- `PFunctor.FreeM.IsChargeBound.liftM_of_callsIn`: free-handler transfer that needs the step
  bounds only at the positions the program calls.
-/

@[expose] public section

universe uA uB uA₂ uB₂ v v' w

namespace PFunctor.FreeM

open MonadAttach (support)

variable {P : PFunctor.{uA, uB}} {α : Type v} {ω : Type w}

/-! ## Restricted sequencing -/

section Bound

variable [Add ω] [Zero ω] [Preorder ω] {c : P.A → ω} {B L s : ω}

/-- **Sequencing on reachable results.** If `x` stays within `L ≤ B` and the continuation at
every result `x` can return stays within `B` from any amount at most `L`, then `x >>= f` stays
within `B`. -/
theorem IsChargeBound.bind_of_le_support {β : Type v'} {x : FreeM P α} {f : α → FreeM P β}
    (hx : IsChargeBound x c L s) (hL : L ≤ B)
    (hf : ∀ a ∈ support x, ∀ s', s' ≤ L → IsChargeBound (f a) c B s') :
    IsChargeBound (FreeM.bind x f) c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hf a (FreeM.CanReturn.pure a) s hx
  | liftBind a r ih =>
    exact ⟨hx.1.trans hL, fun b =>
      ih b (hx.2 b) fun a' ha' => hf a' (FreeM.CanReturn.liftBind b ha')⟩

/-- **Sequencing at an invariant.** If `x` stays within `L ≤ B`, every result of `x` satisfies
`I`, and the continuation at every result satisfying `I` stays within `B` from any amount at most
`L`, then `x >>= f` stays within `B`. Reachable results are the case `I := (· ∈ support x)`
(`IsChargeBound.bind_of_le_support`). -/
theorem IsChargeBound.bind_of_le_of_wpFold {β : Type v'} {x : FreeM P α} {f : α → FreeM P β}
    {I : α → Prop} (hx : IsChargeBound x c L s) (hI : wpFold (OpSpec.demonic P) x I) (hL : L ≤ B)
    (hf : ∀ a, I a → ∀ s', s' ≤ L → IsChargeBound (f a) c B s') :
    IsChargeBound (FreeM.bind x f) c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hf a hI s hx
  | liftBind a r ih => exact ⟨hx.1.trans hL, fun b => ih b (hx.2 b) (hI b)⟩

end Bound

section CanonicalBound

variable [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω] [CanonicallyOrderedAdd ω]
  {c : P.A → ω} {s : ω}

/-- **Budgets add under sequencing at an invariant.** -/
theorem IsChargeBound.bind_of_wpFold {β : Type v'} {x : FreeM P α} {f : α → FreeM P β}
    {I : α → Prop} {B₁ B₂ : ω}
    (hx : IsChargeBound x c B₁ s) (hI : wpFold (OpSpec.demonic P) x I)
    (hf : ∀ a, I a → IsChargeBound (f a) c B₂) :
    IsChargeBound (FreeM.bind x f) c (B₁ + B₂) s := by
  refine hx.bind_of_le_of_wpFold hI le_self_add fun a ha s' hs' => ?_
  have := (hf a ha).add_left s'
  rw [add_zero] at this
  exact this.mono (by gcongr)

/-- **Budgets add under sequencing on reachable results.** -/
theorem IsChargeBound.bind_support {β : Type v'}
    {x : FreeM P α} {f : α → FreeM P β} {B₁ B₂ : ω} (hx : IsChargeBound x c B₁ s)
    (hf : ∀ a ∈ support x, IsChargeBound (f a) c B₂) :
    IsChargeBound (FreeM.bind x f) c (B₁ + B₂) s := by
  refine hx.bind_of_le_support le_self_add fun a ha s' hs' => ?_
  have := (hf a ha).add_left s'
  rw [add_zero] at this
  exact this.mono (by gcongr)

end CanonicalBound

section Split

variable [AddMonoid ω] [Preorder ω] [AddRightMono ω] [CanonicallyOrderedAdd ω] {c : P.A → ω}
  {s : ω}

/-- **A bound on a sequence bounds its continuation** at every result that the first part can
return, from the amount spent before the sequence. -/
theorem IsChargeBound.of_bind_right_of_mem_support {β : Type v'} {x : FreeM P α}
    {f : α → FreeM P β} {B : ω} (h : IsChargeBound (FreeM.bind x f) c B s) {a : α}
    (ha : a ∈ support x) : IsChargeBound (f a) c B s := by
  induction x using FreeM.rec generalizing s with
  | pure y =>
    obtain rfl := canReturn_pure_iff.1 ha
    exact h
  | liftBind o r ih =>
    obtain ⟨b, hb⟩ := mem_support_liftBind.1 ha
    exact (ih b (h.2 b) hb).mono_spent le_self_add

end Split

section SplitUnder

variable [Add ω] [Zero ω] [Preorder ω] [CanonicallyOrderedAdd ω] {c : P.A → ω}
  {allows : (a : P.A) → P.B a → Prop} {B s : ω}

/-- **A bound along allowed answers on a sequence bounds its first part.** -/
theorem IsChargeBoundUnder.of_bind_left {β : Type v'} {x : FreeM P α} {f : α → FreeM P β}
    (h : IsChargeBoundUnder (FreeM.bind x f) c allows B s) : IsChargeBoundUnder x c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact ((isChargeBoundUnder_iff_isRollBoundUnder (f a)).1 h).1
  | liftBind a r ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩

/-- **A bound along allowed answers on a sequence bounds its continuation** at every result that
the first part can return along those answers, from the amount spent before the sequence. -/
theorem IsChargeBoundUnder.of_bind_right_of_mem_reachableUnder [AddRightMono ω] {β : Type v'}
    {x : FreeM P α} {f : α → FreeM P β} (h : IsChargeBoundUnder (FreeM.bind x f) c allows B s)
    {a : α} (ha : a ∈ x.reachableUnder allows) : IsChargeBoundUnder (f a) c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure y =>
    obtain rfl : a = y := (reachableUnder_pure allows y).subset ha
    exact h
  | liftBind o r ih =>
    rw [reachableUnder_liftBind] at ha
    obtain ⟨b, hb, ha⟩ := Set.mem_iUnion₂.1 ha
    exact (ih b (h.2 b hb) ha).mono_spent le_self_add

end SplitUnder

section Cost

variable [AddMonoid ω] [CompleteLattice ω] [AddLeftMono ω] [AddRightMono ω] {c : P.A → ω}

/-- The leaf costs split off over reachable results only. -/
theorem costWith_le_cost_add_support (x : FreeM P α) (k : α → ω) :
    costWith c x k ≤ cost c x + ⨆ a ∈ support x, k a := by
  induction x using FreeM.rec with
  | pure a =>
    exact (le_iSup₂ (f := fun a' (_ : a' ∈ support (FreeM.pure a : FreeM P α)) => k a') a
      (FreeM.CanReturn.pure a)).trans (le_of_eq (zero_add _).symm)
  | liftBind a r ih =>
    rw [costWith_liftBind, cost_liftBind, add_assoc]
    refine add_le_add le_rfl (iSup_le fun b => (ih b).trans (add_le_add
      (le_iSup (fun b => cost c (r b)) b) (iSup₂_le fun a' ha' => ?_)))
    exact le_iSup₂ (f := fun a' (_ : a' ∈ support (FreeM.liftBind a r)) => k a') a'
      (FreeM.CanReturn.liftBind b ha')

/-- The cost of a sequence is at most the cost of the first part plus the worst continuation at a
reachable result. -/
theorem cost_bind_le_support {β : Type v'} (x : FreeM P α) (f : α → FreeM P β) :
    cost c (FreeM.bind x f) ≤ cost c x + ⨆ a ∈ support x, cost c (f a) := by
  rw [cost_bind]
  exact costWith_le_cost_add_support x _

end Cost

/-! ## Provenance -/

/-- Every call of `x` is at a position in `S`. -/
def CallsIn (x : FreeM P α) (S : Set P.A) : Prop :=
  IsRollBound x () (fun a _ => a ∈ S) (fun _ _ => ())

variable {S : Set P.A}

@[simp]
theorem callsIn_pure (a : α) : CallsIn (pure a : FreeM P α) S :=
  trivial

theorem callsIn_liftBind_iff (a : P.A) (r : P.B a → FreeM P α) :
    CallsIn (FreeM.liftBind a r) S ↔ a ∈ S ∧ ∀ b, CallsIn (r b) S :=
  Iff.rfl

/-- `CallsIn` is the zero budget for the indicator of the positions outside `S`. -/
theorem callsIn_iff_isChargeBound [DecidablePred (· ∈ S)] (x : FreeM P α) :
    CallsIn x S ↔ x.IsChargeBound (fun a => if a ∈ S then 0 else 1) (0 : ℕ) := by
  induction x using FreeM.rec with
  | pure a => exact iff_of_true trivial le_rfl
  | liftBind a r ih =>
    rw [callsIn_liftBind_iff, isChargeBound_liftBind_iff]
    by_cases ha : a ∈ S <;> simp [ha, ih]

/-- `x.MayCall a`: a call at `a` occurs in the tree of `x`, on any branch. -/
def MayCall : FreeM P α → P.A → Prop
  | .pure _, _ => False
  | .liftBind a' r, a => a = a' ∨ ∃ b, MayCall (r b) a

@[simp]
theorem mayCall_pure (x : α) (a : P.A) : MayCall (pure x : FreeM P α) a ↔ False :=
  Iff.rfl

theorem mayCall_liftBind_iff (a' : P.A) (r : P.B a' → FreeM P α) (a : P.A) :
    MayCall (FreeM.liftBind a' r) a ↔ a = a' ∨ ∃ b, MayCall (r b) a :=
  Iff.rfl

/-- A program calls only in `S` exactly when every call occurring in its tree lies in `S`. -/
theorem callsIn_iff_forall_mayCall (x : FreeM P α) :
    CallsIn x S ↔ ∀ a, x.MayCall a → a ∈ S := by
  induction x using FreeM.rec with
  | pure v => exact iff_of_true trivial fun _ h => h.elim
  | liftBind a' r ih =>
    rw [callsIn_liftBind_iff]
    simp only [mayCall_liftBind_iff, ih]
    constructor
    · rintro ⟨ha, hr⟩ a (rfl | ⟨b, hb⟩)
      exacts [ha, hr b a hb]
    · intro h
      exact ⟨h a' (Or.inl rfl), fun b a hb => h a (Or.inr ⟨b, hb⟩)⟩

/-- Every program calls only at positions of the whole interface. -/
@[simp]
theorem callsIn_univ (x : FreeM P α) : CallsIn x Set.univ :=
  (callsIn_iff_forall_mayCall x).2 fun _ _ => Set.mem_univ _

/-- A program calls only in the set of calls occurring in it; it is the least such set
(`callsIn_iff_forall_mayCall`). -/
theorem callsIn_setOf_mayCall (x : FreeM P α) : CallsIn x {a | x.MayCall a} :=
  (callsIn_iff_forall_mayCall x).2 fun _ h => h

/-- Charges agreeing on the positions a program calls give the same bound. -/
theorem IsChargeBound.congr_charge [Add ω] [LE ω] [Zero ω] {c c' : P.A → ω} {B s : ω}
    {x : FreeM P α} (hS : x.CallsIn S) (hc : ∀ a ∈ S, c a = c' a) :
    x.IsChargeBound c B s ↔ x.IsChargeBound c' B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Iff.rfl
  | liftBind a r ih =>
    rw [isChargeBound_liftBind_iff, isChargeBound_liftBind_iff, hc a hS.1]
    exact and_congr_right fun _ => forall_congr' fun b => ih b (hS.2 b)

/-- Charges agreeing on the positions a program calls give the same cost. -/
theorem costWith_congr_charge [Add ω] [CompleteLattice ω] {c c' : P.A → ω}
    {x : FreeM P α} (hS : x.CallsIn S) (hc : ∀ a ∈ S, c a = c' a) (k : α → ω) :
    costWith c x k = costWith c' x k := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rw [costWith_liftBind, costWith_liftBind, hc a hS.1]
    exact congrArg (c' a + ·) (iSup_congr fun b => ih b (hS.2 b))

/-- Handlers agreeing on the positions a program calls run it the same way. -/
theorem liftM_congr_of_callsIn {m : Type uB → Type v'} [Monad m] {α : Type uB}
    {h h' : (a : P.A) → m (P.B a)} {x : FreeM P α} (hS : x.CallsIn S) (hh : ∀ a ∈ S, h a = h' a) :
    x.liftM h = x.liftM h' := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    change (h a >>= fun b => (r b).liftM h) = h' a >>= fun b => (r b).liftM h'
    rw [hh a hS.1]
    exact bind_congr fun b => ih b (hS.2 b)

/-- **Free-handler transfer on the positions called.** Step certificates are needed only on
`S`. -/
theorem IsChargeBound.liftM_of_callsIn [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {Q : PFunctor.{uA₂, uB₂}} {α : Type uB} (h : (a : P.A) → FreeM Q (P.B a)) {c : P.A → ω}
    {d : Q.A → ω} {B s : ω} (hstep : ∀ a ∈ S, IsChargeBound (h a) d (c a)) {x : FreeM P α}
    (hS : x.CallsIn S) (hx : x.IsChargeBound c B s) : (x.liftM h).IsChargeBound d B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hx
  | liftBind a r ih =>
    change IsChargeBound (FreeM.bind (h a) fun b => (r b).liftM h) d B s
    have hh := (hstep a hS.1).add_left s
    rw [add_zero] at hh
    exact hh.bind_of_le hx.1 fun b s' hs' => (ih b (hS.2 b) (hx.2 b)).mono_spent hs'

end PFunctor.FreeM

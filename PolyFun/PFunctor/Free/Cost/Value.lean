/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Bas Spitters
-/

module

public import PolyFun.PFunctor.Free.Cost
public import ToCslib.Order.AddSupDistrib

/-!
# Worst-case cost of free programs

`PFunctor.FreeM.cost c x` is the worst-case cost of `x : FreeM P α` under a charge `c : P.A → ω`:
the fold of `PFunctor.OpSpec.charge c`, which reads a call at `a` as `c a` followed by its worst
continuation, with zero leaves. It lives in a complete lattice such as `ℕ∞` or `ι → ℕ∞`.
`costWith c x k` charges each leaf `a` the extra amount `k a`, which makes sequencing exact:
`cost c (x >>= f)` is `costWith c x fun a => cost c (f a)` (`cost_bind`).

The value form is the computational one: its equations reduce the cost of a concrete `do` program
to arithmetic by `simp` (see `cost_bound`). It relates to the budget `IsChargeBound` in canonically
ordered monoids: `isChargeBound_of_cost_le` holds in general, and `cost_le_of_isChargeBound` needs
addition to distribute over nonempty suprema (`AddSupDistrib`, which holds in `ℕ∞` and pointwise,
from `ToCslib.Order.AddSupDistrib`, and in `ℝ≥0∞` from `ToCslib.Data.ENNReal.AddSupDistrib`).
`isChargeBound_iff_cost_natCast_le` reads a natural-number budget as a bound on the cost in `ℕ∞`,
and `isChargeBoundUnder_iff_costUnder_natCast_le` does the same along allowed answers.
A natural-number charge `χ` enters through its cast, `cost (fun a => (χ a : ℕ∞)) x`.

With monotone addition, the relabelled program costs at most the source program with prices
pulled back along the lens (`cost_mapLens_le`). Equality holds when every source answer is the
image of a target answer (`cost_mapLens_of_surjective`). Over restricted answers the relabelled
program costs exactly the source program with the charge pulled back and, at each source call, the
answers that come from an allowed target answer (`costUnder_mapLens`). At every result a program
can return along allowed answers, a continuation costs at most the sequence
(`wpFold_demonicUnder_costUnder_le_bind`).
Charging each call its implementation's worst-case cost bounds the cost of the interpreted
program (`handlerCost`, `cost_liftM_le`). `PolyFun/PFunctor/Free/WP/Cost.lean` proves cost
invariance under the relational lift of a code (`PFunctor.FreeRel.cost_eq`).

## Main definitions

- `PFunctor.OpSpec.charge`: the fold step that adds the call's price to the supremum of the
  continuation costs.
- `PFunctor.FreeM.costWith`: the worst-case cost with an additional charge at each leaf.
- `PFunctor.FreeM.cost`: the worst-case cost with zero at each leaf.
- `PFunctor.FreeM.costUnder`: the worst-case cost with the supremum restricted to the allowed
  answers. The fold still charges the call if there are no allowed answers.
- `PFunctor.FreeM.handlerCost`: the worst-case cost of a handler's implementation of one call.

## Main statements

- `PFunctor.FreeM.cost_bind`: the cost of a bind is the cost of the first program with the cost
  of the continuation charged at each leaf.
- `PFunctor.FreeM.cost_le_of_isChargeBound`: if a program satisfies the charge bound, its
  starting spend plus its worst-case cost stays within budget, provided addition distributes
  over nonempty suprema.
- `PFunctor.FreeM.isChargeBound_of_cost_le`: a bound on starting spend plus worst-case cost
  implies the structural charge bound.
- `PFunctor.FreeM.isChargeBound_iff_cost_natCast_le`: a natural-number charge bound is
  equivalent to the cost with charges cast to `ℕ∞` being at most the budget.
- `PFunctor.FreeM.isChargeBoundUnder_iff_costUnder_natCast_le`: the same along allowed answers,
  with the restricted cost.
- `PFunctor.FreeM.costWith_liftM_le`: charging each source call its implementation's
  worst-case cost bounds the cost of the interpreted program, with the same leaf charges.
-/

@[expose] public section

universe uA uB uA₂ uB₂ v v' w w'

namespace PFunctor

namespace OpSpec

variable {P : PFunctor.{uA, uB}}

/-- The worst-case charge reading: a call at `a` costs `c a`, followed by the worst
continuation. -/
noncomputable def charge {R : Type w} [CompleteLattice R] [Add R] (c : P.A → R) : OpSpec P R :=
  fun a k => c a + ⨆ b, k b

@[simp]
theorem charge_apply {R : Type w} [CompleteLattice R] [Add R] (c : P.A → R) (a : P.A)
    (k : P.B a → R) :
    charge c a k = c a + ⨆ b, k b :=
  rfl

/-- The charge reading is monotone whenever addition is. -/
theorem charge_mono {R : Type w} [CompleteLattice R] [Add R] [AddLeftMono R] (c : P.A → R) :
    (charge c).Monotone := by
  intro a k k' hk
  change c a + ⨆ b, k b ≤ c a + ⨆ b, k' b
  gcongr with b
  exact hk b

/-- The worst-case charge reading over the allowed answers: a call at `a` costs `c a`, followed
by the worst continuation at an answer `b` with `allows a b`. With every answer allowed it is
`charge` (`chargeUnder_true`). -/
noncomputable def chargeUnder {R : Type w} [CompleteLattice R] [Add R] (c : P.A → R)
    (allows : (a : P.A) → P.B a → Prop) : OpSpec P R :=
  fun a k => c a + ⨆ b, ⨆ (_ : allows a b), k b

@[simp]
theorem chargeUnder_apply {R : Type w} [CompleteLattice R] [Add R] (c : P.A → R)
    (allows : (a : P.A) → P.B a → Prop) (a : P.A) (k : P.B a → R) :
    chargeUnder c allows a k = c a + ⨆ b, ⨆ (_ : allows a b), k b :=
  rfl

theorem chargeUnder_true {R : Type w} [CompleteLattice R] [Add R] (c : P.A → R) :
    chargeUnder c (fun (_ : P.A) _ => True) = charge c := by
  funext a k
  simp [chargeUnder, charge]

end OpSpec

namespace FreeM

variable {P : PFunctor.{uA, uB}} {α β : Type v} {ω : Type w}

/-! ## Worst-case cost -/

section Cost

variable [Add ω] [CompleteLattice ω] {c c' : P.A → ω}

/-- The worst-case cost of `x` when each leaf `a` costs `k a` in addition to the calls on the way
to it: the fold of `OpSpec.charge c`. -/
noncomputable def costWith (c : P.A → ω) (x : FreeM P α) (k : α → ω) : ω :=
  wpFold (OpSpec.charge c) x k

/-- The worst-case cost of `x`: the largest total charge of the calls along a branch, where a
call at `a` costs `c a`. A call with no answers contributes `c a + ⊥`, which is `c a` in a
canonically ordered type such as `ℕ∞`. -/
noncomputable def cost [Zero ω] (c : P.A → ω) (x : FreeM P α) : ω :=
  costWith c x fun _ => 0

theorem costWith_eq_wpFold (c : P.A → ω) (x : FreeM P α) (k : α → ω) :
    costWith c x k = wpFold (OpSpec.charge c) x k :=
  rfl

theorem cost_eq_costWith [Zero ω] (c : P.A → ω) (x : FreeM P α) :
    cost c x = costWith c x fun _ => 0 :=
  rfl

theorem cost_eq_wpFold [Zero ω] (c : P.A → ω) (x : FreeM P α) :
    cost c x = wpFold (OpSpec.charge c) x fun _ => 0 :=
  rfl

@[simp, freeM_unfold]
theorem costWith_pure (a : α) (k : α → ω) : costWith c (pure a : FreeM P α) k = k a :=
  rfl

@[simp, freeM_unfold]
theorem costWith_freeM_pure (a : α) (k : α → ω) : costWith c (FreeM.pure a : FreeM P α) k = k a :=
  rfl

@[freeM_unfold]
theorem costWith_liftBind (a : P.A) (r : P.B a → FreeM P α) (k : α → ω) :
    costWith c (FreeM.liftBind a r) k = c a + ⨆ b, costWith c (r b) k :=
  rfl

@[simp]
theorem costWith_lift (a : P.A) (k : P.B a → ω) :
    costWith (α := no_index (P.B a)) c (FreeM.lift a) k = c a + ⨆ b, k b :=
  rfl

@[simp]
theorem costWith_liftObj (x : P.Obj α) (k : α → ω) :
    costWith c (FreeM.liftObj x) k = c x.1 + ⨆ b, k (x.2 b) :=
  rfl

@[simp]
theorem costWith_bind {γ : Type v'} (x : FreeM P α) (f : α → FreeM P γ) (k : γ → ω) :
    costWith c (FreeM.bind x f) k = costWith c x fun a => costWith c (f a) k :=
  wpFold_bind' _ x f k

@[simp]
theorem costWith_bind' (x : FreeM P α) (f : α → FreeM P β) (k : β → ω) :
    costWith c (x >>= f) k = costWith c x fun a => costWith c (f a) k :=
  wpFold_bind' _ x f k

@[simp]
theorem costWith_map {γ : Type v'} (f : α → γ) (x : FreeM P α) (k : γ → ω) :
    costWith c (FreeM.map f x) k = costWith c x (k ∘ f) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih => exact congrArg (c a + ·) (iSup_congr ih)

@[simp]
theorem costWith_map' (f : α → β) (x : FreeM P α) (k : β → ω) :
    costWith c (f <$> x) k = costWith c x (k ∘ f) :=
  costWith_map f x k

@[simp]
theorem costWith_seq (g : FreeM P (α → β)) (x : FreeM P α) (k : β → ω) :
    costWith c (g <*> x) k = costWith c g fun f => costWith c x (k ∘ f) := by
  rw [seq_eq_bind_map, costWith_bind']
  simp only [costWith_map']

@[simp]
theorem costWith_seqLeft (x : FreeM P α) (y : FreeM P β) (k : α → ω) :
    costWith c (x <* y) k = costWith c x fun a => costWith c y fun _ => k a := by
  simp only [seqLeft_eq_bind, costWith_bind', costWith_pure]

@[simp]
theorem costWith_seqRight (x : FreeM P α) (y : FreeM P β) (k : β → ω) :
    costWith c (x *> y) k = costWith c x fun _ => costWith c y k := by
  rw [seqRight_eq_bind, costWith_bind']

@[simp]
theorem costWith_ite (p : Prop) [Decidable p] (x y : FreeM P α) (k : α → ω) :
    costWith c (if p then x else y) k = if p then costWith c x k else costWith c y k := by
  split <;> rfl

@[simp]
theorem costWith_dite (p : Prop) [Decidable p] (x : p → FreeM P α) (y : ¬ p → FreeM P α)
    (k : α → ω) :
    costWith c (if h : p then x h else y h) k =
      if h : p then costWith c (x h) k else costWith c (y h) k := by
  split <;> rfl

/-- **Merging a tick.** A call whose answer is ignored adds its charge to what follows, when the
call has an answer. Without one, the left side is `c a + ⊥`, which is `c a` in a canonically
ordered type. -/
theorem costWith_liftBind_const (a : P.A) [Nonempty (P.B a)] (y : FreeM P α) (k : α → ω) :
    costWith c (FreeM.liftBind a fun _ => y) k = c a + costWith c y k := by
  rw [costWith_liftBind, iSup_const]

variable [Zero ω]

@[simp, freeM_unfold]
theorem cost_pure (a : α) : cost c (pure a : FreeM P α) = 0 :=
  rfl

@[simp, freeM_unfold]
theorem cost_freeM_pure (a : α) : cost c (FreeM.pure a : FreeM P α) = 0 :=
  rfl

@[freeM_unfold]
theorem cost_liftBind (a : P.A) (r : P.B a → FreeM P α) :
    cost c (FreeM.liftBind a r) = c a + ⨆ b, cost c (r b) :=
  rfl

/-- **Sequencing, exactly**: each leaf of `x` is charged the cost of its continuation. -/
@[simp]
theorem cost_bind {γ : Type v'} (x : FreeM P α) (f : α → FreeM P γ) :
    cost c (FreeM.bind x f) = costWith c x fun a => cost c (f a) :=
  costWith_bind x f _

@[simp]
theorem cost_bind' (x : FreeM P α) (f : α → FreeM P β) :
    cost c (x >>= f) = costWith c x fun a => cost c (f a) :=
  costWith_bind x f _

@[simp]
theorem cost_map {γ : Type v'} (f : α → γ) (x : FreeM P α) : cost c (FreeM.map f x) = cost c x :=
  costWith_map f x _

@[simp]
theorem cost_map' (f : α → β) (x : FreeM P α) : cost c (f <$> x) = cost c x :=
  costWith_map f x _

@[simp]
theorem cost_ite (p : Prop) [Decidable p] (x y : FreeM P α) :
    cost c (if p then x else y) = if p then cost c x else cost c y := by
  split <;> rfl

@[simp]
theorem cost_dite (p : Prop) [Decidable p] (x : p → FreeM P α) (y : ¬ p → FreeM P α) :
    cost c (if h : p then x h else y h) = if h : p then cost c (x h) else cost c (y h) := by
  split <;> rfl

end Cost

section CostAlgebra

variable [AddMonoid ω] [CompleteLattice ω] {c c' : P.A → ω}

section Ordered

variable [AddLeftMono ω]

/-- The worst-case cost is monotone in the leaf costs. -/
@[gcongr]
theorem costWith_mono (x : FreeM P α) {k k' : α → ω} (hk : k ≤ k') :
    costWith c x k ≤ costWith c x k' :=
  wpFold_mono (OpSpec.charge_mono c) x hk

variable [AddRightMono ω]

/-- The worst-case cost is monotone in the charge. -/
@[gcongr]
theorem costWith_mono_charge (hc : c ≤ c') (x : FreeM P α) (k : α → ω) :
    costWith c x k ≤ costWith c' x k :=
  wpFold_le_wpFold_of_le (OpSpec.charge_mono c') (fun a _ => add_le_add (hc a) le_rfl) x k

/-- The worst-case cost is monotone in the charge. -/
@[gcongr]
theorem cost_mono (hc : c ≤ c') (x : FreeM P α) : cost c x ≤ cost c' x :=
  costWith_mono_charge hc x _

/-- The leaf costs split off: the cost-to-go is at most the cost plus the largest leaf cost. -/
theorem costWith_le_cost_add (x : FreeM P α) (k : α → ω) :
    costWith c x k ≤ cost c x + ⨆ a, k a := by
  induction x using FreeM.rec with
  | pure a => simpa using le_iSup k a
  | liftBind a r ih =>
    rw [costWith_liftBind, cost_liftBind, add_assoc]
    gcongr
    refine iSup_le fun b => (ih b).trans ?_
    gcongr
    exact le_iSup (fun b => cost c (r b)) b

/-- The cost of a sequence is at most the cost of the first part plus the worst continuation. -/
theorem cost_bind_le {γ : Type v'} (x : FreeM P α) (f : α → FreeM P γ) :
    cost c (FreeM.bind x f) ≤ cost c x + ⨆ a, cost c (f a) := by
  rw [cost_bind]
  exact costWith_le_cost_add x _

/-- **Cost of a sequence at an invariant.** When every result of `x` satisfies `I`, the
continuation is charged only at results satisfying `I`. -/
theorem cost_bind_le_of_wpFold {γ : Type v'} {x : FreeM P α} {f : α → FreeM P γ} {I : α → Prop}
    (hI : wpFold (OpSpec.demonic P) x I) :
    cost c (FreeM.bind x f) ≤ cost c x + ⨆ a, ⨆ (_ : I a), cost c (f a) := by
  rw [cost_bind]
  induction x using FreeM.rec with
  | pure a => simpa using le_iSup₂_of_le (f := fun a (_ : I a) => cost c (f a)) a hI le_rfl
  | liftBind a r ih =>
    rw [costWith_liftBind, cost_liftBind, add_assoc]
    exact add_le_add le_rfl (iSup_le fun b => (ih b (hI b)).trans
      (add_le_add (le_iSup (fun b => cost c (r b)) b) le_rfl))

end Ordered

/-- Exchanging prices along a monotone additive map costs no more than exchanging the cost. -/
theorem cost_comp_le {ω' : Type w'} [AddMonoid ω'] [CompleteLattice ω'] [AddLeftMono ω']
    (E : ω →+o ω') (c : P.A → ω) (x : FreeM P α) : cost (E ∘ c) x ≤ E (cost c x) := by
  induction x using FreeM.rec with
  | pure a => simp
  | liftBind a r ih =>
    rw [cost_liftBind, cost_liftBind, map_add]
    exact add_le_add_right
      (iSup_le fun b => (ih b).trans (E.monotone' (le_iSup (fun b => cost c (r b)) b))) _

@[simp]
theorem cost_lift [CanonicallyOrderedAdd ω] (a : P.A) :
    cost (α := no_index (P.B a)) c (FreeM.lift a) = c a := by
  change c a + ⨆ _ : P.B a, (0 : ω) = c a
  rw [iSup_zero_eq_zero, add_zero]

theorem cost_liftObj [CanonicallyOrderedAdd ω] (x : P.Obj α) :
    cost c (FreeM.liftObj x) = c x.1 := by
  change c x.1 + ⨆ _ : P.B x.1, (0 : ω) = c x.1
  rw [iSup_zero_eq_zero, add_zero]

/-- **From the budget to the value**, where addition distributes over nonempty suprema. -/
theorem cost_le_of_isChargeBound [CanonicallyOrderedAdd ω] [AddSupDistrib ω] {x : FreeM P α}
    {B s : ω} (h : IsChargeBound x c B s) : s + cost c x ≤ B := by
  induction x using FreeM.rec generalizing s with
  | pure a => simpa using h
  | liftBind a r ih =>
    rw [cost_liftBind, ← add_assoc]
    rcases isEmpty_or_nonempty (P.B a) with hb | hb
    · rw [iSup_of_empty, bot_eq_zero, add_zero]
      exact h.1
    · exact (add_iSup_le_iSup_add _ _).trans (iSup_le fun b => ih b (h.2 b))

section Canonical

variable [AddLeftMono ω] [AddRightMono ω] [CanonicallyOrderedAdd ω]

/-- **From the value to the budget.** A bound on the worst-case cost is a structural charge
bound, with the same starting spend. With zero starting spend and addition distributing over
nonempty suprema, `isChargeBound_iff_cost_le` gives the converse as well. For a concrete program,
use the equivalence to rewrite the budget and simplify the resulting cost inequality. -/
theorem isChargeBound_of_cost_le {x : FreeM P α} {B s : ω} (h : s + cost c x ≤ B) :
    IsChargeBound x c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => simpa using h
  | liftBind a r ih =>
    rw [cost_liftBind, ← add_assoc] at h
    refine ⟨le_self_add.trans h, fun b => ih b ?_⟩
    exact le_trans (add_le_add le_rfl (le_iSup (fun b => cost c (r b)) b)) h

theorem IsChargeBound.of_cost_le {x : FreeM P α} {B : ω} (h : cost c x ≤ B) :
    IsChargeBound x c B :=
  isChargeBound_of_cost_le (by rwa [zero_add])

theorem isChargeBound_iff_cost_le [AddSupDistrib ω] {x : FreeM P α} {B : ω} :
    IsChargeBound x c B ↔ cost c x ≤ B :=
  ⟨fun h => by simpa using cost_le_of_isChargeBound h, IsChargeBound.of_cost_le⟩

end Canonical

/-! ### Restricted answers -/

section Under

variable {allows allows' : (a : P.A) → P.B a → Prop}

/-- The worst-case cost of `x` over the answers that `allows` admits: the fold of
`OpSpec.chargeUnder c allows`. -/
noncomputable def costUnder [Add ω] [Zero ω] (c : P.A → ω) (allows : (a : P.A) → P.B a → Prop)
    (x : FreeM P α) : ω :=
  wpFold (OpSpec.chargeUnder c allows) x fun _ => 0

@[simp, freeM_unfold]
theorem costUnder_pure (a : α) : costUnder c allows (pure a : FreeM P α) = 0 :=
  rfl

@[simp, freeM_unfold]
theorem costUnder_freeM_pure (a : α) : costUnder c allows (FreeM.pure a : FreeM P α) = 0 :=
  rfl

@[freeM_unfold]
theorem costUnder_liftBind (a : P.A) (r : P.B a → FreeM P α) :
    costUnder c allows (FreeM.liftBind a r) =
      c a + ⨆ b, ⨆ (_ : allows a b), costUnder c allows (r b) :=
  rfl

/-- Relabelling results keeps the cost over the allowed answers, since results are free. -/
@[simp]
theorem costUnder_map {γ : Type v'} (f : α → γ) (x : FreeM P α) :
    costUnder c allows (FreeM.map f x) = costUnder c allows x := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih => exact congrArg (c a + ·) (iSup_congr fun b => iSup_congr fun _ => ih b)

/-- `costUnder_map` for the functor notation. -/
@[simp]
theorem costUnder_map' (f : α → β) (x : FreeM P α) :
    costUnder c allows (f <$> x) = costUnder c allows x :=
  costUnder_map f x

/-- With every answer allowed, the restricted cost is the worst-case cost. -/
theorem costUnder_true (x : FreeM P α) : costUnder c (fun _ _ => True) x = cost c x := by
  rw [costUnder, OpSpec.chargeUnder_true]
  rfl

/-- The restricted cost is the worst-case cost of the program relabelled to the allowed answers. -/
theorem costUnder_eq_cost_restrict (x : FreeM P α) :
    costUnder c allows x = cost (P := P.restrict allows) c (x.restrict allows) := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rw [costUnder_liftBind, iSup_subtype']
    change _ = c a + ⨆ b : {b // allows a b},
      cost (P := P.restrict allows) c ((r b.val).restrict allows)
    simp only [ih]

/-- **Merging a tick over allowed answers.** A call whose answer is ignored adds its charge to what
follows, when some answer is allowed. -/
theorem costUnder_liftBind_const {a : P.A} (h : ∃ b, allows a b) (y : FreeM P α) :
    costUnder c allows (FreeM.liftBind a fun _ => y) = c a + costUnder c allows y := by
  rw [costUnder_liftBind]
  obtain ⟨b, hb⟩ := h
  exact congrArg (c a + ·) (le_antisymm (iSup₂_le fun _ _ => le_rfl) (le_iSup₂_of_le b hb le_rfl))

/-- **From the restricted budget to the restricted value**, where addition distributes over
nonempty suprema. -/
theorem costUnder_le_of_isChargeBoundUnder [CanonicallyOrderedAdd ω] [AddSupDistrib ω]
    {x : FreeM P α} {B s : ω} (h : IsChargeBoundUnder x c allows B s) :
    s + costUnder c allows x ≤ B := by
  induction x using FreeM.rec generalizing s with
  | pure a => simpa using h
  | liftBind a r ih =>
    rw [costUnder_liftBind, ← add_assoc, iSup_subtype']
    rcases isEmpty_or_nonempty {b // allows a b} with hb | hb
    · rw [iSup_of_empty, bot_eq_zero, add_zero]
      exact h.1
    · exact (add_iSup_le_iSup_add _ _).trans (iSup_le fun b => ih b.val (h.2 b.val b.property))

/-- The continuation of a sequence costs at most the sequence, at every result that the program can
return along allowed answers. -/
theorem wpFold_demonicUnder_costUnder_le_bind [CanonicallyOrderedAdd ω] {γ : Type v'}
    (x : FreeM P α) (f : α → FreeM P γ) :
    wpFold (OpSpec.demonicUnder allows) x fun a =>
      costUnder c allows (f a) ≤ costUnder c allows (FreeM.bind x f) := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    intro b hb
    refine wpFold_mono (OpSpec.demonicUnder_mono allows) _ (fun a' h => h.trans ?_) (ih b)
    change _ ≤ costUnder c allows (FreeM.liftBind a fun b => (r b).bind f)
    rw [costUnder_liftBind]
    exact le_add_left (le_iSup₂_of_le (f := fun b (_ : allows a b) =>
      costUnder c allows (FreeM.bind (r b) f)) b hb le_rfl)

variable [AddLeftMono ω] [AddRightMono ω]

/-- The restricted cost is monotone in the charge. -/
@[gcongr]
theorem costUnder_mono {c c' : P.A → ω} (hc : c ≤ c') (x : FreeM P α) :
    costUnder c allows x ≤ costUnder c' allows x := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih => exact add_le_add (hc a) (iSup₂_mono fun b _ => ih b)

/-- Allowing fewer answers lowers the restricted cost. -/
theorem costUnder_mono_allows (hle : ∀ a b, allows' a b → allows a b) (x : FreeM P α) :
    costUnder c allows' x ≤ costUnder c allows x := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    rw [costUnder_liftBind, costUnder_liftBind]
    exact add_le_add le_rfl (iSup_mono fun b => iSup_le fun hb => le_iSup_of_le (hle a b hb)
      (ih b))

/-- The restricted cost is at most the worst-case cost. -/
theorem costUnder_le_cost (x : FreeM P α) : costUnder c allows x ≤ cost c x := by
  rw [← costUnder_true]
  exact costUnder_mono_allows (fun _ _ _ => trivial) x

/-- The restricted fold splits off the continuation at the results the program can return along
allowed answers. -/
theorem wpFold_chargeUnder_le_costUnder_add {y : FreeM P β} {I : β → Prop}
    (hI : wpFold (OpSpec.demonicUnder allows) y I) (k : β → ω) :
    wpFold (OpSpec.chargeUnder c allows) y k ≤ costUnder c allows y + ⨆ b, ⨆ (_ : I b), k b := by
  induction y using FreeM.rec with
  | pure b => simpa using le_iSup₂_of_le (f := fun b (_ : I b) => k b) b hI le_rfl
  | liftBind a r ih =>
    change c a + ⨆ b, ⨆ (_ : allows a b), wpFold (OpSpec.chargeUnder c allows) (r b) k ≤
      (c a + ⨆ b, ⨆ (_ : allows a b), costUnder c allows (r b)) + _
    rw [add_assoc]
    exact add_le_add le_rfl (iSup₂_le fun b hb => (ih b (hI b hb)).trans
      (add_le_add (le_iSup₂_of_le (f := fun b (_ : allows a b) => costUnder c allows (r b)) b hb
        le_rfl) le_rfl))

/-- **Cost of a sequence over allowed answers.** When every result `x` can return along allowed
answers satisfies `I`, the continuation is charged only at results satisfying `I`. -/
theorem costUnder_bind_le_of_wpFold {γ : Type v'} {x : FreeM P α} {f : α → FreeM P γ}
    {I : α → Prop} (hI : wpFold (OpSpec.demonicUnder allows) x I) :
    costUnder c allows (FreeM.bind x f) ≤
      costUnder c allows x + ⨆ a, ⨆ (_ : I a), costUnder c allows (f a) := by
  unfold costUnder
  rw [wpFold_bind']
  exact wpFold_chargeUnder_le_costUnder_add hI _

/-- **Simulation overhead over allowed answers.** If every result each implementation can return
along the target's allowed answers is an allowed source answer, a simulated program costs, over the
target's allowed answers, at most the program over the source's allowed answers with each call
charged the restricted worst case of its implementation. -/
theorem costUnder_liftM_le {Q : PFunctor.{uA₂, uB₂}} {γ : Type uB} (d : Q.A → ω)
    {allowsQ : (q : Q.A) → Q.B q → Prop} (handler : (a : P.A) → FreeM Q (P.B a))
    (hout : ∀ a, wpFold (OpSpec.demonicUnder allowsQ) (handler a) (allows a)) (x : FreeM P γ) :
    costUnder d allowsQ (x.liftM handler) ≤
      costUnder (fun a => costUnder d allowsQ (handler a)) allows x := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    change wpFold (OpSpec.chargeUnder d allowsQ)
      (FreeM.bind (handler a) fun b => (r b).liftM handler) (fun _ => 0) ≤ _
    rw [wpFold_bind']
    refine (wpFold_chargeUnder_le_costUnder_add (hout a) _).trans ?_
    rw [costUnder_liftBind]
    exact add_le_add le_rfl (iSup₂_mono fun b _ => ih b)

variable [CanonicallyOrderedAdd ω]

/-- **From the restricted value to the restricted budget.** -/
theorem isChargeBoundUnder_of_costUnder_le {x : FreeM P α} {B s : ω}
    (h : s + costUnder c allows x ≤ B) : IsChargeBoundUnder x c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => simpa using h
  | liftBind a r ih =>
    rw [costUnder_liftBind, ← add_assoc] at h
    refine ⟨le_self_add.trans h, fun b hb => ih b ?_⟩
    exact le_trans (add_le_add le_rfl
      (le_iSup₂ (f := fun b (_ : allows a b) => costUnder c allows (r b)) b hb)) h

/-- A restricted budget is a bound on the restricted worst-case cost. -/
theorem isChargeBoundUnder_iff_costUnder_le [AddSupDistrib ω] {x : FreeM P α} {B : ω} :
    IsChargeBoundUnder x c allows B ↔ costUnder c allows x ≤ B :=
  ⟨fun h => by simpa using costUnder_le_of_isChargeBoundUnder h,
    fun h => isChargeBoundUnder_of_costUnder_le (by rwa [zero_add])⟩

end Under

end CostAlgebra

/-- A natural-number budget is a bound on the worst-case cost in `ℕ∞`. -/
theorem isChargeBound_iff_cost_natCast_le {x : FreeM P α} {c : P.A → ℕ} {n : ℕ} :
    IsChargeBound x c n ↔ cost (fun a => (c a : ℕ∞)) x ≤ n := by
  rw [← isChargeBound_natCast_iff (R := ℕ∞), Nat.cast_zero, isChargeBound_iff_cost_le]

/-- A natural-number budget along allowed answers is a bound on the restricted worst-case cost in
`ℕ∞`: the restricted form of `isChargeBound_iff_cost_natCast_le`. -/
theorem isChargeBoundUnder_iff_costUnder_natCast_le {x : FreeM P α} {c : P.A → ℕ}
    {allows : (a : P.A) → P.B a → Prop} {n : ℕ} :
    IsChargeBoundUnder x c allows n ↔ costUnder (fun a => (c a : ℕ∞)) allows x ≤ n := by
  rw [← isChargeBoundUnder_natCast_iff (R := ℕ∞), Nat.cast_zero,
    isChargeBoundUnder_iff_costUnder_le]

section CostTransfer

variable [AddMonoid ω] [CompleteLattice ω]

/-- Relabelling preserves the cost with leaf charges `k` if every source answer at each call
is the image of a target answer under `l.toFunB`. -/
theorem costWith_mapLens_of_surjective {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (hl : ∀ a, Function.Surjective (l.toFunB a)) (c : Q.A → ω) (x : FreeM P α) (k : α → ω) :
    costWith c (x.mapLens l) k = costWith (c ∘ l.toFunA) x k := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rw [FreeM.mapLens_liftBind, costWith_liftBind, costWith_liftBind]
    congr 1
    exact (hl a).iSup_comp (fun b => costWith (c ∘ l.toFunA) (r b) k) ▸
      iSup_congr fun d => ih _

theorem cost_mapLens_of_surjective {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (hl : ∀ a, Function.Surjective (l.toFunB a)) (c : Q.A → ω) (x : FreeM P α) :
    cost c (x.mapLens l) = cost (c ∘ l.toFunA) x :=
  costWith_mapLens_of_surjective l hl c x _

/-- The restricted cost of a program relabelled along `l`, over the answers `allows` admits in
`Q`, is the restricted cost of the program under the pulled-back charge, over the source answers
that `l.toFunB` reaches from allowed target answers. Both sides take the supremum over the same
answers, so no monotonicity of addition is needed. -/
theorem costUnder_mapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q) (c : Q.A → ω)
    (allows : (q : Q.A) → Q.B q → Prop) (x : FreeM P α) :
    costUnder c allows (x.mapLens l) =
      costUnder (c ∘ l.toFunA) (fun a b => ∃ d, allows (l.toFunA a) d ∧ l.toFunB a d = b) x := by
  induction x using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rw [FreeM.mapLens_liftBind, costUnder_liftBind, costUnder_liftBind]
    refine congrArg (c (l.toFunA a) + ·) (le_antisymm ?_ ?_)
    · exact iSup₂_le fun d hd => le_iSup₂_of_le (f := fun b (_ : ∃ d, allows (l.toFunA a) d ∧
        l.toFunB a d = b) => costUnder (c ∘ l.toFunA) _ (r b)) (l.toFunB a d) ⟨d, hd, rfl⟩
          (ih _).le
    · exact iSup₂_le fun b ⟨d, hd, hb⟩ => le_iSup₂_of_le (f := fun d (_ : allows (l.toFunA a) d) =>
        costUnder c allows ((r (l.toFunB a d)).mapLens l)) d hd (hb ▸ (ih _).ge)

variable [AddLeftMono ω] [AddRightMono ω]

/-- Relabelling along a lens costs at most the program with the pulled-back charge. -/
theorem costWith_mapLens_le {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q) (c : Q.A → ω)
    (x : FreeM P α) (k : α → ω) :
    costWith c (x.mapLens l) k ≤ costWith (c ∘ l.toFunA) x k := by
  induction x using FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    rw [FreeM.mapLens_liftBind, costWith_liftBind, costWith_liftBind]
    exact add_le_add le_rfl (iSup_le fun d =>
      (ih _).trans (le_iSup (fun b => costWith (c ∘ l.toFunA) (r b) k) _))

theorem cost_mapLens_le {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q) (c : Q.A → ω)
    (x : FreeM P α) : cost c (x.mapLens l) ≤ cost (c ∘ l.toFunA) x :=
  costWith_mapLens_le l c x _

variable {Q : PFunctor.{uA₂, uB₂}} {α : Type uB}

/-- The worst-case cost of a handler's implementation of the call at `a`. -/
noncomputable def handlerCost [Add ω] [Zero ω] (d : Q.A → ω)
    (handler : (a : P.A) → FreeM Q (P.B a)) (a : P.A) : ω :=
  cost d (handler a)

/-- **Simulation overhead.** A program simulated through a free handler costs at most the program
with each call charged the worst case of its implementation. -/
theorem costWith_liftM_le (d : Q.A → ω) (handler : (a : P.A) → FreeM Q (P.B a))
    (x : FreeM P α) (k : α → ω) :
    costWith d (x.liftM handler) k ≤ costWith (handlerCost d handler) x k :=
  wpFold_liftM_le handler (OpSpec.charge_mono _) (fun a k => costWith_le_cost_add (handler a) k)
    x k

theorem cost_liftM_le (d : Q.A → ω) (handler : (a : P.A) → FreeM Q (P.B a)) (x : FreeM P α) :
    cost d (x.liftM handler) ≤ cost (handlerCost d handler) x :=
  costWith_liftM_le d handler x _

end CostTransfer

end FreeM

end PFunctor

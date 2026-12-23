/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Restrict
public import PolyFun.PFunctor.Bound
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Charge bounds on free programs

A *charge* `c : P.A → ω` prices each call of an interface `P` in an ordered additive monoid `ω`.
It is paid when the call is made, before its answer arrives.
`PFunctor.FreeM.IsChargeBound x c B s` says that, with `s` already spent, the amount spent along
every branch of `x : FreeM P α`, call by call, stays at most `B`. It is the fold of
`PFunctor.OpSpec.budget c B`, whose carrier is a predicate on the amount spent so far. A call at
`a` asks `s + c a ≤ B`, and no subtraction or existential is involved. The spent amount defaults
to `0`. The definition uses addition, zero and a comparison, as in `ℕ`,
vectors `ι → ℕ`, `ℤ` and records of counters. Its monotonicity and transport laws hold in ordered
additive monoids. The additive sequencing law and the comparison with ordinary roll bounds
use a canonical order, in which `a ≤ a + b`.

A query whose answer type is empty is still charged: the bound counts the call itself, not only
the calls on completed paths.

The roll bound `IsRollBound x b canRoll cost` from `PolyFun/PFunctor/Bound.lean` starts with an
arbitrary state `b`. Each call has an admission test and a state update. The bound is also a
fold of `PFunctor.OpSpec.roll` (`isRollBound_iff_wpFold`). A charge bound
uses the amount spent as the roll state. Its fold checks the amount spent after each call
and at each return. With a canonical order, this is equivalent to the roll bound together
with the check `s ≤ B` on the starting amount (`isChargeBound_iff_isRollBound`). With
natural-number charges and zero initial spend it is the subtractive budget on what remains
(`isChargeBound_iff_isRollBound_nat`). The ordered-subtraction law also covers vectors and
pairs (`isChargeBound_iff_isRollBound_orderedSub`). Unit natural-number charges with zero
initial spend give `IsTotalRollBound`. Roll bounds also express non-additive protocols.

The restricted bounds constrain only the continuations at the answers that a relation `allows`
admits, for example the answers that a handler can return.

## Main definitions

- `PFunctor.OpSpec.budget`: the fold step that checks the charge and updates the amount spent.
- `PFunctor.OpSpec.roll`: the fold step with an arbitrary admission test and state update.
- `PFunctor.FreeM.IsChargeBound`: every branch stays within the budget `B` under the charge `c`.
- `PFunctor.FreeM.IsChargeBoundUnder`: a charge bound with only allowed continuations checked.
- `PFunctor.FreeM.IsRollBoundUnder`: a roll bound with only allowed continuations checked.

## Main statements

- `PFunctor.FreeM.IsChargeBound.bind`: in a canonically ordered monoid, sequencing adds budgets.
- `PFunctor.FreeM.IsChargeBound.bind_of_le`: sequencing stays within the final budget if the
  first budget is at most the final budget and every continuation stays within the final budget
  from any starting spend at most the first budget.
- `PFunctor.FreeM.IsChargeBound.mono`: increasing the budget preserves the bound.
- `PFunctor.FreeM.IsChargeBound.mono_charge`: decreasing the charge preserves the bound.
- `PFunctor.FreeM.IsChargeBound.mono_spent`: decreasing the initial spend preserves the bound.
- `PFunctor.FreeM.isChargeBound_inf_iff`: two budgets for one charge are the same as their infimum.
- `PFunctor.FreeM.IsChargeBound.map`: bounds push forward along monotone additive maps.
- `PFunctor.FreeM.isChargeBound_comp_iff`: bounds transfer both ways along additive maps that
  preserve and reflect order, such as `ℕ ↪ ℕ∞`.
- `PFunctor.FreeM.isChargeBoundUnder_natCast_iff`: a natural-number bound along allowed answers
  is the same bound in `ℕ∞` or any other ordered semiring of characteristic zero.
- `PFunctor.FreeM.isChargeBound_prod_iff`: a bound on a pair of charges splits componentwise.
- `PFunctor.FreeM.isChargeBound_pi_iff`: a bound on a family of charges splits componentwise.
- `PFunctor.FreeM.IsChargeBound.mapLens`: a bound for the pulled-back charge transfers to the
  relabelled program.
- `PFunctor.FreeM.isChargeBound_mapLens_iff`: the bound also transfers back when every map of
  directions is surjective.
- `PFunctor.FreeM.IsChargeBound.liftM`: bounds pass through a free handler whose implementation
  of each call stays within its charge.
- `PFunctor.FreeM.isChargeBound_iff_isRollBound`: with a canonical order, a charge bound is
  equivalent to the initial-spend check and a roll bound whose state is the amount spent.
- `PFunctor.FreeM.isChargeBoundUnder_iff_restrict`: a restricted bound is the bound of the
  program restricted to the allowed answers.
- `PFunctor.FreeM.IsChargeBoundUnder.of_bind_left`: with a canonical order, a bound along allowed
  answers on a bind bounds its first part.
-/

@[expose] public section

universe uA uB uA₂ uB₂ v v' w w'

namespace PFunctor

namespace OpSpec

variable {P : PFunctor.{uA, uB}}

/-- The budget reading of a charge, in spent-amount form. The carrier is a predicate on the
amount spent so far: a call at `a` is admitted when the amount spent after it, `s + c a`, is at
most `B`, and each continuation starts from that amount. -/
def budget {ω : Type w} [Add ω] [LE ω] (c : P.A → ω) (B : ω) : OpSpec P (ω → Prop) :=
  fun a k s => s + c a ≤ B ∧ ∀ b, k b (s + c a)

@[simp]
theorem budget_apply {ω : Type w} [Add ω] [LE ω] (c : P.A → ω) (B : ω) (a : P.A)
    (k : P.B a → ω → Prop) (s : ω) :
    budget c B a k s ↔ s + c a ≤ B ∧ ∀ b, k b (s + c a) :=
  Iff.rfl

/-- The budget reading is monotone in its continuation. -/
theorem budget_mono {ω : Type w} [Add ω] [LE ω] (c : P.A → ω) (B : ω) :
    (budget c B).Monotone :=
  fun _ _ _ hk _ hs => ⟨hs.1, fun b => hk b _ (hs.2 b)⟩

/-- The fold of a roll bound: a call at `a` is admitted at state `b` when `canRoll a b`, and each
continuation starts from `cost a b`. -/
def roll {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) : OpSpec P (σ → Prop) :=
  fun a k b => canRoll a b ∧ ∀ y, k y (cost a b)

@[simp]
theorem roll_apply {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) (a : P.A)
    (k : P.B a → σ → Prop) (b : σ) :
    roll canRoll cost a k b ↔ canRoll a b ∧ ∀ y, k y (cost a b) :=
  Iff.rfl

/-- The roll reading is monotone in its continuation. -/
theorem roll_mono {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) :
    (roll canRoll cost).Monotone :=
  fun _ _ _ hk _ hs => ⟨hs.1, fun y => hk y _ (hs.2 y)⟩

/-- The budget reading restricted to allowed answers: a call at `a` is admitted when the amount
spent after it is at most `B`, and only the continuations at answers `b` with `allows a b` must stay
within budget. It is the budget counterpart of `demonicUnder`; with every answer allowed it is
`budget` (`budgetUnder_true`). -/
def budgetUnder {ω : Type w} [Add ω] [LE ω] (c : P.A → ω) (allows : (a : P.A) → P.B a → Prop)
    (B : ω) : OpSpec P (ω → Prop) :=
  fun a k s => s + c a ≤ B ∧ ∀ b, allows a b → k b (s + c a)

@[simp]
theorem budgetUnder_apply {ω : Type w} [Add ω] [LE ω] (c : P.A → ω)
    (allows : (a : P.A) → P.B a → Prop) (B : ω) (a : P.A) (k : P.B a → ω → Prop) (s : ω) :
    budgetUnder c allows B a k s ↔ s + c a ≤ B ∧ ∀ b, allows a b → k b (s + c a) :=
  Iff.rfl

theorem budgetUnder_true {ω : Type w} [Add ω] [LE ω] (c : P.A → ω) (B : ω) :
    budgetUnder c (fun (_ : P.A) _ => True) B = budget c B := by
  funext a k s
  simp [budgetUnder, budget]

theorem budgetUnder_mono {ω : Type w} [Add ω] [LE ω] (c : P.A → ω)
    (allows : (a : P.A) → P.B a → Prop) (B : ω) : (budgetUnder c allows B).Monotone :=
  fun _ _ _ hk _ hs => ⟨hs.1, fun b hb => hk b _ (hs.2 b hb)⟩

/-- The roll reading restricted to allowed answers: a call at `a` is admitted at state `b` when
`canRoll a b`, and only the continuations at allowed answers start from `cost a b`. With every
answer allowed it is `roll` (`rollUnder_true`). -/
def rollUnder {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ)
    (allows : (a : P.A) → P.B a → Prop) : OpSpec P (σ → Prop) :=
  fun a k b => canRoll a b ∧ ∀ y, allows a y → k y (cost a b)

@[simp]
theorem rollUnder_apply {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ)
    (allows : (a : P.A) → P.B a → Prop) (a : P.A) (k : P.B a → σ → Prop) (b : σ) :
    rollUnder canRoll cost allows a k b ↔ canRoll a b ∧ ∀ y, allows a y → k y (cost a b) :=
  Iff.rfl

theorem rollUnder_true {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) :
    rollUnder canRoll cost (fun (_ : P.A) _ => True) = roll canRoll cost := by
  funext a k b
  simp [rollUnder, roll]

theorem rollUnder_mono {σ : Type w} (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ)
    (allows : (a : P.A) → P.B a → Prop) : (rollUnder canRoll cost allows).Monotone :=
  fun _ _ _ hk _ hs => ⟨hs.1, fun y hy => hk y _ (hs.2 y hy)⟩

end OpSpec

namespace FreeM

variable {P : PFunctor.{uA, uB}} {α β : Type v} {ω : Type w}

/-! ## Roll bounds as folds -/

section Roll

variable {σ : Type w}

/-- A roll bound is the fold of its admission test and update, with every leaf accepted. -/
theorem isRollBound_iff_wpFold (x : FreeM P α) (b : σ) (canRoll : P.A → σ → Prop)
    (cost : P.A → σ → σ) :
    IsRollBound x b canRoll cost ↔ wpFold (OpSpec.roll canRoll cost) x (fun _ _ => True) b := by
  induction x using FreeM.rec generalizing b with
  | pure a => exact iff_of_true trivial trivial
  | liftBind a r ih =>
    rw [isRollBound_liftBind_iff, wpFold_liftBind, OpSpec.roll_apply]
    exact and_congr_right fun _ => forall_congr' fun y => ih y _

end Roll

/-! ## Structural charge bounds -/

section Bound

variable [Add ω] [LE ω] [Zero ω]

/-- `x.IsChargeBound c B s`: with `s` already spent, every call of `x` keeps the amount spent at
most `B`, where a call at `a` costs `c a`, and every leaf is reached within `B`. The spent amount
defaults to `0`.

The bound is relative to an accounting boundary: it charges the calls of `x` and nothing else.
The code between calls, the answers and the handler or machine that produces them are free at
this layer, and are bounded one layer down (`docs/guides/cost.md`, "Accounting boundary"). Read as
a resource contract, it needs a cost type in which adding a cost never decreases it: with negative
prices, refund calls make any budget reachable ("Bounds as contracts" in the same guide). -/
def IsChargeBound (x : FreeM P α) (c : P.A → ω) (B : ω) (spent : ω := 0) : Prop :=
  wpFold (OpSpec.budget c B) x (fun _ s => s ≤ B) spent

variable {c : P.A → ω} {B s : ω}

@[simp, freeM_unfold]
theorem isChargeBound_pure_iff (a : α) :
    IsChargeBound (pure a : FreeM P α) c B s ↔ s ≤ B :=
  Iff.rfl

/-- `isChargeBound_pure_iff` for the constructor `FreeM.pure`, which `TypeTree.done` and the
recursor produce. -/
@[freeM_unfold]
theorem isChargeBound_freeM_pure_iff (a : α) :
    IsChargeBound (FreeM.pure a : FreeM P α) c B s ↔ s ≤ B :=
  Iff.rfl

@[freeM_unfold]
theorem isChargeBound_liftBind_iff (a : P.A) (r : P.B a → FreeM P α) :
    IsChargeBound (FreeM.liftBind a r) c B s ↔
      s + c a ≤ B ∧ ∀ b, IsChargeBound (r b) c B (s + c a) :=
  Iff.rfl

@[simp]
theorem isChargeBound_lift_bind_iff (a : P.A) (r : P.B a → FreeM P α) :
    IsChargeBound ((FreeM.lift a).bind (α := no_index (P.B a)) r) c B s ↔
      s + c a ≤ B ∧ ∀ b, IsChargeBound (r b) c B (s + c a) :=
  Iff.rfl

/-- `isChargeBound_lift_bind_iff` when results and directions share a universe. -/
theorem isChargeBound_lift_bind_iff' {α : Type uB} (a : P.A) (r : P.B a → FreeM P α) :
    IsChargeBound (Bind.bind (α := no_index (P.B a)) (FreeM.lift a) r) c B s ↔
      s + c a ≤ B ∧ ∀ b, IsChargeBound (r b) c B (s + c a) :=
  Iff.rfl

/-- **Merging a tick.** A call whose answer is ignored adds its charge to the amount spent before
what follows, when the call has an answer. Without one, the left side holds for every continuation
once the call is affordable. -/
theorem isChargeBound_liftBind_const_iff (a : P.A) [Nonempty (P.B a)] (y : FreeM P α) :
    IsChargeBound (FreeM.liftBind a fun _ => y) c B s ↔
      s + c a ≤ B ∧ IsChargeBound y c B (s + c a) :=
  and_congr_right fun _ => forall_const _

@[simp]
theorem isChargeBound_lift_iff (a : P.A) :
    IsChargeBound (α := no_index (P.B a)) (FreeM.lift a) c B s ↔ s + c a ≤ B :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => h⟩⟩

/-- A lifted object (the form in which `MonadLift P (FreeM P)` issues a call) is one call. -/
theorem isChargeBound_liftObj_iff (x : P.Obj α) :
    IsChargeBound (FreeM.liftObj x) c B s ↔ s + c x.1 ≤ B :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => h⟩⟩

/-- Sequencing, exactly: the continuation starts from whatever amount each branch of `x` has
spent. -/
theorem isChargeBound_bind_iff {γ : Type v'} (x : FreeM P α) (f : α → FreeM P γ) :
    IsChargeBound (FreeM.bind x f) c B s ↔
      wpFold (OpSpec.budget c B) x (fun a s' => IsChargeBound (f a) c B s') s := by
  unfold IsChargeBound
  rw [wpFold_bind']

@[simp]
theorem isChargeBound_bind_iff' (x : FreeM P α) (f : α → FreeM P β) :
    IsChargeBound (x >>= f) c B s ↔
      wpFold (OpSpec.budget c B) x (fun a s' => IsChargeBound (f a) c B s') s :=
  isChargeBound_bind_iff x f

@[simp]
theorem isChargeBound_map_iff {γ : Type v'} (f : α → γ) (x : FreeM P α) :
    IsChargeBound (FreeM.map f x) c B s ↔ IsChargeBound x c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Iff.rfl
  | liftBind a r ih => exact and_congr_right fun _ => forall_congr' fun b => ih b

@[simp]
theorem isChargeBound_map_iff' (f : α → β) (x : FreeM P α) :
    IsChargeBound (f <$> x) c B s ↔ IsChargeBound x c B s :=
  isChargeBound_map_iff f x

@[simp]
theorem isChargeBound_ite (p : Prop) [Decidable p] (x y : FreeM P α) :
    IsChargeBound (if p then x else y) c B s ↔
      if p then IsChargeBound x c B s else IsChargeBound y c B s := by
  split <;> rfl

@[simp]
theorem isChargeBound_dite (p : Prop) [Decidable p] (x : p → FreeM P α) (y : ¬ p → FreeM P α) :
    IsChargeBound (if h : p then x h else y h) c B s ↔
      if h : p then IsChargeBound (x h) c B s else IsChargeBound (y h) c B s := by
  split <;> rfl

end Bound

section OrderedBound

variable [Add ω] [Zero ω] [Preorder ω] {c c' : P.A → ω} {B B' s s' : ω}

/-- Starting from less spent keeps a program within budget. -/
theorem IsChargeBound.mono_spent [AddRightMono ω] {x : FreeM P α} (h : IsChargeBound x c B s)
    (hs : s' ≤ s) :
    IsChargeBound x c B s' := by
  induction x using FreeM.rec generalizing s s' with
  | pure a => exact hs.trans h
  | liftBind a r ih =>
    have hs' : s' + c a ≤ s + c a := by gcongr
    exact ⟨hs'.trans h.1, fun b => ih b (h.2 b) hs'⟩

/-- A larger budget keeps a program within budget. -/
theorem IsChargeBound.mono {x : FreeM P α} (h : IsChargeBound x c B s) (hB : B ≤ B') :
    IsChargeBound x c B' s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h.trans hB
  | liftBind a r ih => exact ⟨h.1.trans hB, fun b => ih b (h.2 b)⟩

/-- Cheaper calls keep a program within budget. -/
theorem IsChargeBound.mono_charge [AddLeftMono ω] [AddRightMono ω] {x : FreeM P α}
    (h : IsChargeBound x c B s) (hc : ∀ a, c' a ≤ c a) : IsChargeBound x c' B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h
  | liftBind a r ih =>
    have hs : s + c' a ≤ s + c a := by gcongr; exact hc a
    exact ⟨hs.trans h.1, fun b => (ih b (h.2 b)).mono_spent hs⟩

/-- **Sequencing.** If `x` stays within `L ≤ B` and each continuation stays within `B` from any
amount at most `L`, then `x >>= f` stays within `B`. -/
theorem IsChargeBound.bind_of_le {γ : Type v'} {x : FreeM P α} {f : α → FreeM P γ} {L : ω}
    (hx : IsChargeBound x c L s) (hL : L ≤ B)
    (hf : ∀ a s', s' ≤ L → IsChargeBound (f a) c B s') :
    IsChargeBound (FreeM.bind x f) c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hf a s hx
  | liftBind a r ih =>
    exact ⟨hx.1.trans hL, fun b => ih b (hx.2 b)⟩

end OrderedBound

/-- Two budgets for the same charge combine to their infimum. For a family of charges this is the
infimum in each coordinate. -/
theorem IsChargeBound.inf [Add ω] [Zero ω] [SemilatticeInf ω] {c : P.A → ω} {B B' s : ω}
    {x : FreeM P α} (h : IsChargeBound x c B s) (h' : IsChargeBound x c B' s) :
    IsChargeBound x c (B ⊓ B') s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact le_inf h h'
  | liftBind a r ih => exact ⟨le_inf h.1 h'.1, fun b => ih b (h.2 b) (h'.2 b)⟩

/-- A program stays within the infimum of two budgets exactly when it stays within both. -/
theorem isChargeBound_inf_iff [Add ω] [Zero ω] [SemilatticeInf ω] {c : P.A → ω} {B B' s : ω}
    {x : FreeM P α} :
    IsChargeBound x c (B ⊓ B') s ↔ IsChargeBound x c B s ∧ IsChargeBound x c B' s :=
  ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.inf h.2⟩

section ShiftBound

variable [AddSemigroup ω] [Zero ω] [Preorder ω] [AddLeftMono ω] {c : P.A → ω} {B s : ω}

/-- Shifting the spent amount shifts the budget. -/
theorem IsChargeBound.add_left {x : FreeM P α} (h : IsChargeBound x c B s) (t : ω) :
    IsChargeBound x c (t + B) (t + s) := by
  induction x using FreeM.rec generalizing s with
  | pure a => change t + s ≤ t + B; gcongr; exact h
  | liftBind a r ih =>
    refine ⟨?_, fun b => ?_⟩
    · rw [add_assoc]; gcongr; exact h.1
    · rw [add_assoc]; exact ih b (h.2 b)

end ShiftBound

section CanonicalBound

variable [AddMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω] {c : P.A → ω} {B B₁ B₂ s : ω}

theorem isChargeBound_pure (a : α) : IsChargeBound (pure a : FreeM P α) c B :=
  zero_le

/-- **Budgets add under sequencing.** -/
theorem IsChargeBound.bind [AddLeftMono ω] [AddRightMono ω] {γ : Type v'} {x : FreeM P α}
    {f : α → FreeM P γ} (hx : IsChargeBound x c B₁ s) (hf : ∀ a, IsChargeBound (f a) c B₂) :
    IsChargeBound (FreeM.bind x f) c (B₁ + B₂) s := by
  refine hx.bind_of_le le_self_add fun a s' hs' => ?_
  have := (hf a).add_left s'
  rw [add_zero] at this
  exact this.mono (by gcongr)

/-- A charge bound in spent-amount form is a roll bound whose budget is the amount spent. -/
theorem isChargeBound_iff_isRollBound (x : FreeM P α) (c : P.A → ω) (B s : ω) :
    IsChargeBound x c B s ↔
      s ≤ B ∧ IsRollBound x s (fun a t => t + c a ≤ B) (fun a t => t + c a) := by
  induction x using FreeM.rec generalizing s with
  | pure a => simp
  | liftBind a r ih =>
    rw [isChargeBound_liftBind_iff, isRollBound_liftBind_iff]
    simp only [ih]
    exact ⟨fun h => ⟨le_self_add.trans h.1, h.1, fun b => (h.2 b).2⟩,
      fun h => ⟨h.2.1, fun b => ⟨h.2.1, h.2.2 b⟩⟩⟩

/-- In a canonically ordered cost type, a program within budget has spent at most its budget. -/
theorem IsChargeBound.spent_le {x : FreeM P α} (h : IsChargeBound x c B s) : s ≤ B :=
  ((isChargeBound_iff_isRollBound x c B s).1 h).1

/-- **A bound on a sequence bounds its first part.** -/
theorem IsChargeBound.of_bind_left {γ : Type v'} {x : FreeM P α} {f : α → FreeM P γ}
    (h : IsChargeBound (FreeM.bind x f) c B s) : IsChargeBound x c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact IsChargeBound.spent_le (x := f a) h
  | liftBind a r ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩

end CanonicalBound

/-! ### Natural-number budgets -/

/-- In a canonically ordered monoid with truncated subtraction and cancellation, such as
`ι → ℕ` or `ℕ × ℕ`, a charge bound is the subtractive roll bound on the remaining budget. -/
theorem isChargeBound_iff_isRollBound_orderedSub {ω : Type w} [AddCommMonoid ω] [PartialOrder ω]
    [CanonicallyOrderedAdd ω] [Sub ω] [OrderedSub ω] [AddLeftReflectLE ω]
    (x : FreeM P α) (c : P.A → ω) (B s : ω) :
    IsChargeBound x c B s ↔
      s ≤ B ∧ IsRollBound x (B - s) (fun a b => c a ≤ b) (fun a b => b - c a) := by
  induction x using FreeM.rec generalizing s with
  | pure a => simp
  | liftBind a r ih =>
    rw [isChargeBound_liftBind_iff, isRollBound_liftBind_iff]
    simp only [ih, tsub_tsub]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨le_self_add.trans h₁, (le_tsub_iff_left (le_self_add.trans h₁)).2 h₁,
        fun b => (h₂ b).2⟩
    · rintro ⟨hs, hc, h₂⟩
      have h₁ : s + c a ≤ B := (le_tsub_iff_left hs).1 hc
      exact ⟨h₁, fun b => ⟨h₁, h₂ b⟩⟩

/-- A natural-number charge bound from nothing spent is the subtractive roll bound. -/
theorem isChargeBound_iff_isRollBound_nat (x : FreeM P α) (c : P.A → ℕ) (n : ℕ) :
    IsChargeBound x c n ↔ IsRollBound x n (fun a b => c a ≤ b) (fun a b => b - c a) := by
  simpa using isChargeBound_iff_isRollBound_orderedSub x c n 0

/-- A unit-charge budget is a total roll bound. -/
theorem isChargeBound_one_iff_isTotalRollBound (x : FreeM P α) (n : ℕ) :
    IsChargeBound x (fun _ => (1 : ℕ)) n ↔ IsTotalRollBound x n := by
  rw [isChargeBound_iff_isRollBound_nat, isTotalRollBound_iff_isRollBound]
  exact isRollBound_congr (fun _ _ => Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm)
    fun _ _ => rfl

/-! ### Changing the cost type -/

section Transport

variable {ω' : Type w'} [AddZeroClass ω] [Preorder ω] [AddZeroClass ω'] [Preorder ω']
  {c : P.A → ω} {B s : ω}

/-- Charge bounds push forward along monotone additive maps. Indicator, unit and per-kind
charges are pushforwards of one vector charge. -/
theorem IsChargeBound.map {x : FreeM P α} (φ : ω →+o ω') (h : IsChargeBound x c B s) :
    IsChargeBound x (φ ∘ c) (φ B) (φ s) := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact φ.monotone' h
  | liftBind a r ih =>
    refine ⟨?_, fun b => ?_⟩
    · rw [Function.comp_apply, ← map_add]; exact φ.monotone' h.1
    · rw [Function.comp_apply, ← map_add]; exact ih b (h.2 b)

/-- Charge bounds transfer both ways along additive order embeddings, such as `ℕ ↪ ℕ∞`. -/
theorem isChargeBound_comp_iff {x : FreeM P α} (φ : ω →+ ω') (hφ : ∀ a b, φ a ≤ φ b ↔ a ≤ b) :
    IsChargeBound x (φ ∘ c) (φ B) (φ s) ↔ IsChargeBound x c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hφ s B
  | liftBind a r ih =>
    rw [isChargeBound_liftBind_iff, isChargeBound_liftBind_iff, Function.comp_apply, ← map_add,
      hφ]
    exact and_congr_right fun _ => forall_congr' fun b => ih b

end Transport

/-- Natural-number budgets as budgets in any ordered semiring of characteristic zero, such as `ℕ∞`
or `ℝ≥0∞`. -/
theorem isChargeBound_natCast_iff {R : Type w'} [AddMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [CharZero R] {x : FreeM P α} {c : P.A → ℕ} {n s : ℕ} :
    IsChargeBound x (fun a => (c a : R)) n s ↔ IsChargeBound x c n s :=
  isChargeBound_comp_iff (Nat.castAddMonoidHom R) fun _ _ => Nat.cast_le

/-! ### Product and family budgets -/

section Product

variable {ω₁ : Type w} {ω₂ : Type w'} [Add ω₁] [LE ω₁] [Zero ω₁] [Add ω₂] [LE ω₂] [Zero ω₂]

/-- A bound with a pair of charges is a pair of bounds. -/
theorem isChargeBound_prod_iff {x : FreeM P α} {c₁ : P.A → ω₁} {c₂ : P.A → ω₂} {B₁ s₁ : ω₁}
    {B₂ s₂ : ω₂} :
    IsChargeBound x (fun a => (c₁ a, c₂ a)) (B₁, B₂) (s₁, s₂) ↔
      IsChargeBound x c₁ B₁ s₁ ∧ IsChargeBound x c₂ B₂ s₂ := by
  induction x using FreeM.rec generalizing s₁ s₂ with
  | pure a => exact Prod.mk_le_mk
  | liftBind a r ih =>
    simp only [isChargeBound_liftBind_iff, Prod.mk_add_mk, Prod.mk_le_mk, ih]
    grind

/-- A bound with a family of charges is a family of bounds. Per-index query budgets are the
instance with charges `Pi.single i 1`. -/
theorem isChargeBound_pi_iff {ι : Type*} {ω : ι → Type w} [∀ i, Add (ω i)] [∀ i, LE (ω i)]
    [∀ i, Zero (ω i)] {x : FreeM P α} {c : P.A → ∀ i, ω i} {B s : ∀ i, ω i} :
    IsChargeBound x c B s ↔ ∀ i, IsChargeBound x (fun a => c a i) (B i) (s i) := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Pi.le_def
  | liftBind a r ih =>
    simp only [isChargeBound_liftBind_iff, Pi.le_def, Pi.add_apply, ih]
    exact ⟨fun h i => ⟨h.1 i, fun b => h.2 b i⟩, fun h => ⟨fun i => (h i).1, fun b i => (h i).2 b⟩⟩

/-- A bound holds in every coordinate of a constant family. -/
theorem IsChargeBound.const (ι : Type*) {x : FreeM P α} {c : P.A → ω₁} {B s : ω₁}
    (h : IsChargeBound x c B s) :
    IsChargeBound x (fun a (_ : ι) => c a) (fun _ => B) (fun _ => s) :=
  isChargeBound_pi_iff.2 fun _ => h

end Product

section Sum

variable {ι : Type*} [Fintype ι] [AddCommMonoid ω] [Preorder ω] [AddLeftMono ω]

/-- A bound on a family of charges sums to a bound on the total charge: per-index budgets give a
total budget. -/
theorem IsChargeBound.sum {x : FreeM P α} {c : P.A → ι → ω} {B s : ι → ω}
    (h : IsChargeBound x c B s) :
    IsChargeBound x (fun a => ∑ i, c a i) (∑ i, B i) (∑ i, s i) := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Finset.sum_le_sum fun i _ => h i
  | liftBind a r ih =>
    have hsum : ∑ i, s i + ∑ i, c a i = ∑ i, (s + c a) i := by
      rw [← Finset.sum_add_distrib]; rfl
    refine ⟨?_, fun b => ?_⟩
    · rw [hsum]; exact Finset.sum_le_sum fun i _ => h.1 i
    · rw [hsum]; exact ih b (h.2 b)

/-- Bounds on two charges add to a bound on their sum. -/
theorem IsChargeBound.add {x : FreeM P α} {c₁ c₂ : P.A → ω} {B₁ B₂ s₁ s₂ : ω}
    (h₁ : IsChargeBound x c₁ B₁ s₁) (h₂ : IsChargeBound x c₂ B₂ s₂) :
    IsChargeBound x (fun a => c₁ a + c₂ a) (B₁ + B₂) (s₁ + s₂) := by
  let plus : ω × ω →+o ω :=
    { toFun := fun p => p.1 + p.2
      map_zero' := add_zero 0
      map_add' := fun p q => add_add_add_comm p.1 q.1 p.2 q.2
      monotone' := fun _ _ h => add_le_add (Prod.le_def.1 h).1 (Prod.le_def.1 h).2 }
  exact (isChargeBound_prod_iff.2 ⟨h₁, h₂⟩).map plus

/-- A bound on a charge scales to a bound on a multiple of the charge. -/
theorem IsChargeBound.nsmul {x : FreeM P α} {c : P.A → ω} {B s : ω} (h : IsChargeBound x c B s)
    (n : ℕ) : IsChargeBound x (fun a => n • c a) (n • B) (n • s) := by
  let scale : ω →+o ω :=
    { toFun := fun m => n • m
      map_zero' := nsmul_zero n
      map_add' := fun a b => nsmul_add a b n
      monotone' := fun _ _ h => nsmul_le_nsmul_right h n }
  exact h.map scale

end Sum

/-- Per-index budgets with unit charges are the subtractive per-index roll bound: a call at `a`
needs a positive budget at `a` and spends one unit there. -/
theorem isChargeBound_single_iff_isRollBound [DecidableEq P.A] (x : FreeM P α) (qb : P.A → ℕ) :
    x.IsChargeBound (fun a => Pi.single a 1) qb ↔
      x.IsRollBound qb (fun a b => 0 < b a) (fun a b => Function.update b a (b a - 1)) := by
  rw [isChargeBound_iff_isRollBound_orderedSub, tsub_zero]
  simp only [zero_le, true_and]
  refine isRollBound_congr (fun a b => ⟨fun h => ?_, fun h j => ?_⟩) fun a b => ?_
  · simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using h a
  · by_cases hj : j = a
    · subst hj; simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using h
    · simp [hj]
  · funext j
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]

/-! ### Lenses and free handlers -/

section Transfer

variable {Q : PFunctor.{uA₂, uB₂}} [Add ω] [LE ω] [Zero ω] {B s : ω}

/-- A bound on `x` with the charge pulled back along `l` bounds the relabelled program. -/
theorem IsChargeBound.mapLens (l : Lens P Q) {x : FreeM P α} {c : Q.A → ω}
    (h : IsChargeBound x (c ∘ l.toFunA) B s) : IsChargeBound (x.mapLens l) c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h
  | liftBind a r ih =>
    rw [FreeM.mapLens_liftBind, isChargeBound_liftBind_iff]
    exact ⟨h.1, fun d => ih _ (h.2 _)⟩

/-- The charge bounds agree if, at each source call, every source answer comes from a target
answer under `l.toFunB`. -/
theorem isChargeBound_mapLens_iff (l : Lens P Q) (hl : ∀ a, Function.Surjective (l.toFunB a))
    {x : FreeM P α} {c : Q.A → ω} :
    IsChargeBound (x.mapLens l) c B s ↔ IsChargeBound x (c ∘ l.toFunA) B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Iff.rfl
  | liftBind a r ih =>
    rw [FreeM.mapLens_liftBind, isChargeBound_liftBind_iff, isChargeBound_liftBind_iff]
    refine and_congr_right fun _ => ⟨fun h b => ?_, fun h d => (ih _).2 (h _)⟩
    obtain ⟨d, rfl⟩ := hl a b
    exact (ih _).1 (h d)

/-- Lifting an interface to larger universes keeps bounds, with the charge read through
`ULift.down`. A tick interface lifted this way can be priced alongside an interface whose answers
live in a larger universe. -/
theorem isChargeBound_mapLens_ulift_iff {x : FreeM P α} {c : P.A → ω} :
    IsChargeBound (P := PFunctor.ulift.{uA, uB, uA₂, uB₂} P)
        (x.mapLens (Lens.Equiv.ulift (P := P)).invLens) (c ∘ ULift.down) B s ↔
      IsChargeBound x c B s :=
  isChargeBound_mapLens_iff (Lens.Equiv.ulift (P := P)).invLens fun _ b => ⟨ULift.up b, rfl⟩

end Transfer

section Handler

variable {Q : PFunctor.{uA₂, uB₂}} [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
  {α : Type uB} {B s : ω}

/-- **Free-handler transfer.** If the implementation of each call at `a` stays within `c a` under
the target charge `d`, then simulating a program within `B` under `c` stays within `B` under
`d`. -/
theorem IsChargeBound.liftM (handler : (a : P.A) → FreeM Q (P.B a)) {c : P.A → ω} {d : Q.A → ω}
    (hstep : ∀ a, IsChargeBound (handler a) d (c a)) {x : FreeM P α}
    (hx : IsChargeBound x c B s) : IsChargeBound (x.liftM handler) d B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hx
  | liftBind a r ih =>
    change IsChargeBound (FreeM.bind (handler a) fun b => (r b).liftM handler) d B s
    have hh := (hstep a).add_left s
    rw [add_zero] at hh
    exact hh.bind_of_le hx.1 fun b s' hs' => (ih b (hx.2 b)).mono_spent hs'

/-- **Uniform-step transfer.** If every implementation stays within `k`, a program making at most
`n` calls is simulated within `n • k`. -/
theorem IsChargeBound.liftM_nsmul [CanonicallyOrderedAdd ω] (handler : (a : P.A) → FreeM Q (P.B a))
    {d : Q.A → ω} {k : ω} (hstep : ∀ a, (handler a).IsChargeBound d k) {x : FreeM P α} {n : ℕ}
    (hx : x.IsChargeBound (fun _ => (1 : ℕ)) n) : (x.liftM handler).IsChargeBound d (n • k) := by
  let scale : ℕ →+o ω :=
    { toFun := fun m => m • k, map_zero' := zero_nsmul k, map_add' := fun a b => add_nsmul k a b,
      monotone' := fun _ _ h => nsmul_le_nsmul_left zero_le h }
  have h := hx.map scale
  rw [map_zero] at h
  refine h.liftM handler fun a => ?_
  change (handler a).IsChargeBound d ((1 : ℕ) • k)
  rw [one_nsmul]
  exact hstep a

end Handler

/-! ### Restricted answers

A budget or roll bound can restrict the answers whose continuations it constrains, through a
relation `allows : (a : P.A) → P.B a → Prop`, as `demonicUnder` restricts the demonic reading. A
handler may return only some answers to a call, for example those in the support of a sampled
distribution; the continuations at the other answers are never run, so they need no budget. With
every answer allowed, the restricted bounds are the unrestricted ones (`isRollBoundUnder_true_iff`,
`isChargeBoundUnder_true_iff`), and a charge bound is a roll bound under the same restriction
(`isChargeBoundUnder_iff_isRollBoundUnder`). Equivalently, a restricted bound is the plain bound of
the program relabelled to the allowed answers, `x.restrict allows` (`isRollBoundUnder_iff_restrict`,
`isChargeBoundUnder_iff_restrict`). -/

section Under

variable {allows allows' : (a : P.A) → P.B a → Prop}

/-- The roll bound along allowed answers: `canRoll` must hold at each call, and the state is
updated by `cost`, only along the answers that `allows` admits. -/
def IsRollBoundUnder {σ : Type w} (x : FreeM P α) (b : σ) (canRoll : P.A → σ → Prop)
    (cost : P.A → σ → σ) (allows : (a : P.A) → P.B a → Prop) : Prop :=
  wpFold (OpSpec.rollUnder canRoll cost allows) x (fun _ _ => True) b

@[simp]
theorem isRollBoundUnder_pure {σ : Type w} (a : α) (b : σ) (canRoll : P.A → σ → Prop)
    (cost : P.A → σ → σ) : IsRollBoundUnder (pure a : FreeM P α) b canRoll cost allows :=
  trivial

@[freeM_unfold]
theorem isRollBoundUnder_liftBind_iff {σ : Type w} (a : P.A) (r : P.B a → FreeM P α) (b : σ)
    (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) :
    IsRollBoundUnder (FreeM.liftBind a r) b canRoll cost allows ↔
      canRoll a b ∧ ∀ y, allows a y → IsRollBoundUnder (r y) (cost a b) canRoll cost allows :=
  Iff.rfl

/-- With every answer allowed, the restricted roll bound is the roll bound. -/
theorem isRollBoundUnder_true_iff {σ : Type w} (x : FreeM P α) (b : σ)
    (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) :
    IsRollBoundUnder x b canRoll cost (fun _ _ => True) ↔ IsRollBound x b canRoll cost := by
  rw [isRollBound_iff_wpFold, IsRollBoundUnder, OpSpec.rollUnder_true]

/-- Allowing fewer answers keeps a roll bound. -/
theorem IsRollBoundUnder.mono_allows {σ : Type w} {x : FreeM P α} {b : σ}
    {canRoll : P.A → σ → Prop} {cost : P.A → σ → σ}
    (h : IsRollBoundUnder x b canRoll cost allows) (hle : ∀ a y, allows' a y → allows a y) :
    IsRollBoundUnder x b canRoll cost allows' := by
  induction x using FreeM.rec generalizing b with
  | pure a => trivial
  | liftBind a r ih => exact ⟨h.1, fun y hy => ih y (h.2 y (hle a y hy))⟩

/-- A roll bound holds under every restriction of the answers. -/
theorem IsRollBound.under {σ : Type w} {x : FreeM P α} {b : σ} {canRoll : P.A → σ → Prop}
    {cost : P.A → σ → σ} (h : IsRollBound x b canRoll cost)
    (allows : (a : P.A) → P.B a → Prop) : IsRollBoundUnder x b canRoll cost allows :=
  ((isRollBoundUnder_true_iff x b canRoll cost).2 h).mono_allows fun _ _ _ => trivial

/-- The roll bound along allowed answers is the roll bound of the restricted program. -/
theorem isRollBoundUnder_iff_restrict {σ : Type w} (x : FreeM P α) (b : σ)
    (canRoll : P.A → σ → Prop) (cost : P.A → σ → σ) :
    IsRollBoundUnder x b canRoll cost allows ↔ (x.restrict allows).IsRollBound b canRoll cost := by
  induction x using FreeM.rec generalizing b with
  | pure a => exact Iff.rfl
  | liftBind a r ih =>
    exact and_congr_right fun _ =>
      ⟨fun h y => (ih y.val _).1 (h y.val y.property), fun h y hy => (ih y _).2 (h ⟨y, hy⟩)⟩

variable [Add ω] [LE ω] [Zero ω] {c : P.A → ω} {B s : ω}

/-- `x.IsChargeBoundUnder c allows B s`: with `s` already spent, every call of `x` keeps the amount
spent at most `B`, and every leaf is reached within `B`, along the answers that `allows` admits. -/
def IsChargeBoundUnder (x : FreeM P α) (c : P.A → ω) (allows : (a : P.A) → P.B a → Prop) (B : ω)
    (spent : ω := 0) : Prop :=
  wpFold (OpSpec.budgetUnder c allows B) x (fun _ s => s ≤ B) spent

@[simp, freeM_unfold]
theorem isChargeBoundUnder_pure_iff (a : α) :
    IsChargeBoundUnder (pure a : FreeM P α) c allows B s ↔ s ≤ B :=
  Iff.rfl

@[freeM_unfold]
theorem isChargeBoundUnder_liftBind_iff (a : P.A) (r : P.B a → FreeM P α) :
    IsChargeBoundUnder (FreeM.liftBind a r) c allows B s ↔
      s + c a ≤ B ∧ ∀ b, allows a b → IsChargeBoundUnder (r b) c allows B (s + c a) :=
  Iff.rfl

@[simp]
theorem isChargeBoundUnder_lift_bind_iff (a : P.A) (r : P.B a → FreeM P α) :
    IsChargeBoundUnder ((FreeM.lift a).bind (α := no_index (P.B a)) r) c allows B s ↔
      s + c a ≤ B ∧ ∀ b, allows a b → IsChargeBoundUnder (r b) c allows B (s + c a) :=
  Iff.rfl

/-- With every answer allowed, the restricted charge bound is the charge bound. -/
theorem isChargeBoundUnder_true_iff (x : FreeM P α) :
    IsChargeBoundUnder x c (fun _ _ => True) B s ↔ IsChargeBound x c B s := by
  rw [IsChargeBoundUnder, OpSpec.budgetUnder_true]
  rfl

/-- The budget along allowed answers is the budget of the restricted program. -/
theorem isChargeBoundUnder_iff_restrict (x : FreeM P α) :
    IsChargeBoundUnder x c allows B s ↔ (x.restrict allows).IsChargeBound c B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Iff.rfl
  | liftBind a r ih =>
    exact and_congr_right fun _ =>
      ⟨fun h b => (ih b.val).1 (h b.val b.property), fun h b hb => (ih b).2 (h ⟨b, hb⟩)⟩

/-- Restricted charge bounds push forward along monotone additive maps. -/
theorem IsChargeBoundUnder.map {ω : Type w} {ω' : Type w'} [AddZeroClass ω] [Preorder ω]
    [AddZeroClass ω'] [Preorder ω'] {c : P.A → ω} {B s : ω} {x : FreeM P α} (φ : ω →+o ω')
    (h : IsChargeBoundUnder x c allows B s) :
    IsChargeBoundUnder x (φ ∘ c) allows (φ B) (φ s) :=
  (isChargeBoundUnder_iff_restrict x).2 (((isChargeBoundUnder_iff_restrict x).1 h).map φ)

/-- Natural-number budgets along allowed answers as budgets in any ordered semiring of
characteristic zero, such as `ℕ∞`: the restricted form of `isChargeBound_natCast_iff`. -/
theorem isChargeBoundUnder_natCast_iff {R : Type w'} [AddMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [CharZero R] {x : FreeM P α} {c : P.A → ℕ} {n s : ℕ} :
    IsChargeBoundUnder x (fun a => (c a : R)) allows n s ↔ IsChargeBoundUnder x c allows n s := by
  rw [isChargeBoundUnder_iff_restrict, isChargeBoundUnder_iff_restrict]
  exact isChargeBound_natCast_iff

/-- A charge bound holds under every restriction of the answers. -/
theorem IsChargeBound.under {x : FreeM P α} (h : IsChargeBound x c B s)
    (allows : (a : P.A) → P.B a → Prop) : IsChargeBoundUnder x c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h
  | liftBind a r ih => exact ⟨h.1, fun b _ => ih b (h.2 b)⟩

/-- Allowing fewer answers keeps a program within budget. -/
theorem IsChargeBoundUnder.mono_allows {x : FreeM P α} (h : IsChargeBoundUnder x c allows B s)
    (hle : ∀ a b, allows' a b → allows a b) : IsChargeBoundUnder x c allows' B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h
  | liftBind a r ih => exact ⟨h.1, fun b hb => ih b (h.2 b (hle a b hb))⟩

/-- `isChargeBoundUnder_lift_bind_iff` when results and directions share a universe. -/
theorem isChargeBoundUnder_lift_bind_iff' {α : Type uB} (a : P.A) (r : P.B a → FreeM P α) :
    IsChargeBoundUnder (Bind.bind (α := no_index (P.B a)) (FreeM.lift a) r) c allows B s ↔
      s + c a ≤ B ∧ ∀ b, allows a b → IsChargeBoundUnder (r b) c allows B (s + c a) :=
  Iff.rfl

@[simp]
theorem isChargeBoundUnder_lift_iff (a : P.A) :
    IsChargeBoundUnder (α := no_index (P.B a)) (FreeM.lift a) c allows B s ↔ s + c a ≤ B :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => h⟩⟩

/-- Sequencing, exactly: the continuation starts from whatever amount each allowed branch of `x`
has spent. -/
theorem isChargeBoundUnder_bind_iff {γ : Type v'} (x : FreeM P α) (f : α → FreeM P γ) :
    IsChargeBoundUnder (FreeM.bind x f) c allows B s ↔
      wpFold (OpSpec.budgetUnder c allows B) x
        (fun a s' => IsChargeBoundUnder (f a) c allows B s') s := by
  unfold IsChargeBoundUnder
  rw [wpFold_bind']

@[simp]
theorem isChargeBoundUnder_bind_iff' (x : FreeM P α) (f : α → FreeM P β) :
    IsChargeBoundUnder (x >>= f) c allows B s ↔
      wpFold (OpSpec.budgetUnder c allows B) x
        (fun a s' => IsChargeBoundUnder (f a) c allows B s') s :=
  isChargeBoundUnder_bind_iff x f

@[simp]
theorem isChargeBoundUnder_ite (p : Prop) [Decidable p] (x y : FreeM P α) :
    IsChargeBoundUnder (if p then x else y) c allows B s ↔
      if p then IsChargeBoundUnder x c allows B s else IsChargeBoundUnder y c allows B s := by
  split <;> rfl

@[simp]
theorem isChargeBoundUnder_map_iff {γ : Type v'} (f : α → γ) (x : FreeM P α) :
    IsChargeBoundUnder (FreeM.map f x) c allows B s ↔ IsChargeBoundUnder x c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact Iff.rfl
  | liftBind a r ih =>
    exact and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun _ => ih b

@[simp]
theorem isChargeBoundUnder_map_iff' (f : α → β) (x : FreeM P α) :
    IsChargeBoundUnder (f <$> x) c allows B s ↔ IsChargeBoundUnder x c allows B s :=
  isChargeBoundUnder_map_iff f x

end Under

section OrderedUnder

variable [Add ω] [Zero ω] [Preorder ω] {c : P.A → ω} {B B' s s' : ω}
  {allows : (a : P.A) → P.B a → Prop}

/-- A larger budget keeps a program within budget. -/
theorem IsChargeBoundUnder.mono {x : FreeM P α} (h : IsChargeBoundUnder x c allows B s)
    (hB : B ≤ B') : IsChargeBoundUnder x c allows B' s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h.trans hB
  | liftBind a r ih => exact ⟨h.1.trans hB, fun b hb => ih b (h.2 b hb)⟩

/-- **Sequencing along a demonic postcondition.** If `x` stays within `L ≤ B`, every result `x` can
return along allowed answers satisfies `post`, and from any amount at most `L` each continuation at
such a result stays within `B`, then `x >>= f` stays within `B`. -/
theorem IsChargeBoundUnder.bind_of_le {γ : Type v'} {x : FreeM P α} {f : α → FreeM P γ} {L : ω}
    {post : α → Prop} (hx : IsChargeBoundUnder x c allows L s)
    (hpost : wpFold (OpSpec.demonicUnder allows) x post) (hL : L ≤ B)
    (hf : ∀ a, post a → ∀ s', s' ≤ L → IsChargeBoundUnder (f a) c allows B s') :
    IsChargeBoundUnder (FreeM.bind x f) c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hf a hpost s hx
  | liftBind a r ih => exact ⟨hx.1.trans hL, fun b hb => ih b (hx.2 b hb) (hpost b hb)⟩

/-- Starting from less spent keeps a program within budget. -/
theorem IsChargeBoundUnder.mono_spent [AddRightMono ω] {x : FreeM P α}
    (h : IsChargeBoundUnder x c allows B s) (hs : s' ≤ s) : IsChargeBoundUnder x c allows B s' := by
  induction x using FreeM.rec generalizing s s' with
  | pure a => exact hs.trans h
  | liftBind a r ih =>
    have hs' : s' + c a ≤ s + c a := by gcongr
    exact ⟨hs'.trans h.1, fun b hb => ih b (h.2 b hb) hs'⟩

/-- Cheaper calls keep a program within budget along allowed answers: the restricted form of
`IsChargeBound.mono_charge`. -/
theorem IsChargeBoundUnder.mono_charge [AddLeftMono ω] [AddRightMono ω] {c' : P.A → ω}
    {x : FreeM P α} (h : IsChargeBoundUnder x c allows B s) (hc : ∀ a, c' a ≤ c a) :
    IsChargeBoundUnder x c' allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact h
  | liftBind a r ih =>
    have hs : s + c' a ≤ s + c a := by gcongr; exact hc a
    exact ⟨hs.trans h.1, fun b hb => (ih b (h.2 b hb)).mono_spent hs⟩

end OrderedUnder

section ShiftUnder

variable [AddSemigroup ω] [Zero ω] [Preorder ω] [AddLeftMono ω] {c : P.A → ω} {B s : ω}
  {allows : (a : P.A) → P.B a → Prop}

/-- Shifting the spent amount shifts the budget. -/
theorem IsChargeBoundUnder.add_left {x : FreeM P α} (h : IsChargeBoundUnder x c allows B s)
    (t : ω) : IsChargeBoundUnder x c allows (t + B) (t + s) := by
  induction x using FreeM.rec generalizing s with
  | pure a => change t + s ≤ t + B; gcongr; exact h
  | liftBind a r ih =>
    refine ⟨?_, fun b hb => ?_⟩
    · rw [add_assoc]; gcongr; exact h.1
    · rw [add_assoc]; exact ih b (h.2 b hb)

end ShiftUnder

/-- **Budgets add under sequencing, along allowed answers.** Every result `x` can return along them
satisfies `post`, and each continuation at such a result has its own budget. -/
theorem IsChargeBoundUnder.bind_of_wpFold [AddMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω]
    [AddLeftMono ω] [AddRightMono ω] {c : P.A → ω} {B₁ B₂ s : ω} {allows : (a : P.A) → P.B a → Prop}
    {γ : Type v'} {x : FreeM P α} {f : α → FreeM P γ} {post : α → Prop}
    (hx : IsChargeBoundUnder x c allows B₁ s) (hpost : wpFold (OpSpec.demonicUnder allows) x post)
    (hf : ∀ a, post a → IsChargeBoundUnder (f a) c allows B₂) :
    IsChargeBoundUnder (FreeM.bind x f) c allows (B₁ + B₂) s := by
  refine hx.bind_of_le hpost le_self_add fun a ha s' hs' => ?_
  have := (hf a ha).add_left s'
  rw [add_zero] at this
  exact this.mono (by gcongr)

section HandlerUnder

variable [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω] {c : P.A → ω} {B s : ω}
  {allows : (a : P.A) → P.B a → Prop}

/-- **Transfer through a free handler with restricted answers.** If each implementation stays
within its call's charge along the target's allowed answers, and every result it can return along
those answers is an allowed source answer, then simulating a program within `B` along the source's
allowed answers stays within `B` along the target's. -/
theorem IsChargeBoundUnder.liftM {Q : PFunctor.{uA₂, uB₂}} {γ : Type uB}
    (handler : (a : P.A) → FreeM Q (P.B a)) {d : Q.A → ω} {allowsQ : (q : Q.A) → Q.B q → Prop}
    (hstep : ∀ a, IsChargeBoundUnder (handler a) d allowsQ (c a))
    (hout : ∀ a, wpFold (OpSpec.demonicUnder allowsQ) (handler a) (allows a))
    {x : FreeM P γ} (hx : IsChargeBoundUnder x c allows B s) :
    IsChargeBoundUnder (x.liftM handler) d allowsQ B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact hx
  | liftBind a r ih =>
    change IsChargeBoundUnder (FreeM.bind (handler a) fun b => (r b).liftM handler) d allowsQ B s
    have hh := (hstep a).add_left s
    rw [add_zero] at hh
    exact hh.bind_of_le (hout a) hx.1 fun b hb s' hs' => (ih b (hx.2 b hb)).mono_spent hs'

end HandlerUnder

section CanonicalUnder

variable [Add ω] [Zero ω] [Preorder ω] [CanonicallyOrderedAdd ω] {c : P.A → ω} {B s : ω}
  {allows : (a : P.A) → P.B a → Prop}

/-- A restricted charge bound in spent-amount form is a restricted roll bound whose state is the
amount spent. -/
theorem isChargeBoundUnder_iff_isRollBoundUnder (x : FreeM P α) :
    IsChargeBoundUnder x c allows B s ↔
      s ≤ B ∧ IsRollBoundUnder x s (fun a t => t + c a ≤ B) (fun a t => t + c a) allows := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | liftBind a r ih =>
    rw [isChargeBoundUnder_liftBind_iff, isRollBoundUnder_liftBind_iff]
    simp only [ih]
    exact ⟨fun h => ⟨le_self_add.trans h.1, h.1, fun b hb => (h.2 b hb).2⟩,
      fun h => ⟨h.2.1, fun b hb => ⟨h.2.1, h.2.2 b hb⟩⟩⟩

/-- In a canonically ordered cost type, a program within budget along allowed answers has spent at
most its budget. -/
theorem IsChargeBoundUnder.spent_le {x : FreeM P α} (h : IsChargeBoundUnder x c allows B s) :
    s ≤ B :=
  ((isChargeBoundUnder_iff_isRollBoundUnder x).1 h).1

/-- **A bound along allowed answers on a sequence bounds its first part.** -/
theorem IsChargeBoundUnder.of_bind_left {β : Type v'} {x : FreeM P α} {f : α → FreeM P β}
    (h : IsChargeBoundUnder (FreeM.bind x f) c allows B s) : IsChargeBoundUnder x c allows B s := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact IsChargeBoundUnder.spent_le (x := f a) h
  | liftBind a r ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩

end CanonicalUnder

end FreeM

end PFunctor

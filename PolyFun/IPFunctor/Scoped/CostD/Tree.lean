/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import PolyFun.PFunctor.Free.Cost.Value

/-!
# Ticked programs

The evaluator of the cost language D returns a free program whose calls are the calls of an
interface `P` and ticks. A tick carries the amount it charges in a cost codomain `ω`. The ticks
are the calls of the linear polynomial functor `PFunctor.linear ω`: a tick at `w` has one answer.
A ticked program is a free program over `Ticked P ω = P + PFunctor.linear ω`.

## Main definitions

* `Ticked`, `tick`, `call`: the interface of ticked programs, a tick and a call of `P`.
* `erase`: the program with its ticks removed, the fold of the handler that keeps the calls of
  `P` and answers each tick at once.
* `cost`: the worst-case cost (`PFunctor.FreeM.cost`), with a call of `P` at `a` charged `q a`
  and a tick charged its amount.
* `costWith`: the worst-case cost when each leaf `a` costs `k a` in addition
  (`PFunctor.FreeM.costWith`).

## Main statements

* `erase_pure`, `erase_bind`, `erase_tick`, `erase_call`: `erase` is a monad morphism that
  removes ticks and keeps calls.
* `cost_pure`, `cost_tick_bind`: a leaf costs nothing, and a tick adds its amount.
* `cost_bind`: the cost of a sequence is the cost of its first part, with each leaf charged the
  cost of its continuation.
* `cost_call_bind`: a call adds its charge to the worst continuation.
* `costWith_le_cost_add`, `cost_bind_le`: the leaf costs split off, in an ordered monoid.
* `cost_erase_le`, `costUnder_erase_le`: the calls of a ticked program cost no more than the
  program, in a monoid whose least element is zero. At charge one the left side counts the calls.

## Implementation notes

The definitions are exposed: `erase`, `tick` and `call` reduce on `pure` and on a call, and
the evaluator of D is related to its denotation through these reductions.
-/

public section

universe u

namespace IPFunctor.CostD

open PFunctor

/-- The interface of ticked programs: the calls of `P` and the ticks, each tick carrying the
amount it charges. -/
abbrev Ticked (P : PFunctor.{u, u}) (ω : Type u) : PFunctor.{u, u} := P + PFunctor.linear ω

variable {P : PFunctor.{u, u}} {ω : Type u} {α β : Type u}

/-- A tick of amount `w`. -/
@[expose] def tick (w : ω) : PFunctor.FreeM (Ticked P ω) PUnit :=
  PFunctor.FreeM.lift (P := Ticked P ω) (Sum.inr w)

/-- A call of `P` at `a` in a ticked program. -/
@[expose] def call (a : P.A) : PFunctor.FreeM (Ticked P ω) (P.B a) :=
  PFunctor.FreeM.lift (P := Ticked P ω) (Sum.inl a)

/-- The handler that keeps the calls of `P` and answers each tick at once. -/
@[expose] def eraseHandler : (a : (Ticked P ω).A) → PFunctor.FreeM P ((Ticked P ω).B a)
  | .inl a => PFunctor.FreeM.lift a
  | .inr _ => pure PUnit.unit

/-- A ticked program with its ticks removed. -/
@[expose] def erase (x : PFunctor.FreeM (Ticked P ω) α) : PFunctor.FreeM P α :=
  x.liftM eraseHandler

/-- Unfolding lemma of `erase` at a leaf. -/
@[simp] theorem erase_pure (a : α) :
    erase (pure a : PFunctor.FreeM (Ticked P ω) α) = pure a := rfl

/-- `erase` commutes with bind. -/
@[simp] theorem erase_bind (x : PFunctor.FreeM (Ticked P ω) α)
    (f : α → PFunctor.FreeM (Ticked P ω) β) :
    erase (x >>= f) = erase x >>= fun a => erase (f a) :=
  PFunctor.FreeM.liftM_bind _ _ _

/-- Unfolding lemma of `erase` at a tick: the tick is answered at once. -/
@[simp] theorem erase_tick (w : ω) : erase (tick (P := P) w) = pure PUnit.unit := rfl

/-- Unfolding lemma of `erase` at a call: the call is kept. -/
@[simp] theorem erase_call (a : P.A) :
    erase (call (ω := ω) a) = PFunctor.FreeM.lift a := rfl

/-- The worst-case cost of a ticked program: a call of `P` at `a` costs `q a`, and a tick costs
its amount. -/
@[expose] noncomputable def cost [Add ω] [Zero ω] [CompleteLattice ω] (q : P.A → ω)
    (x : PFunctor.FreeM (Ticked P ω) α) : ω :=
  PFunctor.FreeM.cost (Sum.elim q id) x

/-- The worst-case cost of a ticked program when each leaf `a` costs `k a` in addition to the
calls and the ticks on the way to it. -/
@[expose] noncomputable def costWith [Add ω] [CompleteLattice ω] (q : P.A → ω)
    (x : PFunctor.FreeM (Ticked P ω) α) (k : α → ω) : ω :=
  PFunctor.FreeM.costWith (Sum.elim q id) x k

section CostWith

variable [Add ω] [CompleteLattice ω] (q : P.A → ω)

/-- Unfolding lemma of `costWith` at a leaf. -/
@[simp] theorem costWith_pure (a : α) (k : α → ω) :
    costWith q (pure a : PFunctor.FreeM (Ticked P ω) α) k = k a := rfl

/-- The cost-to-go of a sequence: each leaf of `x` is charged the cost-to-go of its
continuation. -/
@[simp] theorem costWith_bind (x : PFunctor.FreeM (Ticked P ω) α)
    (f : α → PFunctor.FreeM (Ticked P ω) β) (k : β → ω) :
    costWith q (x >>= f) k = costWith q x fun a => costWith q (f a) k :=
  PFunctor.FreeM.costWith_bind' x f k

/-- A tick of amount `w` followed by `f` adds `w` to the cost-to-go of `f`: the case of
`PFunctor.FreeM.costWith_liftBind_const` at a tick. -/
theorem costWith_tick_bind (w : ω) (f : PUnit → PFunctor.FreeM (Ticked P ω) α)
    (k : α → ω) : costWith q (tick w >>= f) k = w + costWith q (f PUnit.unit) k :=
  haveI : Nonempty ((Ticked P ω).B (Sum.inr w)) := ⟨PUnit.unit⟩
  PFunctor.FreeM.costWith_liftBind_const (P := Ticked P ω) (c := Sum.elim q id) (Sum.inr w)
    (f PUnit.unit) k

/-- A tick of amount `w` adds `w` to the cost of the leaf. -/
@[simp] theorem costWith_tick (w : ω) (k : PUnit → ω) :
    costWith q (tick (P := P) w) k = w + k PUnit.unit :=
  costWith_tick_bind q w pure k

/-- A call of `P` at `a` costs `q a` plus the worst leaf cost over the answers. -/
@[simp] theorem costWith_call (a : P.A) (k : P.B a → ω) :
    costWith (α := no_index (P.B a)) q (call (ω := ω) a) k = q a + ⨆ b, k b := rfl

/-- A call of `P` at `a` followed by `f` costs `q a` plus the worst cost-to-go of `f` over the
answers. -/
theorem costWith_call_bind (a : P.A) (f : P.B a → PFunctor.FreeM (Ticked P ω) α) (k : α → ω) :
    costWith q (call a >>= f) k = q a + ⨆ b, costWith q (f b) k := rfl

end CostWith

section Cost

variable [Add ω] [Zero ω] [CompleteLattice ω] (q : P.A → ω)

/-- The cost is the cost-to-go with free leaves. -/
theorem cost_eq_costWith (x : PFunctor.FreeM (Ticked P ω) α) :
    cost q x = costWith q x fun _ => 0 := rfl

/-- Unfolding lemma of `cost` at a leaf. -/
@[simp] theorem cost_pure (a : α) : cost q (pure a : PFunctor.FreeM (Ticked P ω) α) = 0 := rfl

/-- The cost of a sequence: each leaf of `x` is charged the cost of its continuation. -/
@[simp] theorem cost_bind (x : PFunctor.FreeM (Ticked P ω) α)
    (f : α → PFunctor.FreeM (Ticked P ω) β) :
    cost q (x >>= f) = costWith q x fun a => cost q (f a) :=
  costWith_bind q x f _

/-- A tick of amount `w` followed by `f` costs `w` plus the cost of `f`. -/
theorem cost_tick_bind (w : ω) (f : PUnit → PFunctor.FreeM (Ticked P ω) α) :
    cost q (tick w >>= f) = w + cost q (f PUnit.unit) :=
  costWith_tick_bind q w f _

/-- A call of `P` at `a` followed by `f` costs `q a` plus the worst cost of `f` over the
answers. -/
theorem cost_call_bind (a : P.A) (f : P.B a → PFunctor.FreeM (Ticked P ω) α) :
    cost q (call a >>= f) = q a + ⨆ b, cost q (f b) := rfl

end Cost

section Ordered

variable [AddMonoid ω] [CompleteLattice ω] [AddLeftMono ω] (q : P.A → ω)

/-- The cost-to-go is monotone in the leaf costs. -/
@[gcongr] theorem costWith_mono (x : PFunctor.FreeM (Ticked P ω) α) {k k' : α → ω}
    (hk : k ≤ k') : costWith q x k ≤ costWith q x k' :=
  PFunctor.FreeM.costWith_mono x hk

variable [AddRightMono ω]

/-- The leaf costs split off: the cost-to-go is at most the cost plus the largest leaf cost. -/
theorem costWith_le_cost_add (x : PFunctor.FreeM (Ticked P ω) α) (k : α → ω) :
    costWith q x k ≤ cost q x + ⨆ a, k a :=
  PFunctor.FreeM.costWith_le_cost_add x k

/-- The cost of a sequence is at most the cost of the first part plus the worst continuation. -/
theorem cost_bind_le (x : PFunctor.FreeM (Ticked P ω) α)
    (f : α → PFunctor.FreeM (Ticked P ω) β) :
    cost q (x >>= f) ≤ cost q x + ⨆ a, cost q (f a) :=
  cost_bind q x f ▸ costWith_le_cost_add q x _

end Ordered

/-- A call of `P` at `a` costs `q a`, where the least cost is zero. -/
@[simp] theorem cost_call [AddMonoid ω] [CompleteLattice ω] [CanonicallyOrderedAdd ω]
    (q : P.A → ω) (a : P.A) : cost (α := no_index (P.B a)) q (call (ω := ω) a) = q a :=
  PFunctor.FreeM.cost_lift (P := Ticked P ω) (c := Sum.elim q id) (Sum.inl a)

section Erase

variable [AddMonoid ω] [CompleteLattice ω] [CanonicallyOrderedAdd ω] [AddLeftMono ω]
  [AddRightMono ω] {c q : P.A → ω}

/-- **Calls cost no more than the program.** Without its ticks, a ticked program costs at most what
it costs with them, for any charge `c` of the calls that the price `q` covers. At `c = 1` the left
side is the number of calls on the worst branch. -/
theorem cost_erase_le (hc : c ≤ q) (x : PFunctor.FreeM (Ticked P ω) α) :
    PFunctor.FreeM.cost c (erase x) ≤ cost q x := by
  refine (PFunctor.FreeM.cost_liftM_le c eraseHandler x).trans (PFunctor.FreeM.cost_mono ?_ x)
  rintro (a | w)
  · exact (PFunctor.FreeM.cost_lift a).trans_le (hc a)
  · exact zero_le

/-- `cost_erase_le` over the allowed answers of the calls. -/
theorem costUnder_erase_le (hc : c ≤ q) (allows : (a : P.A) → P.B a → Prop)
    (x : PFunctor.FreeM (Ticked P ω) α) :
    PFunctor.FreeM.costUnder c allows (erase x) ≤
      PFunctor.FreeM.costUnder (Sum.elim q id) (allowsLeft allows) x := by
  induction x using PFunctor.FreeM.rec with
  | pure a => exact le_rfl
  | liftBind a r ih =>
    rcases a with a | w
    · rw [PFunctor.FreeM.costUnder_liftBind]
      exact add_le_add (hc a) (iSup₂_mono fun b _ => ih b)
    · rw [PFunctor.FreeM.costUnder_liftBind]
      exact (ih PUnit.unit).trans ((le_iSup₂ (f := fun b (_ : allowsLeft allows (Sum.inr w) b) =>
        PFunctor.FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (r b))
        PUnit.unit trivial).trans le_add_self)

end Erase

end IPFunctor.CostD

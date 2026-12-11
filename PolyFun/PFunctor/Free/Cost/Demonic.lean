/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Support

/-!
# Budgets read demonically

A budget along allowed answers, `FreeM.IsChargeBoundUnder x c allows B s`, constrains every
allowed branch of `x`. This file reads it as a demonic postcondition over the results of a first
part. With a canonical order, the amount spent only grows along a branch, so a budget fold that
ends in a postcondition `post a s'` gives, at every result `a` that `x` returns along allowed
answers, some amount `s' ≥ s` with `post a s'` (`FreeM.wpFold_demonicUnder_of_budgetUnder`). For a
sequence, this gives a budget for the continuation at every such result, from the amount spent at
the start (`FreeM.IsChargeBoundUnder.wpFold_demonicUnder_bind`). With the budget on the first part
(`FreeM.IsChargeBoundUnder.of_bind_left`) and the conjunction of demonic postconditions
(`FreeM.wpFold_demonicUnder_and`), a budget threads a demonic postcondition through the sequence
(`FreeM.IsChargeBoundUnder.wpFold_demonicUnder_bind_of`).

## Main statements

* `PFunctor.FreeM.wpFold_demonicUnder_of_budgetUnder`: the budget fold gives a demonic
  postcondition with a larger amount spent.
* `PFunctor.FreeM.IsChargeBoundUnder.wpFold_demonicUnder_bind`: a budget on a sequence bounds its
  continuation at every allowed result of its first part.
* `PFunctor.FreeM.IsChargeBoundUnder.wpFold_demonicUnder_bind_of`: a budget threads a demonic
  postcondition through a sequence.
-/

@[expose] public section

universe uA uB v v' w

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {ω : Type w}
  {allows : (a : P.A) → P.B a → Prop}

section Canonical

variable [Add ω] [Preorder ω] [CanonicallyOrderedAdd ω] {c : P.A → ω} {B s : ω}

/-- The budget fold, read demonically: at every result that `x` returns along allowed answers,
the postcondition holds at some amount spent at least the starting amount `s`. -/
theorem wpFold_demonicUnder_of_budgetUnder {x : FreeM P α} {post : α → ω → Prop}
    (h : wpFold (OpSpec.budgetUnder c allows B) x post s) :
    wpFold (OpSpec.demonicUnder allows) x fun a => ∃ s', s ≤ s' ∧ post a s' := by
  induction x using FreeM.rec generalizing s with
  | pure a => exact ⟨s, le_rfl, h⟩
  | liftBind a r ih =>
    refine fun b hb => wpFold_mono (OpSpec.demonicUnder_mono allows) _ ?_ (ih b (h.2 b hb))
    rintro a' ⟨s', hs', hpost⟩
    exact ⟨s', le_self_add.trans hs', hpost⟩

/-- **A budget on a sequence bounds its continuation** at every result that the first part
returns along allowed answers, from the amount spent at the start. -/
theorem IsChargeBoundUnder.wpFold_demonicUnder_bind [Zero ω] [AddRightMono ω] {γ : Type v'}
    {x : FreeM P α} {f : α → FreeM P γ} (h : IsChargeBoundUnder (FreeM.bind x f) c allows B s) :
    wpFold (OpSpec.demonicUnder allows) x fun a => IsChargeBoundUnder (f a) c allows B s :=
  wpFold_mono (OpSpec.demonicUnder_mono allows) _
    (fun _ ⟨_, hs, hf⟩ => IsChargeBoundUnder.mono_spent hf hs)
    (wpFold_demonicUnder_of_budgetUnder ((isChargeBoundUnder_bind_iff x f).1 h))

/-- **A budget threads through a sequence.** Within a budget on `x` followed by `f`, if the budget
on `x` gives a demonic postcondition `inv` on its results, and at each result `a` satisfying `inv`
the budget on `f a` gives `post`, then the sequence satisfies `post` along allowed answers. -/
theorem IsChargeBoundUnder.wpFold_demonicUnder_bind_of [Zero ω] [AddRightMono ω] {γ : Type v'}
    {x : FreeM P α} {f : α → FreeM P γ} {inv : α → Prop} {post : γ → Prop}
    (h : IsChargeBoundUnder (FreeM.bind x f) c allows B s)
    (hx : IsChargeBoundUnder x c allows B s → wpFold (OpSpec.demonicUnder allows) x inv)
    (hf : ∀ a, inv a → IsChargeBoundUnder (f a) c allows B s →
      wpFold (OpSpec.demonicUnder allows) (f a) post) :
    wpFold (OpSpec.demonicUnder allows) (FreeM.bind x f) post := by
  rw [wpFold_bind']
  exact wpFold_mono (OpSpec.demonicUnder_mono allows) _ (fun a ha => hf a ha.1 ha.2)
    (wpFold_demonicUnder_and.2 ⟨hx h.of_bind_left, h.wpFold_demonicUnder_bind⟩)

end Canonical

end PFunctor.FreeM

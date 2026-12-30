/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.ITree.Bisim.Equiv
public import PolyFun.ITree.WP.Basic

/-!
# Weakest preconditions are invariant under weak bisimulation

For a monotone `Φ`, the total and partial readings of `PolyFun.ITree.WP.Basic` read a silent step
as its continuation. They therefore cannot tell trees apart by their silent steps. They are
invariant under finite stripping of silent steps (`ITree.TauSteps.wpTotal_eq`) and under weak
bisimulation. The relational form compares trees with different return types: `t ≈[RR] s` and
postconditions related along `RR` give `wp t post ≤ wp s post'` (`ITree.WeakBisimRel.wpTotal_le`,
`ITree.WeakBisimRel.wpPartial_le`).

Silent divergence is respected. For a monotone `Φ`, a tree weakly bisimilar to `ITree.diverge`
has the readings `⊥` and `⊤` of `ITree.diverge` (`ITree.WeakBisim.wpTotal_eq`,
`ITree.WeakBisim.wpPartial_eq`). Every finite stripping of silent steps from `ITree.diverge` ends
at `ITree.diverge` (`ITree.TauSteps.diverge_target_eq`).

## Main statements

All of these assume a monotone `Φ`.

* `ITree.TauSteps.wpTotal_eq`, `ITree.TauSteps.wpPartial_eq`: finitely many leading silent steps
  do not change the readings.
* `ITree.WeakBisimRel.wpTotal_le`, `ITree.WeakBisimRel.wpPartial_le`: the relational form, for
  trees with different return types.
* `ITree.WeakBisim.wpTotal_eq`, `ITree.WeakBisim.wpPartial_eq`: weakly bisimilar trees have the
  same readings.
-/

@[expose] public section

universe uA uB uα uβ w

namespace ITree

open PFunctor

variable {F : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} {l : Type w} [CompleteLattice l]
  {Φ : OpSpec F l}

/-- Stripping finitely many leading silent steps preserves the total reading for a monotone spec. -/
theorem TauSteps.wpTotal_eq (hΦ : Φ.Monotone) {post : α → l} {t t' : ITree F α}
    (h : TauSteps t t') : wpTotal Φ t post = wpTotal Φ t' post := by
  induction h with
  | refl => rfl
  | step c ht _ ih => rw [eq_step_of_dest ht, wpTotal_step hΦ, ih]

/-- Stripping finitely many leading silent steps preserves the partial reading for a monotone
spec. -/
theorem TauSteps.wpPartial_eq (hΦ : Φ.Monotone) {post : α → l} {t t' : ITree F α}
    (h : TauSteps t t') : wpPartial Φ t post = wpPartial Φ t' post := by
  induction h with
  | refl => rfl
  | step c ht _ ih => rw [eq_step_of_dest ht, wpPartial_step hΦ, ih]

section Rel

variable (hΦ : Φ.Monotone) {RR : α → β → Prop} {post : α → l} {post' : β → l}
  (hpost : ∀ a b, RR a b → post a ≤ post' b)
include hΦ hpost

/-- Total correctness transfers along a relational weak bisimulation whose related return values
have related postconditions. -/
theorem WeakBisimRel.wpTotal_le {t : ITree F α} {s : ITree F β} (h : t ≈[RR] s) :
    wpTotal Φ t post ≤ wpTotal Φ s post' := by
  let X : ITree F α → l := fun t => ⨅ (s : ITree F β) (_ : t ≈[RR] s), wpTotal Φ s post'
  have hX {t s} (h : t ≈[RR] s) : X t ≤ wpTotal Φ s post' := iInf₂_le_of_le s h le_rfl
  refine (wpTotal_le_of_wpStepFun_le (X := X) (fun t => le_iInf₂ fun s h => ?_) t).trans (hX h)
  induction t using shape_cases with
  | step t =>
    rw [wpStepFun_step]
    exact hX (h.tauSteps_left (.one _ (shape'_step t)))
  | pure r =>
    rw [wpStepFun_pure]
    obtain ⟨t'', s'', ht'', hs'', hm⟩ := h.dest
    rw [TauSteps.rigid_of_pure r (shape'_pure r) ht''] at hm
    rw [TauSteps.wpTotal_eq hΦ hs'']
    cases hm with
    | pure _ r' hrr ht hs =>
      cases (shape'_pure r).symm.trans ht
      rw [eq_pure_of_dest hs, wpTotal_pure hΦ]
      exact hpost _ _ hrr
    | query _ _ _ ht | tau _ _ ht => cases ht
  | query a c =>
    rw [wpStepFun_query]
    obtain ⟨t'', s'', ht'', hs'', hm⟩ := h.dest
    rw [TauSteps.rigid_of_query a c (shape'_query a c) ht''] at hm
    rw [TauSteps.wpTotal_eq hΦ hs'']
    cases hm with
    | query _ _ c' ht hs hc =>
      cases (shape'_query a c).symm.trans ht
      rw [eq_query_of_dest hs, wpTotal_query hΦ]
      exact hΦ a fun b => hX (hc b)
    | pure _ _ _ ht | tau _ _ ht => cases ht

/-- Partial correctness transfers along a relational weak bisimulation whose related return
values have related postconditions. -/
theorem WeakBisimRel.wpPartial_le {t : ITree F α} {s : ITree F β} (h : t ≈[RR] s) :
    wpPartial Φ t post ≤ wpPartial Φ s post' :=
  -- In the order dual, the partial reading is the total reading and the two trees swap roles.
  have hdual : OpSpec.Monotone (l := lᵒᵈ) Φ := fun a _ _ h => hΦ a h
  WeakBisimRel.wpTotal_le hdual (fun b a hab => hpost a b hab) h.symm

end Rel

/-- Weakly bisimilar trees have equal total readings for a monotone spec and the same
postcondition. -/
theorem WeakBisim.wpTotal_eq (hΦ : Φ.Monotone) {post : α → l} {t s : ITree F α}
    (h : WeakBisim t s) :
    wpTotal Φ t post = wpTotal Φ s post :=
  le_antisymm (WeakBisimRel.wpTotal_le hΦ (fun _ _ (hab : _ = _) => hab ▸ le_rfl) h)
    (WeakBisimRel.wpTotal_le hΦ (fun _ _ (hab : _ = _) => hab ▸ le_rfl) h.symm)

/-- Weakly bisimilar trees have equal partial readings for a monotone spec and the same
postcondition. -/
theorem WeakBisim.wpPartial_eq (hΦ : Φ.Monotone) {post : α → l} {t s : ITree F α}
    (h : WeakBisim t s) :
    wpPartial Φ t post = wpPartial Φ s post :=
  le_antisymm (WeakBisimRel.wpPartial_le hΦ (fun _ _ (hab : _ = _) => hab ▸ le_rfl) h)
    (WeakBisimRel.wpPartial_le hΦ (fun _ _ (hab : _ = _) => hab ▸ le_rfl) h.symm)

end ITree

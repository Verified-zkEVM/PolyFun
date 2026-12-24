/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Bisim.Defs

/-! # Equivalence laws for weak bisimulation of interaction trees

This file proves that `ITree.WeakBisim`, defined in `PolyFun/ITree/Bisim/Defs.lean`, is an
equivalence relation, and it registers the `Setoid (ITree F α)` instance that weak bisimulation
generates. It also proves the relational forms of these laws for `ITree.WeakBisimRel` and the
lemmas that move finite strippings of silent steps through a weak bisimulation.

## Main statements

* `ITree.WeakBisim.refl`, `ITree.WeakBisim.symm`, `ITree.WeakBisim.trans`,
  `ITree.WeakBisim.equivalence`: weak bisimulation is an equivalence relation.
* `ITree.WeakBisimRel.comp`: relational weak bisimulations compose through an intermediate
  return type. This is the relational form of transitivity.
* `ITree.WeakBisim.pure_not_diverge`: a tree that returns is not weakly bisimilar to silent
  divergence.
* `ITree.TauSteps.diverge_target_eq`: every finite stripping of silent steps from `ITree.diverge`
  ends at `ITree.diverge`.
* `ITree.WeakBisim.absorb_tauSteps_left`, `ITree.WeakBisim.absorb_tauSteps_right`,
  `ITree.WeakBisim.tauSteps_weakBisim_left`, `ITree.WeakBisim.weakBisim_of_tauSteps_right`: weak
  bisimulation absorbs a finite stripping of silent steps on either side. They correspond to the
  "tau-eutt" lemmas of the Rocq library.
* `ITree.instSetoid`: the setoid of interaction trees under weak bisimulation.
* `ITree.Bisim.toWeakBisim`: strong bisimulation implies weak bisimulation.

## Implementation notes

The proofs use the characterization of `ITree.WeakBisim` as a Tarski greatest fixed point: a pair
is weakly bisimilar if some relation `R` contains it and is closed under one-step unfolding.

* **Reflexivity**: take `R := Eq`. The closure follows from the three head cases of
  `ITree.MatchRel`.
* **Symmetry**: swap the arguments of the witness relation. The closure follows from
  `ITree.MatchRel.swap`.
* **Transitivity**: this is the hard case, proved for `ITree.WeakBisimRel` as
  `ITree.WeakBisimRel.comp`. As in the Rocq transitivity proof `eqit_trans` (Xia et al.
  [XZHHMPZ20]), it must align the heads of the two outer trees when the middle tree takes silent
  steps. The proof avoids the Paco up-to machinery: `ITree.WeakBisimRel.absorb_tauSteps_right` and
  `ITree.WeakBisimRel.tauSteps_left` move a finite stripping of silent steps through a weak
  bisimulation, which reduces transitivity to the case of aligned heads,
  `ITree.MatchRel.comp_aligned`.
-/

@[expose] public section

universe uFA uFB uα uβ uγ

namespace ITree

variable {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}

/-! ### `Bisim` is an equivalence -/

theorem Bisim.equivalence : Equivalence (Bisim (F := F) (α := α)) :=
  ⟨Bisim.refl', Bisim.symm', Bisim.trans'⟩

/-! ### Helper lemmas on `TauSteps` -/

namespace TauSteps

/-- If `t` has a pure head, then `TauSteps t t'` forces `t' = t`. -/
theorem rigid_of_pure {t t' : ITree F α} (r : α)
    (ht : shape' t = .mk (.pure r) PEmpty.elim)
    (h : TauSteps t t') : t' = t := by
  cases h with
  | refl _ => rfl
  | step c hstep _ => rw [ht] at hstep; cases hstep

/-- If `t` has a query head, then `TauSteps t t'` forces `t' = t`. -/
theorem rigid_of_query {t t' : ITree F α} (a : F.A) (c : F.B a → ITree F α)
    (ht : shape' t = .mk (.query a) c)
    (h : TauSteps t t') : t' = t := by
  cases h with
  | refl _ => rfl
  | step c' hstep _ => rw [ht] at hstep; cases hstep

/-- Determinism of τ-stripping on a step-headed tree: a stripping from
a step-headed tree either does nothing or proceeds through the unique
step continuation. -/
theorem step_cases {t t' : ITree F α} (c : PUnit.{uFB + 1} → ITree F α)
    (ht : shape' t = .mk .step c) (h : TauSteps t t') :
    t' = t ∨ TauSteps (c PUnit.unit) t' := by
  cases h with
  | refl _ => exact Or.inl rfl
  | step c' ht' hr => exact Or.inr (cont_eq ht' ht ▸ hr)

private theorem diverge_target_eq_aux {source t : ITree F α}
    (hsource : source = diverge) (h : TauSteps source t) :
    t = diverge := by
  induction h with
  | refl _ => exact hsource
  | step c hstep _ ih =>
      subst hsource
      exact ih (congrFun (cont_eq hstep shape'_diverge) _)

/-- Every finite silent stripping of `diverge` still ends at `diverge`. -/
theorem diverge_target_eq {t : ITree F α}
    (h : TauSteps (diverge (F := F) (α := α)) t) :
    t = diverge :=
  diverge_target_eq_aux rfl h

end TauSteps

/-! ### Basic relational laws -/

namespace WeakBisimRel

/-- Pure trees are relationally weakly bisimilar exactly when their return
values are related. -/
theorem pure {RR : α → β → Prop} {r : α} {s : β} (h : RR r s) :
    WeakBisimRel RR (pure (F := F) r) (pure (F := F) s) :=
  fold ⟨_, _, .refl _, .refl _, .pure r s h (shape'_pure r) (shape'_pure s)⟩

/-- Relational reflexivity, assuming the return relation is reflexive. -/
theorem refl {RR : α → α → Prop} (hRR : ∀ r, RR r r) (t : ITree F α) :
    WeakBisimRel RR t t := by
  refine coinduct RR Eq ?_ rfl
  rintro a b rfl
  refine ⟨a, a, .refl _, .refl _, ?_⟩
  induction a using shape_cases with
  | pure r => exact .pure r r (hRR r) (shape'_pure r) (shape'_pure r)
  | step t => exact .tau _ _ (shape'_step t) (shape'_step t) rfl
  | query a k => exact .query a k k (shape'_query a k) (shape'_query a k) fun _ => rfl

/-- Swap a relational weak bisimulation and reverse its return relation. -/
theorem symm {RR : α → β → Prop} {t : ITree F α} {s : ITree F β}
    (h : WeakBisimRel RR t s) :
    WeakBisimRel (fun b a => RR a b) s t := by
  obtain ⟨R, hcl, hR⟩ := h
  refine coinduct (fun b a => RR a b) (fun a b => R b a) (fun a b hab => ?_) hR
  obtain ⟨b', a', hb, ha, hm⟩ := hcl _ _ hab
  exact ⟨a', b', ha, hb, hm.swap⟩

/-- Prepending finitely many silent steps on the left preserves relational
weak bisimulation. -/
theorem absorb_tauSteps_left {RR : α → β → Prop}
    {t t' : ITree F α} {s : ITree F β}
    (h : TauSteps t t') (hw : WeakBisimRel RR t' s) : WeakBisimRel RR t s :=
  let ⟨t'', s', ht, hs, M⟩ := hw.dest
  fold ⟨t'', s', h.trans ht, hs, M⟩

/-- Appending finitely many silent steps before the right endpoint preserves
relational weak bisimulation. -/
theorem of_tauSteps_right {RR : α → β → Prop}
    {t : ITree F α} {s s' : ITree F β}
    (h : WeakBisimRel RR t s') (hstrip : TauSteps s s') :
    WeakBisimRel RR t s :=
  let ⟨t', s'', ht, hs, M⟩ := h.dest
  fold ⟨t', s'', ht, hstrip.trans hs, M⟩

/-- A leading silent step on the left is observationally irrelevant. -/
theorem step_left {RR : α → β → Prop} {t : ITree F α} {s : ITree F β}
    (h : WeakBisimRel RR t s) : WeakBisimRel RR (step t) s :=
  absorb_tauSteps_left (TauSteps.one (fun _ => t) (shape'_step t)) h

/-- A leading silent step on the right is observationally irrelevant. -/
theorem step_right {RR : α → β → Prop} {t : ITree F α} {s : ITree F β}
    (h : WeakBisimRel RR t s) : WeakBisimRel RR t (step s) :=
  of_tauSteps_right h (TauSteps.one (fun _ => s) (shape'_step s))

/-- Paired leading silent steps preserve relational weak bisimulation. -/
theorem step {RR : α → β → Prop} {t : ITree F α} {s : ITree F β}
    (h : WeakBisimRel RR t s) : WeakBisimRel RR (ITree.step t) (ITree.step s) :=
  (step_left h).step_right

/-- Strip one silent step from the right endpoint of a relational weak
bisimulation. This is the direction not supplied directly by the post-fixed
point constructors and is the key to relational composition. -/
theorem step_absorb_right {RR : α → β → Prop}
    {t : ITree F α} {s : ITree F β}
    (c : PUnit.{uFB + 1} → ITree F β) (h : WeakBisimRel RR t s)
    (hstep : shape' s = .mk .step c) :
    WeakBisimRel RR t (c PUnit.unit) := by
  obtain ⟨t', s', ht, hs, M⟩ := h.dest
  cases hs with
  | refl _ =>
      cases M with
      | pure _ _ _ _ hs => cases hstep.symm.trans hs
      | query _ _ _ _ hs _ => cases hstep.symm.trans hs
      | tau ct cs ht' hs hrel =>
          obtain rfl := TauSteps.cont_eq hs hstep
          exact absorb_tauSteps_left (ht.trans (.one ct ht')) hrel
  | step c' hstep' hs' =>
      obtain rfl := TauSteps.cont_eq hstep' hstep
      exact fold ⟨t', s', ht, hs', M⟩

/-- Strip finitely many silent steps from the right endpoint. -/
theorem absorb_tauSteps_right {RR : α → β → Prop}
    {t : ITree F α} {s s' : ITree F β}
    (h : WeakBisimRel RR t s) (hstrip : TauSteps s s') :
    WeakBisimRel RR t s' := by
  induction hstrip generalizing t with
  | refl _ => exact h
  | @step _ _ c ht hr ih => exact ih (step_absorb_right c h ht)

/-- Strip finitely many silent steps from the left endpoint. -/
theorem tauSteps_left {RR : α → β → Prop}
    {t t' : ITree F α} {s : ITree F β}
    (h : WeakBisimRel RR t s) (hstrip : TauSteps t t') :
    WeakBisimRel RR t' s :=
  (absorb_tauSteps_right h.symm hstrip).symm

end WeakBisimRel

/-! ### Relational head alignment -/

namespace MatchRel

/-- Advance the right endpoint of a relational head match through silent
steps, absorbing those steps into its continuation relation. -/
theorem advance_right {RR : α → β → Prop}
    {x : ITree F α} {z₁ z₂ : ITree F β}
    (headMatch : MatchRel RR (WeakBisimRel RR) x z₁)
    (steps : TauSteps z₁ z₂) :
    ∃ x' z', TauSteps x x' ∧ TauSteps z₂ z' ∧
      MatchRel RR (WeakBisimRel RR) x' z' :=
  (WeakBisimRel.fold ⟨x, z₁, .refl _, .refl _, headMatch⟩).absorb_tauSteps_right steps |>.dest

/-- Advance the left endpoint of a relational head match through silent
steps, absorbing those steps into its continuation relation. -/
theorem advance_left {RR : α → β → Prop}
    {x₁ x₂ : ITree F α} {z : ITree F β}
    (headMatch : MatchRel RR (WeakBisimRel RR) x₁ z)
    (steps : TauSteps x₁ x₂) :
    ∃ x' z', TauSteps x₂ x' ∧ TauSteps z z' ∧
      MatchRel RR (WeakBisimRel RR) x' z' :=
  (WeakBisimRel.fold ⟨x₁, z, .refl _, .refl _, headMatch⟩).tauSteps_left steps |>.dest

/-- Compose two head matches aligned at the same middle tree. The intermediate
return value remains explicit in `Relation.Comp`. -/
theorem comp_aligned {γ : Type uγ} {RR : α → β → Prop} {SS : β → γ → Prop}
    {left : ITree F α} {middle : ITree F β} {right : ITree F γ}
    (first : MatchRel RR (WeakBisimRel RR) left middle)
    (second : MatchRel SS (WeakBisimRel SS) middle right) :
    MatchRel (Relation.Comp RR SS)
      (fun x z => ∃ y, WeakBisimRel RR x y ∧ WeakBisimRel SS y z)
      left right := by
  cases first with
  | pure x y hxy hleft hmiddle =>
      cases second with
      | pure y' z hyz hmiddle' hright =>
          cases hmiddle.symm.trans hmiddle'
          exact .pure x z ⟨y, hxy, hyz⟩ hleft hright
      | query _ _ _ hbad _ _ => cases hmiddle.symm.trans hbad
      | tau _ _ hbad _ _ => cases hmiddle.symm.trans hbad
  | query event cLeft cMiddle hleft hmiddle hcont =>
      cases second with
      | pure _ _ _ hbad _ => cases hmiddle.symm.trans hbad
      | query event' cMiddle' cRight hmiddle' hright hcont' =>
          cases hmiddle.symm.trans hmiddle'
          exact .query event cLeft cRight hleft hright
            (fun reply => ⟨cMiddle reply, hcont reply, hcont' reply⟩)
      | tau _ _ hbad _ _ => cases hmiddle.symm.trans hbad
  | tau cLeft cMiddle hleft hmiddle hcont =>
      cases second with
      | pure _ _ _ hbad _ => cases hmiddle.symm.trans hbad
      | query _ _ _ hbad _ _ => cases hmiddle.symm.trans hbad
      | tau cMiddle' cRight hmiddle' hright hcont' =>
          cases hmiddle.symm.trans hmiddle'
          exact .tau cLeft cRight hleft hright ⟨cMiddle PUnit.unit, hcont, hcont'⟩

end MatchRel

namespace WeakBisimRel

/-- Relational weak bisimulations compose through an explicit intermediate
return value. This is the heterogeneous form of `WeakBisim.trans`. -/
protected theorem comp {γ : Type uγ} {RR : α → β → Prop}
    {SS : β → γ → Prop}
    {left : ITree F α} {middle : ITree F β} {right : ITree F γ}
    (first : WeakBisimRel RR left middle)
    (second : WeakBisimRel SS middle right) :
    WeakBisimRel (Relation.Comp RR SS) left right := by
  refine coinduct (Relation.Comp RR SS)
    (fun x z => ∃ y, WeakBisimRel RR x y ∧ WeakBisimRel SS y z) ?_ ⟨middle, first, second⟩
  rintro a d ⟨b, hab, hbd⟩
  -- Move `b` to the head `b₁` that matches `d₁`, then to the head `b₂` that matches `a₁`.
  obtain ⟨b₁, d₁, hb₁, hd₁, Mb⟩ := hbd.dest
  obtain ⟨a₁, b₂, ha₁, hb₂, Ma⟩ := (absorb_tauSteps_right hab hb₁).dest
  cases hb₂ with
  | refl _ => exact ⟨a₁, d₁, ha₁, hd₁, Ma.comp_aligned Mb⟩
  | step cb hb hb₂ =>
      cases Mb with
      | pure _ _ _ hbad _ => cases hb.symm.trans hbad
      | query _ _ _ hbad _ _ => cases hb.symm.trans hbad
      | tau cb' cd hb' hd hbd₁ =>
          obtain rfl := TauSteps.cont_eq hb' hb
          -- `d₁` is also silent. Take its step and find the head `b₃` that matches below it.
          obtain ⟨b₃, d₂, hb₃, hd₂, Mb'⟩ := (tauSteps_left hbd₁ hb₂).dest
          cases hb₃ with
          | refl _ => exact ⟨a₁, d₂, ha₁, hd₁.trans (.step cd hd hd₂), Ma.comp_aligned Mb'⟩
          | step c hc _ =>
              -- `b₂` is silent, so `a₁` is too, and `a₁` and `d₁` step together.
              cases Ma with
              | pure _ _ _ _ hbad => cases hc.symm.trans hbad
              | query _ _ _ _ hbad _ => cases hc.symm.trans hbad
              | tau ca c' ha hc' hab₁ =>
                  exact ⟨a₁, d₁, ha₁, hd₁, .tau ca cd ha hd
                    ⟨c' PUnit.unit, hab₁, tauSteps_left hbd₁ (hb₂.trans (.one c' hc'))⟩⟩

end WeakBisimRel

/-! ### `WeakBisim` is an equivalence -/

namespace WeakBisim

/-- A terminating return is not weakly bisimilar to silent divergence.
This is the central finite-τ safety property of the definition. -/
theorem pure_not_diverge (r : α) :
    ¬ WeakBisim (pure (F := F) r) (diverge (F := F) (α := α)) := by
  intro h
  obtain ⟨left, right, hleft, hright, matched⟩ := h.dest
  obtain rfl := TauSteps.rigid_of_pure r (shape'_pure r) hleft
  obtain rfl := TauSteps.diverge_target_eq hright
  cases matched <;> simp_all

/-- Reflexivity: every tree is weakly bisimilar to itself. -/
@[refl] theorem refl (t : ITree F α) : t ≈ t :=
  WeakBisimRel.refl (fun _ => rfl) t

/-- Symmetry: weak bisimilarity is symmetric. -/
@[symm] theorem symm {t s : ITree F α} (h : t ≈ s) : s ≈ t :=
  (WeakBisimRel.symm h).mono_result (fun _ _ hEq => hEq.symm)

/-! ### τ-absorption lemmas

These are the "tau-eutt" lemmas: τ-stripping on either side of a weak
bisimulation produces another weak bisimulation. They are independently
useful, and their relational forms are the building blocks for transitivity.
-/

/-- Absorbing a LHS τ-strip into a weak bisimulation. -/
theorem absorb_tauSteps_left {t t' s : ITree F α}
    (h : TauSteps t t') (hw : t' ≈ s) : t ≈ s :=
  WeakBisimRel.absorb_tauSteps_left h hw

/-- Absorbing a single step τ-strip on the RHS of a weak bisimulation:
given `t ≈ s` and `s` step-headed with continuation `c`, conclude
`t ≈ (c .unit)`. -/
theorem step_absorb_right {t s : ITree F α} (c : PUnit.{uFB + 1} → ITree F α)
    (h : t ≈ s) (hstep : shape' s = .mk .step c) :
    t ≈ (c PUnit.unit) :=
  WeakBisimRel.step_absorb_right c h hstep

/-- Absorbing a sequence of τ-strips on the RHS of a weak bisimulation. -/
theorem absorb_tauSteps_right {t s s' : ITree F α}
    (h : t ≈ s) (hstrip : TauSteps s s') : t ≈ s' :=
  WeakBisimRel.absorb_tauSteps_right h hstrip

/-- A τ-strip on the LHS of a weak bisimulation yields a weak bisimulation
between the stripped tree and the RHS. Dual to `absorb_tauSteps_right`. -/
theorem tauSteps_weakBisim_left {t t' s : ITree F α}
    (h : t ≈ s) (hstrip : TauSteps t t') : t' ≈ s :=
  (absorb_tauSteps_right h.symm hstrip).symm

/-- "Un-stripping" on the RHS: if `t ≈ s'` and `s` reaches `s'` by
τ-stripping, then `t ≈ s`. -/
theorem weakBisim_of_tauSteps_right {t s s' : ITree F α}
    (h : t ≈ s') (hstrip : TauSteps s s') : t ≈ s :=
  WeakBisimRel.of_tauSteps_right h hstrip

/-- Every τ-strip witnesses a weak bisimulation between its endpoints. -/
theorem weakBisim_of_tauSteps {t t' : ITree F α} (h : TauSteps t t') : t ≈ t' :=
  absorb_tauSteps_left h (.refl t')

end WeakBisim

/-! ### `Match` advance lemmas

Advance a `Match WeakBisim` witness through a τ-strip on one of its
endpoints, producing a new `Match WeakBisim` at advanced endpoints.
These are the equality-specialized forms of `MatchRel.advance_right`,
`MatchRel.advance_left` and `MatchRel.comp_aligned`. -/

/-- Advance a `Match WeakBisim` witness on its RIGHT endpoint through a
τ-strip. Given `Match W x z1` and `TauSteps z1 z2`, produce
`x'`, `z'` with `TauSteps x x'`, `TauSteps z2 z'`, and
`Match W x' z'`. -/
theorem Match.advance_right {x z1 z2 : ITree F α}
    (Ma : Match WeakBisim x z1) (hlin : TauSteps z1 z2) :
    ∃ x' z', TauSteps x x' ∧ TauSteps z2 z' ∧ Match WeakBisim x' z' :=
  let ⟨x', z', hx, hz, M⟩ := Ma.toMatchRel.advance_right hlin
  ⟨x', z', hx, hz, M.toMatch⟩

/-- Advance a `Match WeakBisim` witness on its LEFT endpoint through a
τ-strip. Given `Match W c1 y` and `TauSteps c1 c2`, produce
`c'`, `y'` with `TauSteps c2 c'`, `TauSteps y y'`, and
`Match W c' y'`. -/
theorem Match.advance_left {c1 c2 y : ITree F α}
    (Mb : Match WeakBisim c1 y) (hlin : TauSteps c1 c2) :
    ∃ c' y', TauSteps c2 c' ∧ TauSteps y y' ∧ Match WeakBisim c' y' :=
  let ⟨c', y', hc, hy, M⟩ := Mb.toMatchRel.advance_left hlin
  ⟨c', y', hc, hy, M.toMatch⟩

/-- Aligned-case transitivity at the `Match` level. Given two `Match`
witnesses that share a common middle tree `c`, produce a `Match` witness
for the composite relation `fun x y => ∃ z, x ≈ z ∧ z ≈ y`. -/
theorem Match.trans_aligned {c a_1 b_1 : ITree F α}
    (Ma : Match WeakBisim a_1 c) (Mb : Match WeakBisim c b_1) :
    Match (fun x y : ITree F α => ∃ z, x ≈ z ∧ z ≈ y) a_1 b_1 :=
  (Ma.toMatchRel.comp_aligned Mb.toMatchRel).mono_result
    (fun _ _ ⟨_, hxy, hyz⟩ => hxy.trans hyz) |>.toMatch

namespace WeakBisim

/-- Transitivity of weak bisimilarity. This is `WeakBisimRel.comp` for equality of results. -/
@[trans] theorem trans {t s u : ITree F α}
    (h₁ : t ≈ s) (h₂ : s ≈ u) : t ≈ u :=
  (WeakBisimRel.comp h₁ h₂).mono_result fun _ _ ⟨_, hxy, hyz⟩ => hxy.trans hyz

/-- Weak bisimulation on one event signature and return type is an equivalence relation. -/
theorem equivalence : Equivalence (WeakBisim (F := F) (α := α)) :=
  ⟨.refl, .symm, .trans⟩

end WeakBisim

/-! ### Setoid instance generated by `WeakBisim` -/

/-- Interaction trees form a setoid under weak bisimulation `ITree.WeakBisim`. The setoid gives
the quotient of interaction trees by weak bisimulation. -/
instance instSetoid : Setoid (ITree F α) where
  r := WeakBisim
  iseqv := WeakBisim.equivalence

/-! ### `Bisim` implies `WeakBisim` -/

/-- Equal interaction trees are weakly bisimilar. -/
theorem Bisim.toWeakBisim {t s : ITree F α} (h : t ≅ s) : WeakBisim t s :=
  h ▸ .refl _

end ITree

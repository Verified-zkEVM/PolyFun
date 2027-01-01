/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Bisim.Bind

/-! # Weak bisimulation across event signatures

`ITree.CrossSignatureWeakBisim` relates interaction trees whose event signatures, replies and
return values may all differ. It is the cross-signature counterpart of `ITree.WeakBisimRel`,
defined in `PolyFun/ITree/Bisim/Defs.lean`. Use it to show that a program over one interface
behaves like a program over another, for example along an event renaming or a refinement of
the events. An `ITree.EventSignatureRel E F` gives a relation on event names and, for each
related pair of names, a dependent relation on their replies.

The Rocq Interaction Trees library calls the corresponding construction `rutt`, short for
"relation up to tau". PolyFun uses a descriptive name and mentions `rutt` only to identify the
source.

## Main definitions

* `ITree.EventSignatureRel`: a relation on event names with a dependent relation on replies.
* `ITree.EventSignatureRel.eq`, `ITree.EventSignatureRel.flip`: the identity relation and the
  reversed relation.
* `ITree.EventSignatureRel.Hom`: a map between event-signature relations, covariant on events
  and contravariant on replies.
* `ITree.CrossSignatureWeakBisim`: weak bisimulation between trees over two event signatures,
  as the greatest fixed point of `ITree.CrossSignatureWeakBisim.Layer`.

## Main statements

* `ITree.CrossSignatureWeakBisim.coinduct`, `ITree.CrossSignatureWeakBisim.unfold`,
  `ITree.CrossSignatureWeakBisim.fold`: coinduction, unfolding and folding.
* `ITree.CrossSignatureWeakBisim.symm`: symmetry, with the event, reply and return relations
  reversed.
* `ITree.CrossSignatureWeakBisim.eq_iff_weakBisimRel`: for the identity event-signature
  relation, the relation is `ITree.WeakBisimRel`.
* `ITree.CrossSignatureWeakBisim.bind`, `ITree.CrossSignatureWeakBisim.map`: two-sided
  congruence of `bind` and `map` across signatures.

## Implementation notes

As with `ITree.WeakBisimRel`, the stripping of finitely many silent steps is separated from the
greatest fixed point. This separation rules out an unsound proof that relates a terminating tree
to silent divergence by infinitely many one-sided τ rules. The file does not port the Paco up-to
tower of the Rocq library.
-/

@[expose] public section

universe uEA uEB uFA uFB uα uβ uγ uδ

namespace ITree

/-! ### Relations between event signatures -/

/-- A dependent relation between two event signatures.

`event a b` says that the event names correspond. Once event names are
related by `hab`, `reply a b hab x y` says that two possible replies
correspond. No totality or functionality is imposed: this accommodates refinements and
nondeterministic protocol relations as well as pure renamings. -/
structure EventSignatureRel (E : PFunctor.{uEA, uEB}) (F : PFunctor.{uFA, uFB}) where
  /-- Relation on event names. -/
  event : E.A → F.A → Prop
  /-- Dependent relation on replies to related event names. -/
  reply : (a : E.A) → (b : F.A) → event a b → E.B a → F.B b → Prop

namespace EventSignatureRel

/-- Reverse a relation between event signatures. -/
def flip {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    (r : EventSignatureRel E F) : EventSignatureRel F E where
  event b a := r.event a b
  reply b a hba y x := r.reply a b hba x y

/-- The identity relation on an event signature.

Replies use heterogeneous equality so the relation remains well typed before
the equality of event names is eliminated. -/
def eq (E : PFunctor.{uEA, uEB}) : EventSignatureRel E E where
  event := Eq
  reply _ _ _ x y := HEq x y

/-- A variance-correct map between event-signature relations. Events map
covariantly, while reply obligations map contravariantly because
`CrossSignatureWeakBisim` quantifies over every related reply pair. -/
structure Hom {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    (source target : EventSignatureRel E F) : Prop where
  /-- Every source-related event pair is target-related. -/
  event {a : E.A} {b : F.A} : source.event a b → target.event a b
  /-- Every target reply obligation is available to the source relation. -/
  reply {a : E.A} {b : F.A} (hab : source.event a b)
      {x : E.B a} {y : F.B b} :
    target.reply a b (event hab) x y → source.reply a b hab x y

namespace Hom

/-- Identity map of an event-signature relation. -/
protected theorem refl {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    (eventRel : EventSignatureRel E F) : Hom eventRel eventRel where
  event := id
  reply _ := id

end Hom

end EventSignatureRel

variable {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
  {α : Type uα} {β : Type uβ}

/-! ### Relational head matching -/

/-- One observable-head match between trees over potentially different event
signatures. -/
inductive CrossSignatureWeakBisim.HeadMatch
    (eventRel : EventSignatureRel E F) (resultRel : α → β → Prop)
    (treeRel : ITree E α → ITree F β → Prop) :
    ITree E α → ITree F β → Prop where
  /-- Pure heads carry related return values. -/
  | pure {t : ITree E α} {s : ITree F β} (x : α) (y : β) (hxy : resultRel x y)
      (ht : shape' t = .mk (.pure x) PEmpty.elim)
      (hs : shape' s = .mk (.pure y) PEmpty.elim) :
      CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t s
  /-- Query heads carry related events, and continuations are related for
  every pair of related replies. -/
  | query {t : ITree E α} {s : ITree F β}
      (a : E.A) (b : F.A) (hab : eventRel.event a b)
      (ct : E.B a → ITree E α) (cs : F.B b → ITree F β)
      (ht : shape' t = .mk (.query a) (ct))
      (hs : shape' s = .mk (.query b) (cs))
      (h : ∀ x y, eventRel.reply a b hab x y → treeRel (ct x) (cs y)) :
      CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t s
  /-- Silent heads continue through the relation. -/
  | tau {t : ITree E α} {s : ITree F β}
      (ct : PUnit.{uEB + 1} → ITree E α)
      (cs : PUnit.{uFB + 1} → ITree F β)
      (ht : shape' t = .mk .step (ct)) (hs : shape' s = .mk .step (cs))
      (h : treeRel (ct PUnit.unit) (cs PUnit.unit)) :
      CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t s

namespace CrossSignatureWeakBisim.HeadMatch

/-- Monotonicity in the continuation relation. -/
theorem mono {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {treeRel nextTreeRel : ITree E α → ITree F β → Prop}
    (hmono : ∀ t s, treeRel t s → nextTreeRel t s) {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t s) :
    CrossSignatureWeakBisim.HeadMatch eventRel resultRel nextTreeRel t s := by
  cases h with
  | pure x y hxy ht hs => exact .pure x y hxy ht hs
  | query a b hab ct cs ht hs hcont =>
      exact .query a b hab ct cs ht hs (fun x y hxy => hmono _ _ (hcont x y hxy))
  | tau ct cs ht hs hcont => exact .tau ct cs ht hs (hmono _ _ hcont)

/-- Monotonicity in the return-value relation. -/
theorem mono_result {eventRel : EventSignatureRel E F} {resultRel outputRel : α → β → Prop}
    (hmono : ∀ x y, resultRel x y → outputRel x y)
    {treeRel : ITree E α → ITree F β → Prop}
    {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t s) :
    CrossSignatureWeakBisim.HeadMatch eventRel outputRel treeRel t s := by
  cases h with
  | pure x y hxy ht hs => exact .pure x y (hmono x y hxy) ht hs
  | query a b hab ct cs ht hs hcont => exact .query a b hab ct cs ht hs hcont
  | tau ct cs ht hs hcont => exact .tau ct cs ht hs hcont

/-- Change the event relation along a variance-correct signature-relation map. -/
theorem mono_eventRel {source target : EventSignatureRel E F}
    (map : EventSignatureRel.Hom source target)
    {resultRel : α → β → Prop} {treeRel : ITree E α → ITree F β → Prop}
    {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.HeadMatch source resultRel treeRel t s) :
    CrossSignatureWeakBisim.HeadMatch target resultRel treeRel t s := by
  cases h with
  | pure x y hxy ht hs => exact .pure x y hxy ht hs
  | query a b hab ct cs ht hs hcont =>
      exact .query a b (map.event hab) ct cs ht hs fun x y hxy => hcont x y (map.reply hab hxy)
  | tau ct cs ht hs hcont => exact .tau ct cs ht hs hcont

/-- Swap both trees and all component relations. -/
theorem swap {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {treeRel : ITree E α → ITree F β → Prop}
    {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t s) :
    CrossSignatureWeakBisim.HeadMatch eventRel.flip
      (fun y x => resultRel x y) (fun s t => treeRel t s) s t := by
  cases h with
  | pure x y hxy ht hs => exact .pure y x hxy hs ht
  | query a b hab ct cs ht hs hcont =>
      exact .query b a hab cs ct hs ht (fun y x hyx => hcont x y hyx)
  | tau ct cs ht hs hcont => exact .tau cs ct hs ht hcont

end CrossSignatureWeakBisim.HeadMatch

/-! ### Greatest fixed point -/

/-- One-step functor for cross-signature relational trees. -/
def CrossSignatureWeakBisim.Layer
    (eventRel : EventSignatureRel E F) (resultRel : α → β → Prop)
    (treeRel : ITree E α → ITree F β → Prop)
    (t : ITree E α) (s : ITree F β) : Prop :=
  ∃ t' : ITree E α, ∃ s' : ITree F β,
    TauSteps t t' ∧ TauSteps s s' ∧
      CrossSignatureWeakBisim.HeadMatch eventRel resultRel treeRel t' s'

namespace CrossSignatureWeakBisim.Layer

/-- Monotonicity in the continuation relation. -/
theorem mono {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {treeRel nextTreeRel : ITree E α → ITree F β → Prop}
    (hmono : ∀ t s, treeRel t s → nextTreeRel t s) {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.Layer eventRel resultRel treeRel t s) :
    CrossSignatureWeakBisim.Layer eventRel resultRel nextTreeRel t s := by
  obtain ⟨t', s', ht, hs, hm⟩ := h
  exact ⟨t', s', ht, hs, hm.mono hmono⟩

/-- Monotonicity in the return-value relation. -/
theorem mono_result {eventRel : EventSignatureRel E F} {resultRel outputRel : α → β → Prop}
    (hmono : ∀ x y, resultRel x y → outputRel x y)
    {treeRel : ITree E α → ITree F β → Prop}
    {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.Layer eventRel resultRel treeRel t s) :
    CrossSignatureWeakBisim.Layer eventRel outputRel treeRel t s := by
  obtain ⟨t', s', ht, hs, hm⟩ := h
  exact ⟨t', s', ht, hs, hm.mono_result hmono⟩

end CrossSignatureWeakBisim.Layer

/-- Weak bisimulation between interaction trees over potentially different
event signatures. This is the Tarski greatest fixed point of
`CrossSignatureWeakBisim.Layer`. -/
def CrossSignatureWeakBisim (eventRel : EventSignatureRel E F) (resultRel : α → β → Prop)
    (t : ITree E α) (s : ITree F β) : Prop :=
  ∃ treeRel : ITree E α → ITree F β → Prop,
    (∀ t s, treeRel t s →
      CrossSignatureWeakBisim.Layer eventRel resultRel treeRel t s) ∧
    treeRel t s

namespace CrossSignatureWeakBisim

variable {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
  {γ : Type uγ} {δ : Type uδ}

/-- Coinduction principle for `CrossSignatureWeakBisim`. -/
theorem coinduct (eventRel : EventSignatureRel E F) (resultRel : α → β → Prop)
    (treeRel : ITree E α → ITree F β → Prop)
    (h : ∀ t s, treeRel t s →
      CrossSignatureWeakBisim.Layer eventRel resultRel treeRel t s)
    {t : ITree E α} {s : ITree F β} (hts : treeRel t s) :
    CrossSignatureWeakBisim eventRel resultRel t s :=
  ⟨treeRel, h, hts⟩

/-- Unfold a relational tree once. -/
theorem unfold {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    CrossSignatureWeakBisim.Layer eventRel resultRel
      (CrossSignatureWeakBisim eventRel resultRel) t s := by
  obtain ⟨treeRel, hcl, hts⟩ := h
  exact (hcl t s hts).mono fun _ _ hxy => ⟨treeRel, hcl, hxy⟩

/-- Extract the stripped observable heads. -/
theorem dest {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    ∃ t' : ITree E α, ∃ s' : ITree F β,
      TauSteps t t' ∧ TauSteps s s' ∧
        CrossSignatureWeakBisim.HeadMatch eventRel resultRel
          (CrossSignatureWeakBisim eventRel resultRel) t' s' :=
  unfold h

/-- Fold one `CrossSignatureWeakBisim.Layer` layer. -/
theorem fold {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim.Layer eventRel resultRel
      (CrossSignatureWeakBisim eventRel resultRel) t s) :
    CrossSignatureWeakBisim eventRel resultRel t s :=
  coinduct eventRel resultRel _ (fun _ _ hxy => hxy.mono fun _ _ => unfold) h

/-- Pure trees are related when their return values are. -/
theorem pure {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {x : α} {y : β} (hxy : resultRel x y) :
    CrossSignatureWeakBisim eventRel resultRel (ITree.pure x) (ITree.pure y) :=
  fold ⟨_, _, .refl _, .refl _, .pure x y hxy (shape'_pure x) (shape'_pure y)⟩

/-- Related visible events produce related queries when all related replies
lead to related continuations. -/
theorem query {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    (a : E.A) (b : F.A) (hab : eventRel.event a b)
    (ct : E.B a → ITree E α) (cs : F.B b → ITree F β)
    (h : ∀ x y, eventRel.reply a b hab x y →
      CrossSignatureWeakBisim eventRel resultRel (ct x) (cs y)) :
    CrossSignatureWeakBisim eventRel resultRel (ITree.query a ct) (ITree.query b cs) :=
  fold ⟨_, _, .refl _, .refl _, .query a b hab ct cs (shape'_query a ct) (shape'_query b cs) h⟩

/-- Add a silent step on the left. -/
theorem step_left {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    CrossSignatureWeakBisim eventRel resultRel (ITree.step t) s :=
  let ⟨t', s', ht, hs, hm⟩ := h.dest
  fold ⟨t', s', .step _ (shape'_step t) ht, hs, hm⟩

/-- Add a silent step on the right. -/
theorem step_right {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    CrossSignatureWeakBisim eventRel resultRel t (ITree.step s) :=
  let ⟨t', s', ht, hs, hm⟩ := h.dest
  fold ⟨t', s', ht, .step _ (shape'_step s) hs, hm⟩

/-- Add silent steps to both sides. -/
theorem step {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    CrossSignatureWeakBisim eventRel resultRel (ITree.step t) (ITree.step s) :=
  (step_left h).step_right

/-- Strip one silent step from the right endpoint of a relational tree. -/
theorem step_absorb_right {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β}
    (c : PUnit.{uFB + 1} → ITree F β) (h : CrossSignatureWeakBisim eventRel resultRel t s)
    (hstep : shape' s = .mk .step c) :
    CrossSignatureWeakBisim eventRel resultRel t (c PUnit.unit) := by
  obtain ⟨t', s', ht, hs, hm⟩ := h.dest
  rcases TauSteps.step_cases c hstep hs with rfl | hs
  · cases hm with
    | pure _ _ _ _ hs' => cases hstep.symm.trans hs'
    | query _ _ _ _ _ _ hs' _ => cases hstep.symm.trans hs'
    | tau ct cs ht' hs' hr =>
        obtain rfl := TauSteps.cont_eq hs' hstep
        obtain ⟨t₁, s₁, ht₁, hs₁, hm₁⟩ := hr.dest
        exact fold ⟨t₁, s₁, ht.trans (.step ct ht' ht₁), hs₁, hm₁⟩
  · exact fold ⟨t', s', ht, hs, hm⟩

/-- Strip finitely many silent steps from the right endpoint. -/
theorem absorb_tauSteps_right
    {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s s' : ITree F β}
    (h : CrossSignatureWeakBisim eventRel resultRel t s)
    (hstrip : TauSteps s s') :
    CrossSignatureWeakBisim eventRel resultRel t s' := by
  induction hstrip generalizing t with
  | refl _ => exact h
  | @step _ _ c ht hr ih => exact ih (step_absorb_right c h ht)

/-- Symmetry, with the event, reply, and return relations reversed. -/
theorem symm {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    CrossSignatureWeakBisim eventRel.flip (fun y x => resultRel x y) s t := by
  obtain ⟨treeRel, hcl, hts⟩ := h
  refine coinduct eventRel.flip (fun y x => resultRel x y) (fun s t => treeRel t s) ?_ hts
  intro s t hst
  obtain ⟨t', s', ht, hs, hm⟩ := hcl t s hst
  exact ⟨s', t', hs, ht, hm.swap⟩

/-- Strip finitely many silent steps from the left endpoint. -/
theorem tauSteps_left
    {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}
    {t t' : ITree E α} {s : ITree F β}
    (h : CrossSignatureWeakBisim eventRel resultRel t s)
    (hstrip : TauSteps t t') :
    CrossSignatureWeakBisim eventRel resultRel t' s :=
  (absorb_tauSteps_right h.symm hstrip).symm

/-- Monotonicity in the relation on return values. -/
theorem mono_result {eventRel : EventSignatureRel E F} {resultRel outputRel : α → β → Prop}
    (hmono : ∀ x y, resultRel x y → outputRel x y)
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim eventRel resultRel t s) :
    CrossSignatureWeakBisim eventRel outputRel t s := by
  obtain ⟨treeRel, hcl, hts⟩ := h
  exact ⟨treeRel, fun x y hxy => (hcl x y hxy).mono_result hmono, hts⟩

/-- Change the event relation along a variance-correct signature-relation map. -/
theorem mono_eventRel {source target : EventSignatureRel E F}
    (map : EventSignatureRel.Hom source target) {resultRel : α → β → Prop}
    {t : ITree E α} {s : ITree F β} (h : CrossSignatureWeakBisim source resultRel t s) :
    CrossSignatureWeakBisim target resultRel t s := by
  obtain ⟨treeRel, hcl, hts⟩ := h
  refine ⟨treeRel, fun x y hxy => ?_, hts⟩
  obtain ⟨x', y', hx, hy, hm⟩ := hcl x y hxy
  exact ⟨x', y', hx, hy, hm.mono_eventRel map⟩

/-- Related events yield relationally related single-event trees. -/
theorem lift (a : E.A) (b : F.A) (hab : eventRel.event a b) :
    CrossSignatureWeakBisim eventRel (eventRel.reply a b hab) (ITree.lift a) (ITree.lift b) :=
  query a b hab _ _ fun _ _ hxy => pure hxy

/-! ### Compatibility with same-signature weak bisimulation -/

/-- Identity-signature head matches convert to ordinary relational head
matches. -/
theorem identity_headMatch_to_matchRel
    {treeRel : ITree E α → ITree E β → Prop} {t : ITree E α} {s : ITree E β}
    (h : CrossSignatureWeakBisim.HeadMatch
      (EventSignatureRel.eq E) resultRel treeRel t s) :
    MatchRel resultRel treeRel t s := by
  cases h with
  | pure x y hxy ht hs => exact .pure x y hxy ht hs
  | query a b hab ct cs ht hs hcont =>
      obtain rfl : a = b := hab
      exact .query a ct cs ht hs (fun x => hcont x x HEq.rfl)
  | tau ct cs ht hs hcont => exact .tau ct cs ht hs hcont

/-- Ordinary relational head matches embed into identity-signature matches. -/
theorem matchRel_to_identity_headMatch
    {treeRel : ITree E α → ITree E β → Prop} {t : ITree E α} {s : ITree E β}
    (h : MatchRel resultRel treeRel t s) :
    CrossSignatureWeakBisim.HeadMatch
      (EventSignatureRel.eq E) resultRel treeRel t s := by
  cases h with
  | pure x y hxy ht hs => exact .pure x y hxy ht hs
  | query a ct cs ht hs hcont =>
      exact .query a a rfl ct cs ht hs fun x _ hxy => eq_of_heq hxy ▸ hcont x
  | tau ct cs ht hs hcont => exact .tau ct cs ht hs hcont

/-- `CrossSignatureWeakBisim` specializes exactly to `WeakBisimRel` for the
identity event-signature relation. -/
theorem eq_iff_weakBisimRel {t : ITree E α} {s : ITree E β} :
    CrossSignatureWeakBisim (EventSignatureRel.eq E) resultRel t s ↔
      WeakBisimRel resultRel t s := by
  have hlayer (treeRel : ITree E α → ITree E β → Prop) (x : ITree E α) (y : ITree E β) :
      Layer (EventSignatureRel.eq E) resultRel treeRel x y ↔ WeakBisimRelF resultRel treeRel x y :=
    exists₂_congr fun _ _ => and_congr_right' <| and_congr_right'
      ⟨identity_headMatch_to_matchRel, matchRel_to_identity_headMatch⟩
  simp only [CrossSignatureWeakBisim, WeakBisimRel, hlayer]

/-- Reflexivity for the identity relations on events, replies, and return
values. -/
@[refl] theorem refl (t : ITree E α) :
    CrossSignatureWeakBisim (EventSignatureRel.eq E) Eq t t :=
  eq_iff_weakBisimRel.mpr (WeakBisim.refl t)

/-! ### Monad congruence -/

/-- Two-sided relational congruence for `bind` across event signatures. -/
theorem bind {resultRel : α → β → Prop} {outputRel : γ → δ → Prop}
    {u : ITree E α} {v : ITree F β}
    {f : α → ITree E γ} {g : β → ITree F δ}
    (trees_related : CrossSignatureWeakBisim eventRel resultRel u v)
    (continuations_related : ∀ x y, resultRel x y →
      CrossSignatureWeakBisim eventRel outputRel (f x) (g y)) :
    CrossSignatureWeakBisim eventRel outputRel (ITree.bind u f) (ITree.bind v g) := by
  refine coinduct eventRel outputRel
    (fun x y =>
      (∃ u v, CrossSignatureWeakBisim eventRel resultRel u v ∧
        x = ITree.bind u f ∧ y = ITree.bind v g) ∨
      CrossSignatureWeakBisim eventRel outputRel x y) ?_
    (Or.inl ⟨u, v, trees_related, rfl, rfl⟩)
  rintro x y (⟨u, v, trees_related, rfl, rfl⟩ | hxy)
  · obtain ⟨u', v', hu, hv, hm⟩ := trees_related.dest
    replace hu := hu.bind f
    replace hv := hv.bind g
    cases hm with
    | pure x y hxy hu' hv' =>
        rw [eq_pure_of_dest hu', bind_pure_left] at hu
        rw [eq_pure_of_dest hv', bind_pure_left] at hv
        obtain ⟨x', y', hx, hy, hm⟩ := (continuations_related x y hxy).dest
        exact ⟨x', y', hu.trans hx, hv.trans hy, hm.mono fun _ _ => Or.inr⟩
    | query a b hab cu cv hu' hv' hcont =>
        exact ⟨_, _, hu, hv, .query a b hab _ _ (dest_bind_query f u' a cu hu')
          (dest_bind_query g v' b cv hv')
          fun x y hxy => Or.inl ⟨cu x, cv y, hcont x y hxy, rfl, rfl⟩⟩
    | tau cu cv hu' hv' hcont =>
        exact ⟨_, _, hu, hv, .tau _ _ (dest_bind_step f u' cu hu') (dest_bind_step g v' cv hv')
          (Or.inl ⟨cu PUnit.unit, cv PUnit.unit, hcont, rfl, rfl⟩)⟩
  · exact hxy.unfold.mono fun _ _ => Or.inr

/-- Relational congruence for `ITree.map` across event signatures. -/
theorem map {outputRel : γ → δ → Prop} (f : α → γ) (g : β → δ)
    {u : ITree E α} {v : ITree F β}
    (trees_related : CrossSignatureWeakBisim eventRel resultRel u v)
    (continuations_related : ∀ x y, resultRel x y → outputRel (f x) (g y)) :
    CrossSignatureWeakBisim eventRel outputRel (ITree.map f u) (ITree.map g v) :=
  trees_related.bind fun x y hxy => pure (continuations_related x y hxy)

end CrossSignatureWeakBisim

end ITree

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Bisim.Bind

/-!
# Lawful iteration for interaction trees

This file proves the laws of `ITree.iter`, defined in `PolyFun/ITree/Basic.lean`, up to weak
bisimulation, and packages them as a `LawfulMonadIter` instance. The central congruence theorem is
relational: loop states and final results may have different types and universes on the two
sides.

## Main statements

* `ITree.iter_weakBisimRel`: relational congruence of iteration.
* `ITree.iter_unfold_weak`, `ITree.iter_natural_weak`, `ITree.iter_dinatural_weak`,
  `ITree.iter_codiagonal_weak`, `ITree.iter_uniform_weak`: the fixed-point, naturality,
  dinaturality, codiagonal and uniformity laws of iteration, up to weak bisimulation.
* `ITree.instLawfulMonadIter`: interaction trees form a lawful iterative monad, with weak
  bisimulation as its equivalence.
-/

@[expose] public section

universe uFA uFB uα uβ uγ uδ

namespace ITree

/-- Close one coinductive step for two binds over the same source tree when
each pure leaf produces either matching result leaves or matching guarded
recursive calls. -/
private theorem bindGuarded_closure {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {β : Type uβ}
    (R : ITree F α → ITree F α → Prop) (k l : β → ITree F α)
    (hbind : ∀ u, R (bind u k) (bind u l))
    (hleaf : ∀ b,
      (∃ x y, k b = step x ∧ l b = step y ∧ R x y) ∨
      (∃ r, k b = pure r ∧ l b = pure r))
    (u : ITree F β) : WeakBisimF R (bind u k) (bind u l) := by
  refine ⟨bind u k, bind u l, .refl _, .refl _, ?_⟩
  induction u using shape_cases with
  | pure b =>
      rw [bind_pure_left, bind_pure_left]
      rcases hleaf b with ⟨x, y, hk, hl, hxy⟩ | ⟨r, hk, hl⟩
      · rw [hk, hl]
        exact .tau _ _ (shape'_step x) (shape'_step y) hxy
      · rw [hk, hl]
        exact .pure r (shape'_pure r) (shape'_pure r)
  | step t =>
      rw [bind_step, bind_step]
      exact .tau _ _ (shape'_step _) (shape'_step _) (hbind t)
  | query a c =>
      rw [bind_query, bind_query]
      exact .query a _ _ (shape'_query a _) (shape'_query a _) fun b => hbind (c b)

private theorem bindIterRel_closure {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {β : Type uβ} {γ : Type uγ} {δ : Type uδ}
    {RI : β → δ → Prop} {RR : α → γ → Prop}
    (body₁ : β → ITree F (β ⊕ α)) (body₂ : δ → ITree F (δ ⊕ γ))
    (R : ITree F α → ITree F γ → Prop)
    (hiter : ∀ i j, RI i j → R (iter body₁ i) (iter body₂ j))
    (hbind : ∀ u v, WeakBisimRel (Sum.LiftRel RI RR) u v →
      R
        (bind u (fun | .inl i => step (iter body₁ i) | .inr r => pure r))
        (bind v (fun | .inl j => step (iter body₂ j) | .inr s => pure s)))
    {u : ITree F (β ⊕ α)} {v : ITree F (δ ⊕ γ)}
    (huv : WeakBisimRel (Sum.LiftRel RI RR) u v) :
    WeakBisimRelF RR R
      (bind u (fun | .inl i => step (iter body₁ i) | .inr r => pure r))
      (bind v (fun | .inl j => step (iter body₂ j) | .inr s => pure s)) := by
  obtain ⟨u', v', hu, hv, M⟩ := huv.dest
  refine ⟨_, _, hu.bind _, hv.bind _, ?_⟩
  cases M with
  | pure x y hxy hu' hv' =>
      rw [eq_pure_of_dest hu', eq_pure_of_dest hv', bind_pure_left, bind_pure_left]
      cases hxy with
      | @inl i j hij => exact .tau _ _ (shape'_step _) (shape'_step _) (hiter i j hij)
      | @inr r s hrs => exact .pure r s hrs (shape'_pure r) (shape'_pure s)
  | query a c c' hu' hv' hcc =>
      exact .query a _ _ (dest_bind_query _ u' a c hu') (dest_bind_query _ v' a c' hv')
        fun b => hbind (c b) (c' b) (hcc b)
  | tau cu cv hu' hv' hcc =>
      exact .tau _ _ (dest_bind_step _ u' cu hu') (dest_bind_step _ v' cv hv')
        (hbind (cu PUnit.unit) (cv PUnit.unit) hcc)

/-- Relational congruence of iteration. Loop states and returned values may
have different types and universes; the body relation is lifted through the
continue/result sum. -/
theorem iter_weakBisimRel {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {β : Type uβ} {γ : Type uγ} {δ : Type uδ}
    {RI : β → δ → Prop} {RR : α → γ → Prop}
    {body₁ : β → ITree F (β ⊕ α)} {body₂ : δ → ITree F (δ ⊕ γ)}
    (hbody : ∀ i j, RI i j →
      WeakBisimRel (Sum.LiftRel RI RR) (body₁ i) (body₂ j))
    {init₁ : β} {init₂ : δ} (hinit : RI init₁ init₂) :
    WeakBisimRel RR (iter body₁ init₁) (iter body₂ init₂) := by
  let K₁ : β ⊕ α → ITree F α := fun
    | .inl i => step (iter body₁ i)
    | .inr r => pure r
  let K₂ : δ ⊕ γ → ITree F γ := fun
    | .inl j => step (iter body₂ j)
    | .inr s => pure s
  let R : ITree F α → ITree F γ → Prop := fun x y =>
    ∃ u v, WeakBisimRel (Sum.LiftRel RI RR) u v ∧ x = bind u K₁ ∧ y = bind v K₂
  have hiter : ∀ i j, RI i j → R (iter body₁ i) (iter body₂ j) := fun i j hij =>
    ⟨body₁ i, body₂ j, hbody i j hij, iter_unfold body₁ i, iter_unfold body₂ j⟩
  refine WeakBisimRel.coinduct RR R ?_ (hiter init₁ init₂ hinit)
  rintro _ _ ⟨u, v, huv, rfl, rfl⟩
  exact bindIterRel_closure body₁ body₂ R hiter (fun u v huv => ⟨u, v, huv, rfl, rfl⟩) huv

/-- Pointwise weakly bisimilar loop bodies have weakly bisimilar
iterations. -/
theorem iter_weakBisim {F : PFunctor.{uFA, uFB}} {α : Type uα}
    {β : Type uβ} {body₁ body₂ : β → ITree F (β ⊕ α)}
    (hbody : ∀ b, WeakBisim (body₁ b) (body₂ b)) (init : β) :
    WeakBisim (iter body₁ init) (iter body₂ init) :=
  iter_weakBisimRel
    (RI := Eq) (RR := Eq)
    (fun i _ h => h ▸ (hbody i).mono_result (fun x _ hx => by grind)) rfl

/-! ## Characteristic iteration laws -/

/-- Fixed-point unfolding with the productivity guard hidden by weak
bisimulation. -/
theorem iter_unfold_weak {F : PFunctor.{uFA, uFB}} {α : Type uα}
    {β : Type uβ} (body : β → ITree F (β ⊕ α)) (init : β) :
    WeakBisim (iter body init)
      (bind (body init) (fun
        | .inl next => iter body next
        | .inr result => pure result)) := by
  rw [iter_unfold]
  apply bind_weakBisim_cont
  intro value
  cases value with
  | inl next => exact step_weakBisim _
  | inr result => exact WeakBisim.refl (pure result)

/-- Naturality in the output / parameter identity. This law holds as an equality of interaction
trees (`ITree.iter_bind`). This theorem states it up to weak bisimulation, the equivalence of
the lawful interface. -/
theorem iter_natural_weak {F : PFunctor.{uFA, uFB}} {α : Type uα}
    {β : Type uβ} {γ : Type uγ} (body : β → ITree F (β ⊕ α))
    (k : α → ITree F γ) (init : β) :
    WeakBisim (bind (iter body init) k)
      (iter (fun b => bind (body b) (fun
        | .inl next => pure (.inl next)
        | .inr result => bind (k result) (fun value => pure (.inr value)))) init) :=
  Bisim.toWeakBisim (iter_bind body k init)

/-- Dinaturality in the loop state / composition identity. -/
theorem iter_dinatural_weak {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {β : Type uβ} {γ : Type uγ}
    (f : α → ITree F (β ⊕ γ)) (g : β → ITree F (α ⊕ γ)) (init : α) :
    WeakBisim
      (iter (fun a => bind (f a) (fun
        | .inl b => g b
        | .inr result => pure (.inr result))) init)
      (bind (f init) (fun
        | .inl b => iter (fun b => bind (g b) (fun
            | .inl a => f a
            | .inr result => pure (.inr result))) b
        | .inr result => pure result)) := by
  -- A silent step between the two bodies makes both loops take the same guarded steps.
  let H : α → ITree F (α ⊕ γ) := fun a => bind (f a) (fun
    | .inl b => step (g b)
    | .inr result => pure (.inr result))
  let K : β → ITree F (β ⊕ γ) := fun b => bind (g b) (fun
    | .inl a => step (f a)
    | .inr result => pure (.inr result))
  let N : β ⊕ γ → ITree F γ := fun
    | .inl b => step (iter K b)
    | .inr result => pure result
  -- `iter H a` and `bind (f a) N` both run `H a` and restart after a silent step.
  let L : α ⊕ γ → ITree F γ := fun
    | .inl a => step (iter H a)
    | .inr result => pure result
  let M : α ⊕ γ → ITree F γ := fun
    | .inl a => step (bind (f a) N)
    | .inr result => pure result
  have hL (a : α) : iter H a = bind (H a) L := by
    rw [iter_unfold]
    congr! with (_ | _)
  have hK (b : β) : iter K b = bind (g b) M := by
    rw [iter_unfold, bind_assoc]
    congr! with (a | result)
    · rw [bind_step]
      congr! with (_ | _)
    · rw [bind_pure_left]
  have hM (a : α) : bind (f a) N = bind (H a) M := by
    rw [bind_assoc]
    congr! with (b | result)
    · rw [bind_step, ← hK]
    · rw [bind_pure_left]
  have hcore : WeakBisim (iter H init) (bind (f init) N) := by
    refine .coinduct (fun x y => ∃ u, x = bind u L ∧ y = bind u M) ?_ ⟨H init, hL init, hM init⟩
    rintro _ _ ⟨u, rfl, rfl⟩
    refine bindGuarded_closure _ L M (fun u => ⟨u, rfl, rfl⟩) (fun value => ?_) u
    cases value with
    | inl a => exact .inl ⟨_, _, rfl, rfl, H a, hL a, hM a⟩
    | inr result => exact .inr ⟨result, rfl, rfl⟩
  have hleft (a : α) : WeakBisim (bind (f a) (fun
      | .inl b => g b
      | .inr result => pure (.inr result))) (H a) := by
    refine bind_weakBisim_cont fun value => ?_
    cases value with
    | inl b => exact (step_weakBisim (g b)).symm
    | inr result => exact .refl _
  have hright (b : β) : WeakBisim (K b) (bind (g b) (fun
      | .inl a => f a
      | .inr result => pure (.inr result))) := by
    refine bind_weakBisim_cont fun value => ?_
    cases value with
    | inl a => exact step_weakBisim (f a)
    | inr result => exact .refl _
  refine ((iter_weakBisim hleft init).trans hcore).trans (bind_weakBisim_cont fun value => ?_)
  cases value with
  | inl b => exact (step_weakBisim (iter K b)).trans (iter_weakBisim hright b)
  | inr result => exact .refl _

/-- Codiagonal / double-dagger law: nested iteration flattens to one loop. -/
theorem iter_codiagonal_weak {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {β : Type uβ}
    (body : α → ITree F (α ⊕ (α ⊕ β))) (init : α) :
    WeakBisim (iter (iter body) init)
      (iter (fun a => bind (body a) (fun
        | .inl next => pure (.inl next)
        | .inr (.inl next) => pure (.inl next)
        | .inr (.inr result) => pure (.inr result))) init) := by
  let flat : α → ITree F (α ⊕ β) := fun a => bind (body a) (fun
    | .inl next => pure (.inl next)
    | .inr (.inl next) => pure (.inl next)
    | .inr (.inr result) => pure (.inr result))
  -- Both loops run `flat` and restart after a silent step.
  let L : α ⊕ β → ITree F β := fun
    | .inl next => step (iter (iter body) next)
    | .inr result => pure result
  let M : α ⊕ β → ITree F β := fun
    | .inl next => step (iter flat next)
    | .inr result => pure result
  have hL (a : α) : iter (iter body) a = bind (flat a) L := by
    rw [iter_unfold, iter_unfold, bind_assoc, bind_assoc]
    congr 1
    funext value
    rcases value with next | next | result
    · rw [bind_step, bind_pure_left, ← iter_unfold]
    all_goals rw [bind_pure_left, bind_pure_left]
  have hM (a : α) : iter flat a = bind (flat a) M := by
    rw [iter_unfold]
    congr! with (_ | _)
  refine .coinduct (fun x y => ∃ u, x = bind u L ∧ y = bind u M) ?_ ⟨flat init, hL init, hM init⟩
  rintro _ _ ⟨u, rfl, rfl⟩
  refine bindGuarded_closure _ L M (fun u => ⟨u, rfl, rfl⟩) (fun value => ?_) u
  cases value with
  | inl next => exact .inl ⟨_, _, rfl, rfl, flat next, hL next, hM next⟩
  | inr result => exact .inr ⟨result, rfl, rfl⟩

/-- Uniformity: relabelling the loop state along `φ` is invisible up to weak
bisimulation, provided the second body agrees, up to weak bisimulation, with the
relabelled first body at every state. -/
theorem iter_uniform_weak {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
    {γ : Type uγ} (φ : β → γ) (f : β → ITree F (β ⊕ α)) (g : γ → ITree F (γ ⊕ α))
    (h : ∀ b, WeakBisim (g (φ b)) (ITree.map (Sum.map φ id) (f b))) (init : β) :
    WeakBisim (iter f init) (iter g (φ init)) := by
  refine iter_weakBisimRel (RI := fun b c => c = φ b) (RR := Eq) (fun b c hbc => ?_) rfl
  subst hbc
  have hmap : WeakBisimRel (Sum.LiftRel (fun b c => c = φ b) Eq) (f b)
      (ITree.map (Sum.map φ id) (f b)) := by
    have := map_weakBisimRel (SS := Sum.LiftRel (fun b c => c = φ b) Eq) id (Sum.map φ id)
      (WeakBisimRel.refl (fun _ => rfl) (f b)) fun a a' haa' => by grind
    simpa [ITree.map, bind_pure_right] using this
  exact (hmap.comp (h b).symm).mono_result fun _ _ ⟨_, hxy, hyz⟩ => hyz ▸ hxy

/-! ## Lawful iteration instance -/

/-- Interaction-tree iteration satisfies the standard lawful iteration
contract over weak bisimulation. -/
instance instLawfulMonadIter {F : PFunctor.{uFA, uFB}} :
    LawfulMonadIter (ITree F) where
  Eqv := WeakBisim
  eqv_refl := WeakBisim.refl
  eqv_symm := WeakBisim.symm
  eqv_trans := WeakBisim.trans
  bind_eqv hxy hfg :=
    bind_weakBisimRel hxy (fun a _ ha => ha ▸ hfg a)
  iter_eqv := iter_weakBisim
  iter_unfold := iter_unfold_weak
  iter_natural := iter_natural_weak
  iter_dinatural := iter_dinatural_weak
  iter_codiagonal := iter_codiagonal_weak
  iter_uniform φ f g h init :=
    iter_uniform_weak φ f g (fun b => by simpa only [map_eq_functor_map] using h b) init

end ITree

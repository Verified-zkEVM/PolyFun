/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Bisim.Equiv

/-! # Algebraic laws for `bind` and `iter`

This file proves the equational theory of `ITree.bind` and `ITree.iter`, defined in
`PolyFun/ITree/Basic.lean`. Each law is either a strong bisimulation (`ITree.Bisim`, that is, an
equality of interaction trees) or a weak bisimulation (`ITree.WeakBisim` or
`ITree.WeakBisimRel`, defined in `PolyFun/ITree/Bisim/Defs.lean`).

The event-position and event-direction universes and every result type used by the named
`bind`/`iter` laws are independent. `ITree.bind_weakBisimRel` is the fully relational
congruence, and `ITree.bind_weakBisim_cont` is its one-sided corollary for equality on the
result type.

## Main statements

* `ITree.bind_pure_left`, `ITree.bind_pure_right`, `ITree.bind_assoc`: the monad laws for
  `ITree.bind`, as equalities of interaction trees.
* `ITree.instLawfulMonad`: the `LawfulMonad` instance built from those equalities. The named
  `ITree.bind` still allows different result universes, which the instance does not.
* `ITree.bind_step`, `ITree.bind_query`: `bind` distributes over a leading silent step and over a
  leading visible query.
* `ITree.iter_unfold`: the fixed-point equation for `ITree.iter`, matching the Rocq `unfold_iter`
  (`Eq/Eqit.v`).
* `ITree.iter_bind`: binding a continuation after a loop equals a loop whose body applies the
  continuation on exit.
* `ITree.step_weakBisim`: weak bisimulation absorbs a silent step (`step t ≈ t`). This is the
  defining feature of `eutt`.
* `ITree.bind_weakBisimRel`: two-sided relational congruence of `bind`, for different source and
  target result types and universes.
* `ITree.map_weakBisimRel`: relational congruence of `ITree.map`.
* `ITree.bind_weakBisim_cont`: if `f a ≈ g a` for every `a`, then `bind u f ≈ bind u g`.
-/

@[expose] public section

universe uFA uFB uα uβ uγ uδ

namespace ITree

variable {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
  {γ : Type uγ} {δ : Type uδ}

/-! ### Monad laws -/

/-- Auxiliary: once `bind` has consumed the pure-leaf prefix and entered the
"already in `k r`" half of the corec state machine (`Sum.inr`), the corec is
the identity. -/
private theorem corec_bindStep_inr (k : α → ITree F β) (u : ITree F β) :
    ITree.corec (bindStep k) (Sum.inr u) = u := by
  refine ITree.bisim
    (fun a b => a = ITree.corec (bindStep k) (Sum.inr b)) ?_ _ _ rfl
  rintro a b rfl
  refine ⟨(ITree.shape' b).1,
    fun i => ITree.corec (bindStep k) (Sum.inr ((ITree.shape' b).2 i)),
    (ITree.shape' b).2, ?_, rfl, fun i => rfl⟩
  rw [shape'_corec_apply]
  rfl

/-- Binding an immediate return applies the continuation to its value. -/
theorem bind_pure_left (r : α) (k : α → ITree F β) :
    bind (pure r) k = k r := by
  apply eq_of_shape'_eq
  rw [bind, shape'_corec_apply, bindStep_inl]
  change (match ITree.shape' (k r) with
      | ⟨s, c⟩ => PFunctor.Obj.mk s
          (fun b => ITree.corec (bindStep k) (Sum.inr (c b))) :
      (ViewPoly F β).Obj (ITree F β)) = ITree.shape' (k r)
  rcases hk : ITree.shape' (k r) with ⟨sk, ck⟩
  change (PFunctor.Obj.mk sk (fun b => ITree.corec (bindStep k) (Sum.inr (ck b))) :
      (ViewPoly F β).Obj (ITree F β)) = ⟨sk, ck⟩
  congr 1
  funext b
  exact corec_bindStep_inr k (ck b)

/-- Returning every leaf value unchanged gives the original tree. -/
theorem bind_pure_right (t : ITree F α) :
    bind t pure = t := by
  conv_rhs => rw [← corec_shape' t]
  refine corec_eq_corec
    (bindStep (F := F) (pure : α → ITree F α)) ITree.shape'
    (fun s u => s = Sum.inl u ∨ s = Sum.inr u) (Sum.inl t) t (Or.inl rfl) ?_
  rintro s u (rfl | rfl)
  · rcases h : ITree.shape' u with ⟨sh, c⟩
    have hdest : ITree.shape' u = ⟨sh, c⟩ := h
    cases sh with
    | pure r =>
        refine ⟨.pure r, PEmpty.elim, c, ?_, rfl, fun b => b.elim⟩
        unfold bindStep
        simp only [hdest]
        change (match shape' (pure r : ITree F α) with
            | ⟨s, c⟩ => PFunctor.Obj.mk s (fun b => Sum.inr (c b)) :
            (ViewPoly F α).Obj _) = .mk (.pure r) PEmpty.elim
        rw [shape'_pure]
        change (PFunctor.Obj.mk (.pure r) (fun b : PEmpty => Sum.inr (PEmpty.elim b)) :
            (ViewPoly F α).Obj _) = .mk (.pure r) PEmpty.elim
        congr 1
        funext b
        exact b.elim
    | step =>
        refine ⟨.step, fun _ => Sum.inl (c PUnit.unit), c, ?_, rfl,
                fun _ => Or.inl rfl⟩
        unfold bindStep
        simp only [hdest]
    | query a =>
        refine ⟨.query a, fun b => Sum.inl (c b), c, ?_, rfl,
                fun _ => Or.inl rfl⟩
        unfold bindStep
        simp only [hdest]
  · rcases h : ITree.shape' u with ⟨sh, c⟩
    have hdest : ITree.shape' u = ⟨sh, c⟩ := h
    refine ⟨sh, fun b => Sum.inr (c b), c, ?_, rfl, fun _ => Or.inr rfl⟩
    unfold bindStep
    simp only [hdest]

/-- Compute one `shape'` step of `bind` whose head is a step. -/
theorem dest_bind_step (k : α → ITree F β) (t : ITree F α)
    (c : PUnit → ITree F α) (h : ITree.shape' t = .mk .step c) :
    ITree.shape' (bind t k) = .mk .step (fun _ => bind (c PUnit.unit) k) := by
  rw [bind, shape'_corec_apply, bindStep_inl, h]
  rfl

/-- Compute one `shape'` step of `bind` whose head is a query. -/
theorem dest_bind_query (k : α → ITree F β) (t : ITree F α) (a : F.A)
    (c : F.B a → ITree F α) (h : ITree.shape' t = .mk (.query a) c) :
    ITree.shape' (bind t k) = .mk (.query a) (fun b => bind (c b) k) := by
  rw [bind, shape'_corec_apply, bindStep_inl, h]
  rfl

/-- `bind` distributes over a leading silent step. -/
theorem bind_step (t : ITree F α) (k : α → ITree F β) :
    bind (step t) k = step (bind t k) := by
  apply eq_of_shape'_eq
  rw [dest_bind_step k (step t) (fun _ => t) (shape'_step t),
      show ITree.shape' (step (bind t k)) = .mk .step (fun _ => bind t k)
        from shape'_step _]

/-- `bind` distributes over a leading query node. -/
theorem bind_query (a : F.A) (k : F.B a → ITree F α) (f : α → ITree F β) :
    bind (query a k) f = query a (fun b => bind (k b) f) := by
  apply eq_of_shape'_eq
  rw [dest_bind_query f (query a k) a k (shape'_query a k),
      show ITree.shape' (query a (fun b => bind (k b) f)) =
          .mk (.query a) (fun b => bind (k b) f) from shape'_query _ _]

/-- Sequencing two continuations is associative as an equality of trees. -/
theorem bind_assoc (t : ITree F α) (k : α → ITree F β) (k' : β → ITree F γ) :
    bind (bind t k) k' = bind t (fun a => bind (k a) k') := by
  refine ITree.bisim
    (fun (u v : ITree F γ) =>
      u = v ∨
      (∃ s : ITree F β, u = bind s k' ∧ v = bind s k') ∨
      ∃ t : ITree F α,
        u = bind (bind t k) k' ∧ v = bind t (fun a => bind (k a) k'))
    ?_ _ _ (Or.inr (Or.inr ⟨t, rfl, rfl⟩))
  rintro u v (rfl | ⟨s, rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
  · -- u = v case: trivially bisimilar.
    rcases h : ITree.shape' u with ⟨sh, c⟩
    exact ⟨sh, c, c, rfl, rfl, fun _ => Or.inl rfl⟩
  · -- bind s k' on both sides: same destructor.
    rcases h : ITree.shape' s with ⟨sh, c⟩
    cases sh with
    | pure r =>
        have hs : s = pure r := eq_pure_of_dest h
        clear h
        subst hs
        rw [bind_pure_left]
        rcases hk : ITree.shape' (k' r) with ⟨sh', c'⟩
        exact ⟨sh', c', c', rfl, rfl, fun _ => Or.inl rfl⟩
    | step =>
        refine ⟨.step, fun _ => bind (c PUnit.unit) k',
          fun _ => bind (c PUnit.unit) k', ?_, ?_,
          fun _ => Or.inr (.inl ⟨_, rfl, rfl⟩)⟩
        · exact dest_bind_step k' s c h
        · exact dest_bind_step k' s c h
    | query a =>
        refine ⟨.query a, fun b => bind (c b) k', fun b => bind (c b) k',
          ?_, ?_, fun _ => Or.inr (.inl ⟨_, rfl, rfl⟩)⟩
        · exact dest_bind_query k' s a c h
        · exact dest_bind_query k' s a c h
  · -- the main "associativity" case.
    rcases h : ITree.shape' t with ⟨sh, c⟩
    cases sh with
    | pure r =>
        have ht : t = pure r := eq_pure_of_dest h
        clear h
        subst ht
        rw [bind_pure_left, bind_pure_left]
        rcases hkr : ITree.shape' (bind (k r) k') with ⟨sh', c'⟩
        exact ⟨sh', c', c', rfl, rfl, fun _ => Or.inl rfl⟩
    | step =>
        have hbind : ITree.shape' (bind t k) =
            .mk .step (fun _ => bind (c PUnit.unit) k) := dest_bind_step k t c h
        refine ⟨.step,
          fun _ => bind (bind (c PUnit.unit) k) k',
          fun _ => bind (c PUnit.unit) (fun a => bind (k a) k'),
          ?_, ?_, fun _ => Or.inr (.inr ⟨_, rfl, rfl⟩)⟩
        · exact dest_bind_step k' (bind t k) _ hbind
        · exact dest_bind_step (fun a => bind (k a) k') t c h
    | query a =>
        have hbind : ITree.shape' (bind t k) =
            .mk (.query a) (fun b => bind (c b) k) := dest_bind_query k t a c h
        refine ⟨.query a,
          fun b => bind (bind (c b) k) k',
          fun b => bind (c b) (fun a => bind (k a) k'),
          ?_, ?_, fun _ => Or.inr (.inr ⟨_, rfl, rfl⟩)⟩
        · exact dest_bind_query k' (bind t k) a _ hbind
        · exact dest_bind_query (fun a => bind (k a) k') t a c h

/-! ### Lawful monad instance -/

/-- The homogeneous `Monad (ITree F)` instance is lawful: the two unit laws and associativity
hold as equalities of interaction trees. The standalone `ITree.bind` is more
universe-polymorphic than this typeclass instance. -/
instance instLawfulMonad : LawfulMonad (ITree F) :=
  LawfulMonad.mk' _
    (fun t => bind_pure_right t)
    (fun r k => bind_pure_left r k)
    (fun t k k' => bind_assoc t k k')

/-! ### `iter` unfolding and interaction with `bind` -/

/-- Run the loop body once. A continuing result adds a silent step before the next iteration,
and a terminating result returns immediately. -/
theorem iter_unfold (body : β → ITree F (β ⊕ α)) (init : β) :
    iter body init =
      bind (body init)
        (fun rj => match rj with
          | .inl j => step (iter body j)
          | .inr r => pure r) := by
  set kk : β ⊕ α → ITree F α := fun rj => match rj with
    | .inl j => step (iter body j)
    | .inr r => pure r with hkk
  refine ITree.bisim
    (fun (u v : ITree F α) =>
      u = v ∨ ∃ t : ITree F (β ⊕ α),
        u = ITree.corec (iterStep body) t ∧ v = bind t kk)
    ?_ _ _ (Or.inr ⟨body init, rfl, rfl⟩)
  rintro u v (rfl | ⟨t, rfl, rfl⟩)
  · -- u = v case.
    rcases h : ITree.shape' u with ⟨sh, c⟩
    exact ⟨sh, c, c, rfl, rfl, fun _ => Or.inl rfl⟩
  · rcases h : ITree.shape' t with ⟨sh, c⟩
    cases sh with
    | pure rj =>
        cases rj with
        | inl j =>
            have ht : t = pure (.inl j) := eq_pure_of_dest h
            clear h
            subst ht
            refine ⟨.step, fun _ => iter body j, fun _ => iter body j,
              ?_, ?_, fun _ => Or.inl rfl⟩
            · -- The corecursor over `pure (.inl j)` exposes a step.
              rw [shape'_corec_apply, iterStep,
                  show ITree.shape' (pure (F := F) (.inl j : β ⊕ α)) =
                    .mk (.pure (.inl j)) PEmpty.elim from shape'_pure _]
              rfl
            · rw [bind_pure_left]
              simp_all
        | inr r =>
            have ht : t = pure (.inr r) := eq_pure_of_dest h
            clear h
            subst ht
            refine ⟨.pure r, PEmpty.elim, PEmpty.elim, ?_, ?_, fun b => b.elim⟩
            · rw [shape'_corec_apply, iterStep,
                  show ITree.shape' (pure (F := F) (.inr r : β ⊕ α)) =
                    .mk (.pure (.inr r)) PEmpty.elim from shape'_pure _]
              congr 1
              funext z
              exact z.elim
            · rw [bind_pure_left]
              simp_all
    | step =>
        refine ⟨.step,
          fun _ => ITree.corec (iterStep body) (c PUnit.unit),
          fun _ => bind (c PUnit.unit) kk,
          ?_, ?_, fun _ => Or.inr ⟨c PUnit.unit, rfl, rfl⟩⟩
        · rw [shape'_corec_apply, iterStep, h]
          rfl
        · exact dest_bind_step kk t c h
    | query a =>
        refine ⟨.query a,
          fun b => ITree.corec (iterStep body) (c b),
          fun b => bind (c b) kk,
          ?_, ?_, fun b => Or.inr ⟨c b, rfl, rfl⟩⟩
        · rw [shape'_corec_apply, iterStep, h]
          rfl
        · exact dest_bind_query kk t a c h

/-- Helper: `shape' (bind u (fun c => pure (.inr c)))` when `u` has a pure head. -/
private theorem dest_bind_pureInr_of_pure (u : ITree F γ) (r : γ)
    (c_in : (ViewPoly F γ).B (.pure r) → ITree F γ)
    (h : ITree.shape' u = .mk (.pure r) c_in) :
    ITree.shape' (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) =
      .mk (.pure (.inr r)) PEmpty.elim := by
  rw [bind, shape'_corec_apply, bindStep_inl, h]
  change (match ITree.shape' (pure (F := F) (.inr r : β ⊕ γ)) with
      | ⟨s, c'⟩ => PFunctor.Obj.mk s
          (fun b => ITree.corec (bindStep (fun c : γ => pure (.inr c)))
            (.inr (c' b))) :
      (ViewPoly F (β ⊕ γ)).Obj _) = _
  rw [show ITree.shape' (pure (F := F) (.inr r : β ⊕ γ)) =
    .mk (.pure (.inr r)) PEmpty.elim from shape'_pure _]
  change (PFunctor.Obj.mk (.pure (.inr r) : Shape F (β ⊕ γ))
    (fun b : PEmpty => ITree.corec
      (bindStep (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))
      (.inr (PEmpty.elim b))) : (ViewPoly F (β ⊕ γ)).Obj _) = .mk (.pure (.inr r)) PEmpty.elim
  congr 1
  funext z
  exact z.elim

/-- Helper: `shape' (bind u (fun c => pure (.inr c)))` when `u` has a step head. -/
private theorem dest_bind_pureInr_of_step (u : ITree F γ)
    (c : PUnit → ITree F γ) (h : ITree.shape' u = .mk .step c) :
    ITree.shape' (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) =
      .mk .step (fun _ =>
        bind (c PUnit.unit) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) := by
  rw [bind, shape'_corec_apply, bindStep_inl, h]
  rfl

/-- Helper: `shape' (bind u (fun c => pure (.inr c)))` when `u` has a query head. -/
private theorem dest_bind_pureInr_of_query (u : ITree F γ) (a : F.A)
    (c : F.B a → ITree F γ) (h : ITree.shape' u = .mk (.query a) c) :
    ITree.shape' (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) =
      .mk (.query a) (fun b =>
        bind (c b) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) := by
  rw [bind, shape'_corec_apply, bindStep_inl, h]
  rfl

/-- Helper: `iterStep newBody (bind u (pure ∘ Sum.inr))` reduces to
`(.mk (.pure r) PEmpty.elim)` when `u` has a pure head carrying `r`. -/
private theorem iterStep_bind_pureInr_of_pure
    (newBody : β → ITree F (β ⊕ γ)) (u : ITree F γ) (r : γ)
    (c_in : (ViewPoly F γ).B (.pure r) → ITree F γ)
    (h : ITree.shape' u = .mk (.pure r) c_in) :
    iterStep newBody (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) =
      .mk (.pure r) PEmpty.elim := by
  rw [iterStep, dest_bind_pureInr_of_pure u r c_in h]

/-- Helper: `iterStep newBody (bind u (pure ∘ Sum.inr))` reduces to
`(.mk .step _)` when `u` has a step head. -/
private theorem iterStep_bind_pureInr_of_step
    (newBody : β → ITree F (β ⊕ γ)) (u : ITree F γ)
    (c : PUnit → ITree F γ) (h : ITree.shape' u = .mk .step c) :
    iterStep newBody (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) =
      .mk .step (fun _ =>
        bind (c PUnit.unit) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) := by
  rw [iterStep, dest_bind_pureInr_of_step u c h]

/-- Helper: `iterStep newBody (bind u (pure ∘ Sum.inr))` reduces to
`(.mk (.query a) _)` when `u` has a query head. -/
private theorem iterStep_bind_pureInr_of_query
    (newBody : β → ITree F (β ⊕ γ)) (u : ITree F γ) (a : F.A)
    (c : F.B a → ITree F γ) (h : ITree.shape' u = .mk (.query a) c) :
    iterStep newBody (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) =
      .mk (.query a) (fun b =>
        bind (c b) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))) := by
  rw [iterStep, dest_bind_pureInr_of_query u a c h]

/-- Helper: one `shape'` step of `ITree.corec (iterStep newBody) (bind u wrapper_inr)`
when `u` has a pure head. -/
private theorem dest_corec_iter_bind_inr_of_pure
    (newBody : β → ITree F (β ⊕ γ)) (u : ITree F γ) (r : γ)
    (c_in : (ViewPoly F γ).B (.pure r) → ITree F γ)
    (h : ITree.shape' u = .mk (.pure r) c_in) :
    ITree.shape' (ITree.corec (iterStep newBody)
        (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))) =
      .mk (.pure r) PEmpty.elim := by
  rw [shape'_corec_apply, iterStep_bind_pureInr_of_pure newBody u r c_in h]
  congr 1
  funext z
  exact z.elim

/-- Helper: one `shape'` step of `ITree.corec (iterStep newBody) (bind u wrapper_inr)`
when `u` has a step head. -/
private theorem dest_corec_iter_bind_inr_of_step
    (newBody : β → ITree F (β ⊕ γ)) (u : ITree F γ)
    (c : PUnit → ITree F γ) (h : ITree.shape' u = .mk .step c) :
    ITree.shape' (ITree.corec (iterStep newBody)
        (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))) =
      .mk .step (fun _ => ITree.corec (iterStep newBody)
        (bind (c PUnit.unit) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))) := by
  rw [shape'_corec_apply, iterStep_bind_pureInr_of_step newBody u c h]
  rfl

/-- Helper: one `shape'` step of `ITree.corec (iterStep newBody) (bind u wrapper_inr)`
when `u` has a query head. -/
private theorem dest_corec_iter_bind_inr_of_query
    (newBody : β → ITree F (β ⊕ γ)) (u : ITree F γ) (a : F.A)
    (c : F.B a → ITree F γ) (h : ITree.shape' u = .mk (.query a) c) :
    ITree.shape' (ITree.corec (iterStep newBody)
        (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))) =
      .mk (.query a) (fun b => ITree.corec (iterStep newBody)
        (bind (c b) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))) := by
  rw [shape'_corec_apply, iterStep_bind_pureInr_of_query newBody u a c h]
  rfl

/-- Running a continuation after a loop equals running it in the loop's exit branch. -/
theorem iter_bind (body : β → ITree F (β ⊕ α)) (k : α → ITree F γ) (init : β) :
    bind (iter body init) k =
      iter (fun b => bind (body b) (fun rj => match rj with
        | .inl j => pure (.inl j)
        | .inr r => bind (k r) (fun c => pure (.inr c)))) init := by
  set wrapper : β ⊕ α → ITree F (β ⊕ γ) := fun rj => match rj with
    | .inl j => pure (.inl j)
    | .inr r => bind (k r) (fun c => pure (.inr c)) with hwrapper
  set newBody : β → ITree F (β ⊕ γ) := fun b => bind (body b) wrapper with hnewBody
  change bind (ITree.corec (iterStep body) (body init)) k =
    ITree.corec (iterStep newBody) (newBody init)
  refine ITree.bisim
    (fun (lhs rhs : ITree F γ) =>
      (∃ t : ITree F (β ⊕ α),
        lhs = bind (ITree.corec (iterStep body) t) k ∧
        rhs = ITree.corec (iterStep newBody) (bind t wrapper)) ∨
      (∃ u : ITree F γ,
        lhs = u ∧
        rhs = ITree.corec (iterStep newBody)
          (bind u (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))))))
    ?_ _ _ (Or.inl ⟨body init, rfl, rfl⟩)
  rintro lhs rhs (⟨t, hlhs, hrhs⟩ | ⟨u, hlhs, hrhs⟩)
  · -- Phase A: running iter body wrapped in bind k.
    subst hlhs; subst hrhs
    rcases h : ITree.shape' t with ⟨sh, c⟩
    cases sh with
    | pure rj =>
        -- Promote `t` to literally `pure rj` via funext on `PEmpty`.
        have ht : t = pure rj := eq_pure_of_dest h
        clear h
        subst ht
        rw [bind_pure_left]
        cases rj with
        | inl j =>
            -- RHS: wrapper (.inl j) = pure (.inl j).
            have hw : wrapper (.inl j) = (pure (.inl j) : ITree F (β ⊕ γ)) := by rw [hwrapper]
            rw [hw]
            -- Compute destructors: both sides have a step head.
            have hL : ITree.shape'
                (ITree.corec (iterStep body) (pure (.inl j) : ITree F (β ⊕ α))) =
                .mk .step (fun _ => ITree.corec (iterStep body) (body j)) := by
              rw [shape'_corec_apply, iterStep,
                show ITree.shape' (pure (F := F) (.inl j : β ⊕ α)) =
                  .mk (.pure (.inl j)) PEmpty.elim from shape'_pure _]
              rfl
            refine ⟨.step,
              fun _ => bind (ITree.corec (iterStep body) (body j)) k,
              fun _ => ITree.corec (iterStep newBody) (bind (body j) wrapper),
              ?_, ?_, fun _ => Or.inl ⟨body j, rfl, rfl⟩⟩
            · exact dest_bind_step k _ _ hL
            · rw [shape'_corec_apply, iterStep,
                  show ITree.shape' (pure (F := F) (.inl j : β ⊕ γ)) =
                    .mk (.pure (.inl j)) PEmpty.elim from shape'_pure _]
              rfl
        | inr r =>
            -- RHS: wrapper (.inr r) = bind (k r) (pure ∘ inr).
            have hw : wrapper (.inr r) =
                bind (k r) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ))) := by
              rw [hwrapper]
            rw [hw]
            -- The corecursor at `pure (.inr r)` is `pure r` modulo empty-fiber funext.
            have hcorec : ITree.corec (iterStep body) (pure (.inr r) : ITree F (β ⊕ α))
                = (pure r : ITree F α) := by
              apply eq_of_shape'_eq
              rw [shape'_corec_apply, iterStep,
                show ITree.shape' (pure (F := F) (.inr r : β ⊕ α)) =
                  .mk (.pure (.inr r)) PEmpty.elim from shape'_pure _,
                show ITree.shape' (pure (F := F) r) =
                  .mk (.pure r) PEmpty.elim from shape'_pure _]
              change ((.mk (.pure r) (fun b : PEmpty =>
                  ITree.corec (iterStep body) (PEmpty.elim b))) :
                (ViewPoly F α).Obj _) = .mk (.pure r) PEmpty.elim
              congr 1; funext z; exact z.elim
            rw [hcorec, bind_pure_left]
            -- Transition into Phase B with `u := k r`; case-split on `shape' (k r)`.
            rcases hk : ITree.shape' (k r) with ⟨sk, ck⟩
            cases sk with
            | pure r' =>
                refine ⟨.pure r', ck, PEmpty.elim, rfl, ?_, fun b => b.elim⟩
                exact dest_corec_iter_bind_inr_of_pure newBody (k r) r' ck hk
            | step =>
                refine ⟨.step, ck,
                  fun _ => ITree.corec (iterStep newBody)
                    (bind (ck PUnit.unit)
                      (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))),
                  rfl, ?_, fun _ => Or.inr ⟨ck PUnit.unit, rfl, rfl⟩⟩
                exact dest_corec_iter_bind_inr_of_step newBody (k r) ck hk
            | query a =>
                refine ⟨.query a, ck,
                  fun b => ITree.corec (iterStep newBody)
                    (bind (ck b) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))),
                  rfl, ?_, fun b => Or.inr ⟨ck b, rfl, rfl⟩⟩
                exact dest_corec_iter_bind_inr_of_query newBody (k r) a ck hk
    | step =>
        refine ⟨.step,
          fun _ => bind (ITree.corec (iterStep body) (c PUnit.unit)) k,
          fun _ => ITree.corec (iterStep newBody)
            (bind (c PUnit.unit) wrapper),
          ?_, ?_, fun _ => Or.inl ⟨c PUnit.unit, rfl, rfl⟩⟩
        · rw [bind, shape'_corec_apply, bindStep_inl,
              shape'_corec_apply, iterStep, h]
          rfl
        · have hdest_bind : ITree.shape' (bind t wrapper) =
              .mk .step (fun _ => bind (c PUnit.unit) wrapper) := dest_bind_step wrapper t c h
          rw [shape'_corec_apply, iterStep, hdest_bind]
          rfl
    | query a =>
        refine ⟨.query a,
          fun b => bind (ITree.corec (iterStep body) (c b)) k,
          fun b => ITree.corec (iterStep newBody) (bind (c b) wrapper),
          ?_, ?_, fun b => Or.inl ⟨c b, rfl, rfl⟩⟩
        · rw [bind, shape'_corec_apply, bindStep_inl,
              shape'_corec_apply, iterStep, h]
          rfl
        · have hdest_bind : ITree.shape' (bind t wrapper) =
              .mk (.query a) (fun b => bind (c b) wrapper) := dest_bind_query wrapper t a c h
          rw [shape'_corec_apply, iterStep, hdest_bind]
          rfl
  · -- Phase B: `k r` has been spliced in; rhs is running `bind lhs (pure ∘ inr)`.
    -- `rintro`'s substitution eliminated `u` in favor of `lhs`.
    subst hlhs; subst hrhs
    rcases h : ITree.shape' lhs with ⟨sh, c⟩
    cases sh with
    | pure r =>
        refine ⟨.pure r, c, PEmpty.elim, rfl, ?_, fun b => b.elim⟩
        exact dest_corec_iter_bind_inr_of_pure newBody lhs r c h
    | step =>
        refine ⟨.step, c,
          fun _ => ITree.corec (iterStep newBody)
            (bind (c PUnit.unit) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))),
          rfl, ?_, fun _ => Or.inr ⟨c PUnit.unit, rfl, rfl⟩⟩
        exact dest_corec_iter_bind_inr_of_step newBody lhs c h
    | query a =>
        refine ⟨.query a, c,
          fun b => ITree.corec (iterStep newBody)
            (bind (c b) (fun c : γ => (pure (.inr c) : ITree F (β ⊕ γ)))),
          rfl, ?_, fun b => Or.inr ⟨c b, rfl, rfl⟩⟩
        exact dest_corec_iter_bind_inr_of_query newBody lhs a c h

/-! ### Step is weakly absorbed -/

/-- A leading silent step is weakly absorbed: `step t ≈ t`. -/
theorem step_weakBisim (t : ITree F α) : WeakBisim (step t) t :=
  WeakBisim.absorb_tauSteps_left
    (TauSteps.one (fun _ => t) (shape'_step t)) (WeakBisim.refl t)

/-! ### Relational bind and map congruence -/

namespace TauSteps

/-- Binding a continuation preserves finite silent-step stripping. -/
theorem bind {t t' : ITree F α} (h : TauSteps t t')
    (k : α → ITree F β) : TauSteps (ITree.bind t k) (ITree.bind t' k) := by
  induction h with
  | refl _ => exact .refl _
  | step c ht _ ih =>
      exact .step (fun _ => ITree.bind (c PUnit.unit) k)
        (dest_bind_step k _ c ht) ih

end TauSteps

/-- Two-sided relational congruence for `bind`.

The source trees may return different types related by `RR`; their
continuations may return two further different types related by `SS`. All
four result universes are independent of each other and of the event
signature. -/
theorem bind_weakBisimRel {RR : α → β → Prop} {SS : γ → δ → Prop}
    {u : ITree F α} {v : ITree F β}
    {f : α → ITree F γ} {g : β → ITree F δ}
    (huv : WeakBisimRel RR u v)
    (hfg : ∀ a b, RR a b → WeakBisimRel SS (f a) (g b)) :
    WeakBisimRel SS (bind u f) (bind v g) := by
  refine WeakBisimRel.coinduct SS
    (fun x y =>
      (∃ u v, WeakBisimRel RR u v ∧ x = bind u f ∧ y = bind v g) ∨
      WeakBisimRel SS x y) ?_ (Or.inl ⟨u, v, huv, rfl, rfl⟩)
  rintro x y (⟨u, v, huv, rfl, rfl⟩ | hxy)
  · obtain ⟨u', v', hu, hv, M⟩ := huv.dest
    cases M with
    | pure r s hrs hu' hv' =>
        have hut : u' = pure r := by
          apply eq_of_shape'_eq
          exact hu'.trans (shape'_pure r).symm
        have hvt : v' = pure s := by
          apply eq_of_shape'_eq
          exact hv'.trans (shape'_pure s).symm
        subst hut hvt
        obtain ⟨x', y', hx, hy, Mxy⟩ := (hfg r s hrs).dest
        refine ⟨x', y', ?_, ?_, Mxy.mono (fun _ _ h => Or.inr h)⟩
        · have huf : TauSteps (bind u f) (f r) := by
            simpa only [bind_pure_left] using hu.bind f
          exact huf.trans hx
        · have hvg : TauSteps (bind v g) (g s) := by
            simpa only [bind_pure_left] using hv.bind g
          exact hvg.trans hy
    | query a c c' hu' hv' hcc =>
        refine ⟨bind u' f, bind v' g, hu.bind f, hv.bind g, ?_⟩
        refine MatchRel.query a (fun b => bind (c b) f) (fun b => bind (c' b) g)
          (dest_bind_query f u' a c hu') (dest_bind_query g v' a c' hv') ?_
        exact fun b => Or.inl ⟨c b, c' b, hcc b, rfl, rfl⟩
    | tau cu cv hu' hv' hcc =>
        refine ⟨bind u' f, bind v' g, hu.bind f, hv.bind g, ?_⟩
        refine MatchRel.tau (fun _ => bind (cu PUnit.unit) f)
          (fun _ => bind (cv PUnit.unit) g)
          (dest_bind_step f u' cu hu') (dest_bind_step g v' cv hv') ?_
        exact Or.inl ⟨cu PUnit.unit, cv PUnit.unit, hcc, rfl, rfl⟩
  · obtain ⟨x', y', hx, hy, M⟩ := hxy.dest
    exact ⟨x', y', hx, hy, M.mono (fun _ _ h => Or.inr h)⟩

/-- Relational congruence of `ITree.map`. -/
theorem map_weakBisimRel {RR : α → β → Prop} {SS : γ → δ → Prop}
    (f : α → γ) (g : β → δ) {u : ITree F α} {v : ITree F β}
    (huv : WeakBisimRel RR u v) (hfg : ∀ a b, RR a b → SS (f a) (g b)) :
    WeakBisimRel SS (map f u) (map g v) := by
  unfold map
  exact bind_weakBisimRel huv (fun a b hab => WeakBisimRel.pure (hfg a b hab))

/-! ### Equality-specialized bind congruence

Pointwise-weak-bisimilar continuations yield weakly-bisimilar `bind`s. This
is the `eutt` congruence lemma for `bind` on its second argument; the
standard tool for replacing a continuation up to weak equivalence. -/

/-- If `f a ≈ g a` for every `a`, then `bind u f ≈ bind u g`. -/
theorem bind_weakBisim_cont {u : ITree F α} {f g : α → ITree F β}
    (hfg : ∀ a, WeakBisim (f a) (g a)) :
    WeakBisim (bind u f) (bind u g) :=
  bind_weakBisimRel (WeakBisim.refl u) (fun a _ hab => hab ▸ hfg a)

end ITree

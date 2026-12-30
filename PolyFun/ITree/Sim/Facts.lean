/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Sim.Defs
public import PolyFun.ITree.Bisim.Bind

/-! # Naturality lemmas for `ITree.simulate` and `ITree.mapSpec`

This file proves the equational theory of the simulation operators `ITree.simulate` and
`ITree.mapSpec`, defined in `PolyFun/ITree/Sim/Defs.lean`. Because `ITree.simulate` inserts silent
steps, its identity, composition and bind laws use weak bisimulation. The computation rules
`ITree.simulate_step` and `ITree.simulate_query` hide the steps guarding a continuation.
`ITree.mapSpec` preserves returns and silent steps and commutes with bind and iteration as an
equality. It also preserves identity lenses and lens composition.

## Main statements

* `ITree.simulate_step_eq` and `ITree.simulate_query_eq_bind` give exact computation equations
  with a silent step before continuing from a source step or a handler answer.
* `ITree.simulate_pure` preserves an immediate return as an equality.
* `ITree.simulate_weakBisimRel`: relational weak bisimulation is a congruence for simulation
  through a common handler.
* `ITree.simulate_bind`: `ITree.simulate` distributes over `bind`, up to weak bisimulation.
* `ITree.simulate_id`: simulating through the identity handler gives a weakly bisimilar tree.
* `ITree.Handler.id_comp_apply`, `ITree.Handler.comp_id_apply`: the identity handler is a
  pointwise weak identity for handler composition.
* `ITree.simulate_comp`, `ITree.Handler.comp_assoc_apply`: simulating twice agrees with
  simulating through the composite handler, and handler composition is pointwise associative,
  both up to weak bisimulation.
* `ITree.mapSpec_query` sends the query to the image of the event and translates the reply back
  along the lens.
* `ITree.mapSpec_id`, `ITree.mapSpec_comp`: `ITree.mapSpec` is functorial in the lens.
* `ITree.mapSpec_bind` and `ITree.mapSpec_iter` give exact equations for how `ITree.mapSpec`
  distributes over `bind` and `iter`.
* `ITree.simulate_ofLens`: simulating through the handler of a lens is renaming along the lens,
  up to weak bisimulation.
* `ITree.Handler.ofLens_comp_apply`: composing renaming handlers agrees pointwise with composing
  their lenses, up to weak bisimulation.

## Implementation notes

The weak laws are proved by coinduction on the shared `ITree` shape. Each proof combines the
one-step equations of `ITree.simulate`, which follow from `ITree.iter_unfold`, with the
bisimulation laws of `PolyFun.ITree.Bisim.Bind`, notably `ITree.bind_weakBisim_cont` and the bind
unfoldings. `ITree.mapSpec_bind` follows from `PFunctor.Resumption.mapLens_bind`.
`ITree.mapSpec_iter` unfolds both loops with `ITree.iter_unfold` and compares the two
continuations by strong bisimulation.

The handler and simulation laws are fully universe-polymorphic: event-position, event-answer and
result universes are independent. In particular, `ITree.simulate_weakBisimRel` allows two
independent result types, while the composition laws span three or four signatures with
independent universes. The strong equations keep the same universe separation as the
definitions.
-/

@[expose] public section

universe u uEA uEB uFA uFB uGA uGB uHA uHB uα uβ uγ

namespace ITree

/-! ### One-step unfoldings of `simulate` -/

/-- Step transformer used internally by `simulate`. -/
private def simulateStep {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} (h : Handler E F) :
    ITree E α → ITree F (ITree E α ⊕ α) := fun t =>
  match shape' t with
  | .mk (.pure r) _ => pure (.inr r)
  | .mk .step c => pure (.inl (c PUnit.unit))
  | .mk (.query a) c => bind (h a) (fun b => pure (.inl (c b)))

private theorem simulate_eq_iter {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (h : Handler E F) (t : ITree E α) :
    simulate h t = iter (simulateStep h) t := rfl

private theorem simulateStep_pure {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (h : Handler E F) (r : α) :
    simulateStep h (pure (F := E) r) = (pure (.inr r) : ITree F (ITree E α ⊕ α)) := rfl

theorem simulate_pure {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} (h : Handler E F) (r : α) :
    simulate h (pure (F := E) r) = pure r := by
  rw [simulate_eq_iter, iter_unfold, simulateStep_pure, bind_pure_left]

private theorem simulateStep_step {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (h : Handler E F) (t : ITree E α) :
    simulateStep h (step t) = (pure (.inl t) : ITree F (ITree E α ⊕ α)) := rfl

private theorem simulateStep_query {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (h : Handler E F) (a : E.A)
    (k : E.B a → ITree E α) :
    simulateStep h (query a k) =
      (bind (h a) (fun b => pure (.inl (k b))) : ITree F (ITree E α ⊕ α)) := rfl

/-- One-step strong unfolding: `simulate` distributes over a leading silent
step. -/
theorem simulate_step_eq {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} (h : Handler E F) (t : ITree E α) :
    simulate h (step t) = step (simulate h t) := by
  rw [simulate_eq_iter, iter_unfold, simulateStep_step, bind_pure_left, simulate_eq_iter]

theorem simulate_step {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} (h : Handler E F) (t : ITree E α) :
    WeakBisim (simulate h (step t)) (simulate h t) := by
  rw [simulate_step_eq]
  exact step_weakBisim _

/-- Auxiliary strong equation: feeding a "pure-`.inl`"-wrapped `bind u` into
the `simulate` iteration collapses to `bind u` over the step-guarded
`simulate` of the continuations.

The statement is generalised over `u` so that the coinduction is closed under
continuation subtrees. -/
private theorem corec_iter_simulateStep_bind_pureInl
    {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {γ : Type uγ}
    (h : Handler E F) (k : γ → ITree E α) (u : ITree F γ) :
    ITree.corec (iterStep (simulateStep h))
        (bind u (fun b : γ => (pure (.inl (k b)) : ITree F (ITree E α ⊕ α)))) =
      bind u (fun b => step (simulate h (k b))) := by
  refine bisim_of_step
    (fun u => corec (iterStep (simulateStep h)) (bind u fun b => pure (.inl (k b))))
    (fun u => bind u fun b => step (simulate h (k b))) (fun u => ?_) u
  induction u using shape_cases with
  | pure r =>
      rw [bind_pure_left, bind_pure_left, ← simulate_step_eq]
      exact .refl _
  | step u =>
      rw [bind_step, bind_step, eq_step_of_dest (shape'_corec_eq _ (step _) rfl)]
      exact .step u
  | query a c =>
      rw [bind_query, bind_query, eq_query_of_dest (shape'_corec_eq _ (query a _) rfl)]
      exact .query a c

/-- One-step strong unfolding of `simulate` on a query: running `simulate h`
through a `query a k` is the same as binding over `h a` and then resuming
`simulate h (k b)` after a productivity-forced silent step.

This is the strong-bisimulation version of `simulate_query` and the key
lemma for rewriting `simulate` on event-headed trees. -/
theorem simulate_query_eq_bind {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (h : Handler E F) (a : E.A) (k : E.B a → ITree E α) :
    simulate h (query a k) = bind (h a) (fun b => step (simulate h (k b))) := by
  rw [simulate_eq_iter, iter_unfold, simulateStep_query, bind_assoc]
  simp only [bind_pure_left, simulate_eq_iter]

theorem simulate_query {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} (h : Handler E F) (a : E.A) (k : E.B a → ITree E α) :
    WeakBisim (simulate h (query a k))
      (bind (h a) (fun b => simulate h (k b))) := by
  rw [simulate_query_eq_bind]
  exact bind_weakBisim_cont (fun b => step_weakBisim _)

/-! ### Relational congruence of simulation -/

/-- Simulation preserves finite silent-step stripping. -/
theorem TauSteps.simulate {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα} {t t' : ITree E α}
    (ht : TauSteps t t') (h : Handler E F) :
    TauSteps (ITree.simulate h t) (ITree.simulate h t') := by
  induction ht with
  | refl _ => exact .refl _
  | @step t _ c ht _ ih =>
      obtain rfl := eq_step_of_dest ht
      rw [simulate_step_eq]
      exact TauSteps.step (fun _ => ITree.simulate h (c PUnit.unit))
        (shape'_step _) ih

/-- Interpreting both sides through the same handler preserves relational
weak bisimulation. The return relation and both return universes are
unchanged; the source and target event universes are independent. -/
theorem simulate_weakBisimRel {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
    {RR : α → β → Prop} (h : Handler E F) {t : ITree E α} {s : ITree E β}
    (hts : WeakBisimRel RR t s) :
    WeakBisimRel RR (simulate h t) (simulate h s) := by
  let R : ITree F α → ITree F β → Prop := fun x y =>
    (∃ t s, WeakBisimRel RR t s ∧ x = simulate h t ∧ y = simulate h s) ∨
    (∃ (γ : Type uEB) (u : ITree F γ) (k : γ → ITree E α) (k' : γ → ITree E β),
      (∀ b, WeakBisimRel RR (k b) (k' b)) ∧
      x = bind u (fun b => step (simulate h (k b))) ∧
      y = bind u (fun b => step (simulate h (k' b))))
  -- Traverse the output `u` of the handler.
  have hbind {γ : Type uEB} (u : ITree F γ) (k : γ → ITree E α) (k' : γ → ITree E β)
      (hkk' : ∀ b, WeakBisimRel RR (k b) (k' b)) :
      MatchRel RR R (bind u fun b => step (simulate h (k b)))
        (bind u fun b => step (simulate h (k' b))) := by
    induction u using shape_cases with
    | pure r =>
        rw [bind_pure_left, bind_pure_left]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inl ⟨k r, k' r, hkk' r, rfl, rfl⟩)
    | step u =>
        rw [bind_step, bind_step]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inr ⟨γ, u, k, k', hkk', rfl, rfl⟩)
    | query a c =>
        rw [bind_query, bind_query]
        exact .query a _ _ (shape'_query _ _) (shape'_query _ _)
          fun b => Or.inr ⟨γ, c b, k, k', hkk', rfl, rfl⟩
  refine WeakBisimRel.coinduct RR R ?_ (Or.inl ⟨t, s, hts, rfl, rfl⟩)
  rintro _ _ (⟨t, s, hts, rfl, rfl⟩ | ⟨γ, u, k, k', hkk', rfl, rfl⟩)
  · obtain ⟨t', s', ht, hs, M⟩ := hts.dest
    replace ht := ht.simulate h
    replace hs := hs.simulate h
    cases M with
    | pure r r' hrr ht' hs' =>
        rw [eq_pure_of_dest ht', simulate_pure] at ht
        rw [eq_pure_of_dest hs', simulate_pure] at hs
        exact ⟨_, _, ht, hs, .pure r r' hrr (shape'_pure r) (shape'_pure r')⟩
    | tau ct cs ht' hs' hcont =>
        rw [eq_step_of_dest ht', simulate_step_eq] at ht
        rw [eq_step_of_dest hs', simulate_step_eq] at hs
        exact ⟨_, _, ht, hs, .tau _ _ (shape'_step _) (shape'_step _)
          (Or.inl ⟨_, _, hcont, rfl, rfl⟩)⟩
    | query a c c' ht' hs' hcont =>
        rw [eq_query_of_dest ht', simulate_query_eq_bind] at ht
        rw [eq_query_of_dest hs', simulate_query_eq_bind] at hs
        exact ⟨_, _, ht, hs, hbind (h a) c c' hcont⟩
  · exact ⟨_, _, .refl _, .refl _, hbind u k k' hkk'⟩

/-! ### `simulate` is monadic and identity-preserving -/

/-- Running a tree through the identity handler yields a weakly bisimilar tree. -/
theorem simulate_id {E : PFunctor.{uEA, uEB}} {α : Type uα}
    (t : ITree E α) :
    WeakBisim (simulate (Handler.id E) t) t := by
  refine WeakBisim.coinduct
    (fun x y => x = simulate (Handler.id E) y ∨
      x = step (simulate (Handler.id E) y))
    ?_ (Or.inl rfl)
  rintro x y hxy
  have hxx' : TauSteps x (simulate (Handler.id E) y) := by
    rcases hxy with rfl | rfl
    · exact TauSteps.refl _
    · exact TauSteps.one _ (shape'_step _)
  induction y using shape_cases with
  | pure r =>
      rw [simulate_pure] at hxx'
      exact ⟨_, _, hxx', .refl _, .pure r (shape'_pure r) (shape'_pure r)⟩
  | step y =>
      rw [simulate_step_eq] at hxx'
      exact ⟨_, _, hxx', .refl _, .tau _ _ (shape'_step _) (shape'_step _) (Or.inl rfl)⟩
  | query a c =>
      rw [simulate_query_eq_bind, show Handler.id E a = query a pure from rfl, bind_query] at hxx'
      simp only [bind_pure_left] at hxx'
      exact ⟨_, _, hxx', .refl _,
        .query a _ _ (shape'_query _ _) (shape'_query _ _) fun _ => Or.inr rfl⟩

/-! ### Handler-composition identities -/

/-- Postcomposing a handler with the trivial handler is pointwise weakly
equivalent to the original handler. -/
theorem Handler.id_comp_apply {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} (h : Handler E F) (a : E.A) :
    WeakBisim ((Handler.id F).comp h a) (h a) :=
  simulate_id (h a)

/-- Precomposing a handler with the trivial handler is pointwise weakly
equivalent to the original handler. -/
theorem Handler.comp_id_apply {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} (h : Handler E F) (a : E.A) :
    WeakBisim (h.comp (Handler.id E) a) (h a) := by
  change WeakBisim (simulate h (lift a)) (h a)
  simpa only [lift, simulate_pure, bind_pure_right] using
    (simulate_query h a (fun b => pure b))

/-- `simulate` distributes over `bind`, up to weak bisimilarity. The `step`
wrappers that appear after the coinductive unfolding are absorbed by the
weakness of `≈`.

The witness is a three-disjunct coinductive relation:
* the diagonal `x = y` for the pure-leaf alignment;
* the main "split at a top-level source tree `t`" disjunct;
* an auxiliary disjunct for traversing inside `h a`, the handler's output
  at a source-side `query a ...` node. This is what lets the coinductive
  step close when the source tree is query-headed and `simulate`'s
  productivity-forced silent step is emitted on the handler-output side. -/
theorem simulate_bind {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {α : Type uα} {β : Type uβ}
    (h : Handler E F) (t : ITree E α) (k : α → ITree E β) :
    WeakBisim (simulate h (bind t k))
      (bind (simulate h t) (fun a => simulate h (k a))) := by
  let R : ITree F β → ITree F β → Prop := fun x y =>
    x = y ∨
    (∃ t : ITree E α,
      x = simulate h (bind t k) ∧
      y = bind (simulate h t) (fun a => simulate h (k a))) ∨
    (∃ (γ : Type uEB) (u : ITree F γ) (f : γ → ITree E α),
      x = bind u (fun b => step (simulate h (bind (f b) k))) ∧
      y = bind u (fun b => step (bind (simulate h (f b)) (fun a => simulate h (k a)))))
  -- Diagonal case.
  have hdiag (x : ITree F β) : Match R x x := by
    induction x using shape_cases with
    | pure r => exact .pure r (shape'_pure r) (shape'_pure r)
    | step x => exact .tau _ _ (shape'_step x) (shape'_step x) (Or.inl rfl)
    | query a c => exact .query a _ _ (shape'_query a c) (shape'_query a c) fun _ => Or.inl rfl
  -- Auxiliary disjunct: split on `u`.
  have hbind {γ : Type uEB} (u : ITree F γ) (f : γ → ITree E α) :
      Match R (bind u fun b => step (simulate h (bind (f b) k)))
        (bind u fun b => step (bind (simulate h (f b)) fun a => simulate h (k a))) := by
    induction u using shape_cases with
    | pure r =>
        rw [bind_pure_left, bind_pure_left]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inr (Or.inl ⟨f r, rfl, rfl⟩))
    | step u =>
        rw [bind_step, bind_step]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inr (Or.inr ⟨γ, u, f, rfl, rfl⟩))
    | query a c =>
        rw [bind_query, bind_query]
        exact .query a _ _ (shape'_query _ _) (shape'_query _ _)
          fun b => Or.inr (Or.inr ⟨γ, c b, f, rfl, rfl⟩)
  refine WeakBisim.coinduct R (fun x y hxy => ⟨x, y, .refl _, .refl _, ?_⟩)
    (Or.inr (Or.inl ⟨t, rfl, rfl⟩))
  rcases hxy with rfl | ⟨t, rfl, rfl⟩ | ⟨γ, u, f, rfl, rfl⟩
  · exact hdiag x
  · -- Main disjunct: split on `t`.
    induction t using shape_cases with
    | pure r =>
        rw [bind_pure_left, simulate_pure, bind_pure_left]
        exact hdiag _
    | step t =>
        rw [bind_step, simulate_step_eq, simulate_step_eq, bind_step]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inr (Or.inl ⟨t, rfl, rfl⟩))
    | query a c =>
        rw [bind_query, simulate_query_eq_bind, simulate_query_eq_bind, bind_assoc]
        simp only [bind_step]
        exact hbind (h a) c
  · exact hbind u f

/-! ### Composition of simulation -/

/-- Sequential simulation agrees with simulation through the composite
handler, up to weak bisimulation.

The proof uses three coinductive phases: source-tree traversal, traversal
inside the first handler's output, and traversal inside the second handler's
output. The latter two phases make the productivity-forced silent steps
explicit instead of relying on an unproved up-to-bind principle. -/
theorem simulate_comp {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {G : PFunctor.{uGA, uGB}} {α : Type uα}
    (outer : Handler F G) (inner : Handler E F) (t : ITree E α) :
    WeakBisim (simulate outer (simulate inner t))
      (simulate (outer.comp inner) t) := by
  let R : ITree G α → ITree G α → Prop := fun x y =>
    (∃ t : ITree E α,
      x = simulate outer (simulate inner t) ∧
      y = simulate (outer.comp inner) t) ∨
    (∃ (γ : Type uEB) (u : ITree F γ) (k : γ → ITree E α),
      x = simulate outer (bind u (fun b => step (simulate inner (k b)))) ∧
      y = bind (simulate outer u) (fun b => step (simulate (outer.comp inner) (k b)))) ∨
    (∃ (γ : Type uEB) (δ : Type uFB) (w : ITree G δ) (q : δ → ITree F γ) (k : γ → ITree E α),
      x = bind w (fun z => step (simulate outer
        (bind (q z) (fun b => step (simulate inner (k b)))))) ∧
      y = bind w (fun z => step (bind (simulate outer (q z))
        (fun b => step (simulate (outer.comp inner) (k b))))))
  -- Traverse the output `w` of the second handler.
  have houter {γ : Type uEB} {δ : Type uFB} (w : ITree G δ) (q : δ → ITree F γ)
      (k : γ → ITree E α) :
      Match R
        (bind w fun z => step (simulate outer (bind (q z) fun b => step (simulate inner (k b)))))
        (bind w fun z => step (bind (simulate outer (q z))
          fun b => step (simulate (outer.comp inner) (k b)))) := by
    induction w using shape_cases with
    | pure z =>
        rw [bind_pure_left, bind_pure_left]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inr (Or.inl ⟨γ, q z, k, rfl, rfl⟩))
    | step w =>
        rw [bind_step, bind_step]
        exact .tau _ _ (shape'_step _) (shape'_step _)
          (Or.inr (Or.inr ⟨γ, δ, w, q, k, rfl, rfl⟩))
    | query a c =>
        rw [bind_query, bind_query]
        exact .query a _ _ (shape'_query _ _) (shape'_query _ _)
          fun z => Or.inr (Or.inr ⟨γ, δ, c z, q, k, rfl, rfl⟩)
  -- Traverse the output `u` of the first handler.
  have hinner {γ : Type uEB} (u : ITree F γ) (k : γ → ITree E α) :
      Match R (simulate outer (bind u fun b => step (simulate inner (k b))))
        (bind (simulate outer u) fun b => step (simulate (outer.comp inner) (k b))) := by
    induction u using shape_cases with
    | pure r =>
        rw [bind_pure_left, simulate_step_eq, simulate_pure, bind_pure_left]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inl ⟨k r, rfl, rfl⟩)
    | step u =>
        rw [bind_step, simulate_step_eq, simulate_step_eq, bind_step]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inr (Or.inl ⟨γ, u, k, rfl, rfl⟩))
    | query a c =>
        rw [bind_query, simulate_query_eq_bind, simulate_query_eq_bind, bind_assoc]
        simp only [bind_step]
        exact houter (outer a) c k
  refine WeakBisim.coinduct R (fun x y hxy => ⟨x, y, .refl _, .refl _, ?_⟩)
    (Or.inl ⟨t, rfl, rfl⟩)
  rcases hxy with ⟨t, rfl, rfl⟩ | ⟨γ, u, k, rfl, rfl⟩ | ⟨γ, δ, w, q, k, rfl, rfl⟩
  · -- Traverse the source tree `t`.
    induction t using shape_cases with
    | pure r =>
        rw [simulate_pure, simulate_pure, simulate_pure]
        exact .pure r (shape'_pure r) (shape'_pure r)
    | step t =>
        rw [simulate_step_eq, simulate_step_eq, simulate_step_eq]
        exact .tau _ _ (shape'_step _) (shape'_step _) (Or.inl ⟨t, rfl, rfl⟩)
    | query a c =>
        rw [simulate_query_eq_bind, simulate_query_eq_bind]
        exact hinner (inner a) c
  · exact hinner u k
  · exact houter w q k

/-- Handler composition is associative pointwise up to weak bisimulation. -/
theorem Handler.comp_assoc_apply {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {G : PFunctor.{uGA, uGB}}
    {H : PFunctor.{uHA, uHB}}
    (third : Handler G H) (second : Handler F G) (first : Handler E F)
    (a : E.A) :
    WeakBisim (third.comp (second.comp first) a)
      ((third.comp second).comp first a) :=
  simulate_comp third second (first a)

/-! ### One-step unfoldings of `mapSpec`

These equations specialize the resumption lens laws to the visible and silent events. -/

@[simp] theorem mapSpec_pure {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (φ : PFunctor.Lens E F) (r : α) :
    mapSpec φ (pure (F := E) r) = pure r := by
  apply toM_injective
  exact PFunctor.Resumption.mapLens_pure (PFunctor.Lens.sumMap φ PFunctor.Lens.unitComparison) r

@[simp] theorem mapSpec_step {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (φ : PFunctor.Lens E F) (t : ITree E α) :
    mapSpec φ (step t) = step (mapSpec φ t) := by
  apply toM_injective
  exact PFunctor.Resumption.mapLens_query (PFunctor.Lens.sumMap φ PFunctor.Lens.unitComparison)
    (.inr PUnit.unit) (fun _ => t.toM)

/-- Relabel a query along the lens and pull each target reply back before continuing. -/
@[simp] theorem mapSpec_query {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (φ : PFunctor.Lens E F) (a : E.A) (k : E.B a → ITree E α) :
    mapSpec φ (query a k) =
      query (φ.toFunA a) (fun b => mapSpec φ (k (φ.toFunB a b))) := by
  apply toM_injective
  exact PFunctor.Resumption.mapLens_query (PFunctor.Lens.sumMap φ PFunctor.Lens.unitComparison)
    (.inl a) (fun b => (k b).toM)

/-! ### Functoriality of `mapSpec` -/

/-- Relabelling along the identity lens leaves the tree equal to the original. -/
theorem mapSpec_id {E : PFunctor.{uEA, uEB}} {α : Type uα}
    (t : ITree E α) :
    mapSpec (PFunctor.Lens.id E) t = t := by
  apply toM_injective
  change PFunctor.Resumption.mapLens
    (PFunctor.Lens.sumMap (PFunctor.Lens.id E) (PFunctor.Lens.id _)) t.toM = t.toM
  rw [PFunctor.Lens.sumMap_id, PFunctor.Resumption.mapLens_id]

/-- Computing one `shape'` step of `mapSpec`, in terms of `mapSpecStep`. -/
theorem shape'_mapSpec {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (φ : PFunctor.Lens E F) (u : ITree E α) :
    shape' (mapSpec φ u) =
      .mk (mapSpecStep φ u).fst (fun b => mapSpec φ ((mapSpecStep φ u).snd b)) := by
  induction u using shape_cases with
  | pure r => rw [mapSpec_pure, shape'_pure, mapSpecStep_pure]; congr 1; funext b; exact b.elim
  | step t => rw [mapSpec_step, shape'_step, mapSpecStep_step]; rfl
  | query a k => rw [mapSpec_query, shape'_query, mapSpecStep_query]; rfl

/-- The resumption lens satisfies the corecursor equation for relabelling a tree. -/
theorem mapSpec_eq_corec {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (φ : PFunctor.Lens E F) :
    mapSpec (α := α) φ = corec (mapSpecStep φ) :=
  corec_unique _ _ (shape'_mapSpec φ)

open scoped PFunctor in
/-- Relabelling along a composite lens equals relabelling in two successive passes. -/
theorem mapSpec_comp {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
    {G : PFunctor.{uGA, uGB}} {α : Type uα}
    (φ : PFunctor.Lens E F) (ψ : PFunctor.Lens F G) (t : ITree E α) :
    mapSpec (ψ ∘ₗ φ) t = mapSpec ψ (mapSpec φ t) := by
  apply toM_injective
  change PFunctor.Resumption.mapLens _ t.toM =
    PFunctor.Resumption.mapLens _ (PFunctor.Resumption.mapLens _ t.toM)
  rw [PFunctor.Resumption.mapLens_mapLens, PFunctor.Lens.sumMap_comp_sumMap]
  rfl

/-! ### Monad-morphism laws for `mapSpec`

Relabelling commutes with binding and guarded iteration as equalities. -/

/-- Relabelling a sequence equals sequencing the relabelled tree and continuations. -/
theorem mapSpec_bind {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
    (φ : PFunctor.Lens E F)
    (t : ITree E α) (k : α → ITree E β) :
    mapSpec φ (bind t k) = bind (mapSpec φ t) (fun a => mapSpec φ (k a)) := by
  apply toM_injective
  exact PFunctor.Resumption.mapLens_bind (PFunctor.Lens.sumMap φ PFunctor.Lens.unitComparison)
    t.toM (fun a => (k a).toM)

/-- Relabelling a loop equals iterating the relabelled loop body. -/
theorem mapSpec_iter {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
    (φ : PFunctor.Lens E F)
    (body : β → ITree E (β ⊕ α)) (init : β) :
    mapSpec φ (iter body init) = iter (fun j => mapSpec φ (body j)) init := by
  -- Each side runs the relabelled body once, then restarts on `inl` and returns on `inr`.
  have h₁ (b : β) := (congrArg (mapSpec φ) (iter_unfold body b)).trans (mapSpec_bind φ _ _)
  have h₂ (b : β) := iter_unfold (fun j => mapSpec φ (body j)) b
  rw [h₁, h₂]
  refine bisim_of_step (fun t => bind t _) (fun t => bind t _) (fun t => ?_) (mapSpec φ (body init))
  induction t using shape_cases with
  | pure rj =>
      simp only [bind_pure_left]
      cases rj with
      | inl j =>
          simp only [mapSpec_step]
          rw [h₁, h₂]
          exact .step (mapSpec φ (body j))
      | inr r =>
          simp only [mapSpec_pure]
          exact .refl _
  | step t =>
      simp only [bind_step]
      exact .step t
  | query a k =>
      simp only [bind_query]
      exact .query a k

/-! ### Derived `mapSpec` lemmas

These follow directly from `mapSpec_bind` + `mapSpec_pure`. -/

@[simp] theorem mapSpec_map {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
    (φ : PFunctor.Lens E F) (f : α → β) (t : ITree E α) :
    mapSpec φ (ITree.map f t) = ITree.map f (mapSpec φ t) := by
  simp only [ITree.map, mapSpec_bind, mapSpec_pure]

theorem mapSpec_functorMap {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α β : Type u}
    (φ : PFunctor.Lens E F) (f : α → β)
    (t : ITree E α) : mapSpec φ (f <$> t) = f <$> mapSpec φ t :=
  mapSpec_map φ f t

@[simp] theorem mapSpec_cat {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα} {β : Type uβ}
    {γ : Type uγ} (φ : PFunctor.Lens E F)
    (f : α → ITree E β) (g : β → ITree E γ) (a : α) :
    mapSpec φ (ITree.cat f g a) =
      ITree.cat (mapSpec φ ∘ f) (mapSpec φ ∘ g) a :=
  mapSpec_bind φ (f a) g

/-- `mapSpec` distributes over `Seq.seq`, i.e. it is an Applicative
morphism. Falls out of `mapSpec_bind` + `mapSpec_functorMap` after unfolding
the default `seq` of `Monad (ITree F)` to `bind`. -/
@[simp] theorem mapSpec_seq {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α β : Type u}
    (φ : PFunctor.Lens E F) (mf : ITree E (α → β))
    (mx : ITree E α) :
    mapSpec φ (mf <*> mx) = mapSpec φ mf <*> mapSpec φ mx := by
  simp only [seq_eq_bind_map, bind_eq_bind, mapSpec_bind, mapSpec_functorMap]

/-! ### Relating `simulate` and `mapSpec` -/

/-- Simulating with a lens's handler yields a tree weakly bisimilar to relabelling along the
lens. -/
theorem simulate_ofLens {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {α : Type uα}
    (φ : PFunctor.Lens E F) (t : ITree E α) :
    WeakBisim (simulate (Handler.ofLens φ) t) (mapSpec φ t) := by
  refine WeakBisim.coinduct
    (fun x y => (∃ t : ITree E α,
        x = simulate (Handler.ofLens φ) t ∧ y = mapSpec φ t) ∨
      (∃ t : ITree E α,
        x = step (simulate (Handler.ofLens φ) t) ∧ y = mapSpec φ t))
    ?_ (Or.inl ⟨t, rfl, rfl⟩)
  rintro x y hxy
  obtain ⟨t, hxx', rfl⟩ : ∃ t,
      TauSteps x (simulate (Handler.ofLens φ) t) ∧ y = mapSpec φ t := by
    rcases hxy with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · exact ⟨t, TauSteps.refl _, rfl⟩
    · exact ⟨t, TauSteps.one _ (shape'_step _), rfl⟩
  induction t using shape_cases with
  | pure r =>
      rw [simulate_pure] at hxx'
      rw [mapSpec_pure]
      exact ⟨_, _, hxx', .refl _, .pure r (shape'_pure r) (shape'_pure r)⟩
  | step t =>
      rw [simulate_step_eq] at hxx'
      rw [mapSpec_step]
      exact ⟨_, _, hxx', .refl _,
        .tau _ _ (shape'_step _) (shape'_step _) (Or.inl ⟨t, rfl, rfl⟩)⟩
  | query a c =>
      rw [simulate_query_eq_bind, Handler.ofLens_apply, bind_query] at hxx'
      simp only [bind_pure_left] at hxx'
      rw [mapSpec_query]
      exact ⟨_, _, hxx', .refl _, .query (φ.toFunA a) _ _ (shape'_query _ _) (shape'_query _ _)
        fun b => Or.inr ⟨c (φ.toFunB a b), rfl, rfl⟩⟩

open scoped PFunctor in
/-- Composition of pure-renaming handlers agrees pointwise, up to weak
bisimilarity, with composition of their underlying lenses. -/
theorem Handler.ofLens_comp_apply {E : PFunctor.{uEA, uEB}}
    {F : PFunctor.{uFA, uFB}} {G : PFunctor.{uGA, uGB}}
    (φ : PFunctor.Lens E F)
    (ψ : PFunctor.Lens F G) (a : E.A) :
    WeakBisim ((Handler.ofLens ψ).comp (Handler.ofLens φ) a)
      (Handler.ofLens (ψ ∘ₗ φ) a) := by
  simpa only [Handler.comp_apply, Handler.ofLens_apply, mapSpec_query, mapSpec_pure,
    PFunctor.Lens.comp, Function.comp_apply] using
    (simulate_ofLens ψ (Handler.ofLens φ a))

end ITree

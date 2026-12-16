/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Semantics

/-!
# Cost of the terms of D

The cost of a term in an environment is the worst-case cost (`CostD.cost`) of its evaluation:
the largest sum, along a branch of the evaluation, of the prices of the steps and the charges of
the calls. A call of the operation `e` at an argument is charged by `q`. The steps that are
priced are those of the weak call-by-value λ-calculus L of Forster, Kunze and Roth [FKR20]. Their
prices are parameters, the fields of `Price`: `Price.step` for a β-step and `Price.prim` for a
primitive operation at the data of its argument. The intended instance prices a β-step at one and
an arithmetic operation by the size of its argument.

Each constructor that takes a step has an equation for its cost, in which a subterm is charged
through the cost-to-go `CostD.costWith` of its evaluation: each value the subterm can return is
charged the cost of what follows. Where the subterms evaluate to values without a step, the
`_of_eval` forms give the cost directly. In an ordered monoid the `_le` forms bound the cost by
the costs of the subterms and the worst case over their values.

## Main definitions

* `Tm.cost`: the cost of a term in an environment.

## Main statements

* `Tm.cost_var`, `Tm.cost_lam`, `Tm.cost_lit`, `Tm.cost_natLit`: variables, abstractions and
  literals are free.
* `Tm.cost_app`, `Tm.cost_letE`, `Tm.cost_seq`, `Tm.cost_prim`, `Tm.cost_case`,
  `Tm.cost_iter`, `Tm.cost_query`: the cost of each constructor that takes a step.
* `cost_iterT_succ`, `cost_iterT_le`: a round of an iteration, and `n` rounds of a function of
  cost at most `d` cost at most `n • (π.step + d)`.
* `Tm.cost_app_of_eval`, `Tm.cost_letE_of_eval`, `Tm.cost_seq_of_eval`,
  `Tm.cost_iter_of_eval`: the cost when the subterms evaluate to values without a step.
* `Tm.cost_app_le`, `Tm.cost_letE_le`, `Tm.cost_seq_le`, `Tm.cost_prim_le`,
  `Tm.cost_case_le`, `Tm.cost_query_le`: upper bounds in an ordered monoid.

## References

* [FKR20] Forster, Kunze and Roth, *The weak call-by-value λ-calculus is
  reasonable for both time and space*, POPL 2020.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

variable {B : Ground.{u}} {E : Effect B} {ω : Type u} {Γ : List (Ty B.G)} {a b c : Ty B.G}

/-! ## Iteration -/

section IterT

variable [Add ω] [Zero ω] [CompleteLattice ω] (q : E.toPFunctor.A → ω) (π : Price B ω)
  (f : Val B (Ticked E.toPFunctor ω) (.arr c c)) (i : Val B (Ticked E.toPFunctor ω) c)

/-- No round of an iteration is free. -/
@[simp] theorem cost_iterT_zero : cost q (iterT (Runner.timed E ω) π f i 0) = 0 := rfl

/-- A further round of an iteration: each value of the rounds before it is charged one step and
the cost of `f` at the value. -/
theorem cost_iterT_succ (n : ℕ) :
    cost q (iterT (Runner.timed E ω) π f i (n + 1)) =
      costWith q (iterT (Runner.timed E ω) π f i n) fun s => π.step + cost q (f s) := by
  simp only [iterT_succ, Runner.timed_step, cost_bind, costWith_tick]

end IterT

/-- `n` rounds of a function whose cost is at most `d` at every value cost at most
`n • (π.step + d)`. -/
theorem cost_iterT_le [AddMonoid ω] [CompleteLattice ω] [AddLeftMono ω] [AddRightMono ω]
    (q : E.toPFunctor.A → ω) (π : Price B ω) (f : Val B (Ticked E.toPFunctor ω) (.arr c c))
    (i : Val B (Ticked E.toPFunctor ω) c) {d : ω} (hf : ∀ s, cost q (f s) ≤ d) (n : ℕ) :
    cost q (iterT (Runner.timed E ω) π f i n) ≤ n • (π.step + d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cost_iterT_succ, succ_nsmul]
    exact (costWith_le_cost_add q _ _).trans
      (add_le_add ih (iSup_le fun s => add_le_add le_rfl (hf s)))

namespace Tm

/-- The cost of the term `t` in the environment `η`: the worst-case cost of its evaluation, with
the calls charged by `q` and the steps priced by `π`. -/
@[expose] noncomputable def cost [Add ω] [Zero ω] [CompleteLattice ω] (q : E.toPFunctor.A → ω)
    (π : Price B ω) (t : Tm E Γ a) (η : Env (Val B (Ticked E.toPFunctor ω)) Γ) : ω :=
  CostD.cost q (t.eval π η)

/-! ## The cost of each constructor -/

section Equations

variable [Add ω] [Zero ω] [CompleteLattice ω] (q : E.toPFunctor.A → ω) (π : Price B ω)
  (η : Env (Val B (Ticked E.toPFunctor ω)) Γ)

/-- A variable is free. -/
@[simp] theorem cost_var (x : ScopedVar Γ a) : (Tm.var (E := E) x).cost q π η = 0 := rfl

/-- An abstraction is free. -/
@[simp] theorem cost_lam (body : Tm E (a :: Γ) b) : (Tm.lam body).cost q π η = 0 := rfl

/-- A literal is free. -/
@[simp] theorem cost_lit (g : B.G) (v : B.den g) : (Tm.lit (E := E) g v).cost q π η = 0 := rfl

/-- A natural-number literal is free. -/
@[simp] theorem cost_natLit (n : ℕ) : (Tm.natLit (E := E) n).cost q π η = 0 := rfl

/-- An application costs its function, then its argument, then one step and the closure at the
value of the argument. -/
theorem cost_app (f : Tm E Γ (.arr a b)) (x : Tm E Γ a) :
    (Tm.app f x).cost q π η =
      costWith q (f.eval π η) fun g =>
        costWith q (x.eval π η) fun v => π.step + CostD.cost q (g v) := by
  simp only [Tm.cost, eval_app, CostD.cost_bind, costWith_tick]

/-- A `letE` costs its bound term, then one step and its body at the value. -/
theorem cost_letE (e : Tm E Γ a) (body : Tm E (a :: Γ) b) :
    (Tm.letE e body).cost q π η =
      costWith q (e.eval π η) fun v => π.step + body.cost q π (Env.cons v η) := by
  simp only [Tm.cost, eval_letE, CostD.cost_bind, costWith_tick]

/-- A `seq` costs its first term, then one step and its second term. -/
theorem cost_seq (e : Tm E Γ a) (body : Tm E Γ b) :
    (Tm.seq e body).cost q π η = costWith q (e.eval π η) fun _ => π.step + body.cost q π η := by
  simp only [Tm.cost, eval_seq, CostD.cost_bind, costWith_tick]

/-- A `case` costs its scrutinee, then one step and the branch of the side of the value. -/
theorem cost_case (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c) :
    (Tm.case s l r).cost q π η =
      costWith q (s.eval π η) fun v => π.step +
        Sum.elim (fun x => l.cost q π (Env.cons x η)) (fun y => r.cost q π (Env.cons y η)) v := by
  simp only [Tm.cost, eval_case, CostD.cost_bind, costWith_tick]
  congr 1
  funext v
  cases v <;> rfl

/-- An `iter` costs its counter, its function and its seed, then the iteration. -/
theorem cost_iter (n : Tm E Γ .nat) (f : Tm E Γ (.arr c c)) (i : Tm E Γ c) :
    (Tm.iter n f i).cost q π η =
      costWith q (n.eval π η) fun k => costWith q (f.eval π η) fun g =>
        costWith q (i.eval π η) fun v =>
          CostD.cost q (iterT (Runner.timed E ω) π g v k.down) := by
  simp only [Tm.cost, eval_iter, CostD.cost_bind]

/-- An application whose function and argument evaluate to the closure `g` and the value `v`
without a step or a call costs one step plus the closure at `v`. -/
theorem cost_app_of_eval (f : Tm E Γ (.arr a b)) (x : Tm E Γ a)
    {g : Val B (Ticked E.toPFunctor ω) (.arr a b)} {v : Val B (Ticked E.toPFunctor ω) a}
    (hf : f.eval π η = pure g) (hx : x.eval π η = pure v) :
    (Tm.app f x).cost q π η = π.step + CostD.cost q (g v) := by
  rw [cost_app, hf, hx, costWith_pure, costWith_pure]

/-- A `letE` whose bound term evaluates to the value `v` without a step or a call costs one step
plus its body at `v`. -/
theorem cost_letE_of_eval (e : Tm E Γ a) (body : Tm E (a :: Γ) b)
    (v : Val B (Ticked E.toPFunctor ω) a) (he : e.eval π η = pure v) :
    (Tm.letE e body).cost q π η = π.step + body.cost q π (Env.cons v η) := by
  rw [cost_letE, he, costWith_pure]

/-- A `seq` whose first term evaluates to a value without a step or a call costs one step plus
its second term. -/
theorem cost_seq_of_eval (e : Tm E Γ a) (body : Tm E Γ b)
    {v : Val B (Ticked E.toPFunctor ω) a} (he : e.eval π η = pure v) :
    (Tm.seq e body).cost q π η = π.step + body.cost q π η := by
  rw [cost_seq, he, costWith_pure]

/-- An `iter` whose counter, function and seed evaluate to values without a step or a call costs
the iteration at these values. -/
theorem cost_iter_of_eval (n : Tm E Γ .nat) (f : Tm E Γ (.arr c c)) (i : Tm E Γ c)
    {k : ULift ℕ} {g : Val B (Ticked E.toPFunctor ω) (.arr c c)}
    {v : Val B (Ticked E.toPFunctor ω) c} (hn : n.eval π η = pure k) (hf : f.eval π η = pure g)
    (hi : i.eval π η = pure v) :
    (Tm.iter n f i).cost q π η = CostD.cost q (iterT (Runner.timed E ω) π g v k.down) := by
  rw [cost_iter, hn, hf, hi, costWith_pure, costWith_pure, costWith_pure]

end Equations

section Monoid

variable [AddMonoid ω] [CompleteLattice ω] (q : E.toPFunctor.A → ω) (π : Price B ω)
  (η : Env (Val B (Ticked E.toPFunctor ω)) Γ)

/-- A primitive operation costs its argument, then its price at the data of the argument. -/
theorem cost_prim {a b : FOTy B.G} (p : B.Prim a b) (x : Tm E Γ a.toTy) :
    (Tm.prim p x).cost q π η = costWith q (x.eval π η) fun v => π.prim p (Val.toData a v) := by
  simp only [Tm.cost, eval_prim, CostD.cost_bind, costWith_tick, CostD.cost_pure, add_zero]

/-- A call costs its argument, then the charge of the call at the data of the argument, where the
least cost is zero. -/
theorem cost_query [CanonicallyOrderedAdd ω] (e : E.E) (x : Tm E Γ (E.dom e).toTy) :
    (Tm.query e x).cost q π η =
      costWith q (x.eval π η) fun v => q ⟨e, Val.toData (E.dom e) v⟩ := by
  simp only [Tm.cost, eval_query, CostD.cost_bind, CostD.cost_pure, ← cost_eq_costWith,
    cost_call]

/-! ## Upper bounds -/

variable [AddLeftMono ω] [AddRightMono ω]

/-- An application costs at most its function plus, at the worst closure, its argument plus, at
the worst value, one step and the closure at the value. -/
theorem cost_app_le (f : Tm E Γ (.arr a b)) (x : Tm E Γ a) :
    (Tm.app f x).cost q π η ≤
      f.cost q π η + ⨆ g : Val B (Ticked E.toPFunctor ω) (.arr a b),
        (x.cost q π η + ⨆ v, (π.step + CostD.cost q (g v))) := by
  rw [cost_app]
  exact (costWith_le_cost_add q _ _).trans
    (add_le_add le_rfl (iSup_mono fun g => costWith_le_cost_add q _ _))

/-- A `letE` costs at most its bound term plus one step and its body at the worst value. -/
theorem cost_letE_le (e : Tm E Γ a) (body : Tm E (a :: Γ) b) :
    (Tm.letE e body).cost q π η ≤
      e.cost q π η + ⨆ v, (π.step + body.cost q π (Env.cons v η)) := by
  rw [cost_letE]
  exact costWith_le_cost_add q _ _

/-- A `seq` costs at most its first term plus one step and its second term. -/
theorem cost_seq_le (e : Tm E Γ a) (body : Tm E Γ b) :
    (Tm.seq e body).cost q π η ≤ e.cost q π η + (π.step + body.cost q π η) := by
  rw [cost_seq]
  exact (costWith_le_cost_add q _ _).trans (add_le_add le_rfl (iSup_le fun _ => le_rfl))

/-- A primitive operation costs at most its argument plus its price at the worst data. -/
theorem cost_prim_le {a b : FOTy B.G} (p : B.Prim a b) (x : Tm E Γ a.toTy) :
    (Tm.prim p x).cost q π η ≤ x.cost q π η + ⨆ d, π.prim p d := by
  rw [cost_prim]
  exact (costWith_le_cost_add q _ _).trans
    (add_le_add le_rfl (iSup_le fun v => le_iSup (π.prim p) (Val.toData a v)))

/-- A `case` costs at most its scrutinee plus one step and the worse of its branches, each at
its worst value. -/
theorem cost_case_le (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c) :
    (Tm.case s l r).cost q π η ≤
      s.cost q π η + (π.step +
        ((⨆ x, l.cost q π (Env.cons x η)) ⊔ ⨆ y, r.cost q π (Env.cons y η))) := by
  rw [cost_case]
  refine (costWith_le_cost_add q _ _).trans
    (add_le_add le_rfl (iSup_le fun v => add_le_add le_rfl ?_))
  cases v with
  | inl x => exact le_sup_of_le_left (le_iSup (fun x => l.cost q π (Env.cons x η)) x)
  | inr y => exact le_sup_of_le_right (le_iSup (fun y => r.cost q π (Env.cons y η)) y)

/-- A call costs at most its argument plus the charge of the call at the worst data, where the
least cost is zero. -/
theorem cost_query_le [CanonicallyOrderedAdd ω] (e : E.E) (x : Tm E Γ (E.dom e).toTy) :
    (Tm.query e x).cost q π η ≤ x.cost q π η + ⨆ d, q ⟨e, d⟩ := by
  rw [cost_query]
  exact (costWith_le_cost_add q _ _).trans
    (add_le_add le_rfl (iSup_le fun v => le_iSup (fun d => q ⟨e, d⟩) (Val.toData (E.dom e) v)))

end Monoid

end Tm

end IPFunctor.CostD

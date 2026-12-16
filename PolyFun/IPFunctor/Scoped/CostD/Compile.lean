/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
public import PolyFun.IPFunctor.Scoped.CostD.Uses
public import PolyFun.Realizability.Silent
import PolyFun.IPFunctor.Scoped.CostD.LeafBound

/-!
# Compiling first-order terms of D to polynomial runs

`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` states that a fixed first-order term of the
cost language D compiles to a polynomial run with silent calls, in any step class that represents
the leaves of the term's values and admits its primitives: the term's denotation, as a program over
the calls of its effect signature, has a polynomial run that makes extra calls on the silent summand
`PFunctor.y` (`IsPolyRealizableWithSilentOn` on every input).

The rounds of the run are the calls of the denotation and the silent calls the run adds. A loop
needs a bound on its rounds by a polynomial in the size of its input (`hrounds`). When each count is
at most its size, as in unary, the rounds left are such a bound. Otherwise a step must cost at least
one, so that the rounds left are at most the cost of the rounds left, which the budget bounds. The
counts need only an admissible test for zero and sizes monotone in the count
(`StepClass.IsNatRep`), as unary and binary counts have. The cost also bounds the space: a value is
built from the leaves of the input, the literals of the term, and the leaves of the results of
primitives and of the answers of calls, and the prices and the call charges cover the sizes of the
last two, up to a constant for each primitive the term applies and each operation.

A primitive and a call take the data of a first-order arity and return such data. The step class
represents that data structurally (`LeafRepr.data`): a pair by its product, a value of a sum by its
sum, the unit by `ρ.unit`, and a ground value by `ρ.ground`. The hypotheses on the primitives,
calls and answers are stated on these representations, and an admissible map converts between a
first-order value of D and its data (`LeafRepr.toData_mem`, `LeafRepr.ofData_mem`).

The type `.nat` has no eliminator but `iter`, and its values are literals or the counter. With a
step of price at least one and an allowed answer to every call, a loop over the counter that the
evaluation reaches costs at least the count. With binary counts this is exponential in the size of
the input, so a cost polynomial in that size leaves no such loop, and the result does not depend on
the counter. This is an argument about the statement, not a theorem of this file.

The conclusion is about the denotation, and the run places its own silent calls, as the rules of
`IsPolyRealizableWithSilentOn` do; it does not fix a visible step at each tick of the evaluation.
The docstring of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` names, for each hypothesis,
the construction that uses it or a term that meets every other hypothesis and has no polynomial run.
`PolyFunTest/IPFunctor/Scoped/CostD/CompileCounterexample.lean` proves two statements false without
`hrounds`: this one, with every other hypothesis, and the one whose machine implements the
evaluation with each tick a visible step, already for a term that makes no calls.

## Main statements

* `IPFunctor.CostD.Tm.FirstOrder.isPolyRealizableWithSilentOn`: a first-order term has a polynomial
  run with silent calls on the environments within a polynomial budget.
* `IPFunctor.CostD.Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`: compilation to a
  polynomial run with silent calls.

## Implementation notes

`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` is
`Tm.FirstOrder.isPolyRealizableWithSilentOn` at the context of a counter and a ground input, with
the budget `bound`; the hypothesis on the cost puts every input within that budget. That theorem
holds in every first-order context: for a polynomial budget `M` on the environments, the first-order
denotation has a polynomial run with silent calls on the environments whose evaluation stays within
`M` along the allowed answers. That domain is needed: the leaves of a result are bounded by the
budget only within it (`Tm.FirstOrder.exists_leafMax_le`), and a call is answered by values whose
size only its charge bounds.

The proof is an induction on `Tm.FirstOrder`, with the primitives of each subterm among those of
the term (`Tm.prims_arg_subset`). The run follows the denotation, read on first-order values
(`Tm.den_letE` and its siblings). A variable is a lookup (`LeafRepr.get_mem`), and a literal is a
constant map. A projection and an injection map the result, and a primitive maps it through the
data of its argument and result. A `letE`, `seq`, pair, `case`, call or loop binds its parts
(`IsPolyRealizableWithSilentOn.bindWith`). Within these binds, a `case` branches on the side of
its scrutinee (`IsPolyRealizableWithSilentOn.branch`), a call is the call rule
(`isPolyRealizableWithSilentOn_call`) at the data of its argument, and a loop is the loop rule
(`IsPolyRealizableWithSilentOn.iterateM`). The budget of a part comes from the budget of the whole
along the evaluator: the continuation of a bind is needed only at the results that the denotation
can return, which are those of the evaluator (`Tm.isChargeBoundUnder_toVal_of_bind`). The loop's
invariant is the budget on the rounds left (`isChargeBoundUnder_iterT_succ`), with the bound on the
leaves of the state that the leaf bound gives at every round.

The loop's rank comes from `hrounds`. When each count is at most its size, it is the number of
rounds left, which the size of the count bounds at the start. A binary count is not at most its
size. When a step costs at least one, the rank is the cost of the rounds left, which a round lowers
by its step (`wpFold_costUnder_iterT_succ`) and the budget bounds at the start. The cost does not
bound the count itself: past a call with no allowed answer the evaluation costs nothing more while
the count goes on, and the rank needs to decrease only along allowed answers.
-/

public section

universe v

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor DynSystem.DynComputation StepClass

variable {B : Ground.{0}} {E : Effect B}

/-! ## Budgets along the evaluator -/

section Budget

/-- The first-order environments whose evaluation of `t` stays within the budget `M` along the
allowed answers. -/
private abbrev Within (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) {Γ : List (Ty B.G)} {a : Ty B.G}
    (t : Tm E Γ a) (M : FOEnv B Γ → ℕ) : Set (FOEnv B Γ) :=
  {η | FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η)) (Sum.elim q id) (allowsLeft allows)
    (M η : ℕ∞)}

/-- The budget `M` on `left` rounds of the loop of `body` from `value`, in the environment `η`. -/
private abbrev RoundsWithin (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) {Γ : List (Ty B.G)} {c : Ty B.G}
    (body : Tm E (c :: Γ) c) (M : FOEnv B Γ → ℕ) (η : FOEnv B Γ) (value : FOVal B c)
    (left : ℕ) : Prop :=
  FreeM.IsChargeBoundUnder (iterT (Runner.timed E ℕ∞) π
    (fun x => body.eval π (Env.cons x (toEnv Γ η))) (toVal c value) left) (Sum.elim q id)
    (allowsLeft allows) (M η : ℕ∞)

variable {π : Price B ℕ∞} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {Γ : List (Ty B.G)} {a b : Ty B.G}
  {x : Tm E Γ a} {t : Tm E Γ b}
  {k : Env (Val B (Ticked E.toPFunctor ℕ∞)) Γ → Val B (Ticked E.toPFunctor ℕ∞) a →
    PFunctor.FreeM (Ticked E.toPFunctor ℕ∞) (Val B (Ticked E.toPFunctor ℕ∞) b)}

/-- The environments within a budget on a term whose evaluation starts with that of `x` are within
that budget on `x`. -/
private theorem within_subset_of_eval_eq_bind (heval : ∀ η, t.eval π η = x.eval π η >>= k η)
    (M : FOEnv B Γ → ℕ) : Within π q allows t M ⊆ Within π q allows x M := fun η hη => by
  have h : FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η)) (Sum.elim q id) (allowsLeft allows)
      (M η : ℕ∞) := hη
  rw [heval] at h
  exact h.of_bind_left

/-- Within a budget on a term whose evaluation starts with that of `x`, the rest is within the
budget at every first-order result that the denotation of `x` can return along the allowed
answers. -/
private theorem isChargeBoundUnder_toVal_of_mem_within
    (heval : ∀ η, t.eval π η = x.eval π η >>= k η) {ha : a.FirstOrder} {M : FOEnv B Γ → ℕ}
    {η : FOEnv B Γ} (hη : η ∈ Within π q allows t M) {v : FOVal B a}
    (hv : v ∈ (toFO a ha <$> x.den (toEnv Γ η)).reachableUnder allows) :
    FreeM.IsChargeBoundUnder (k (toEnv Γ η) (toVal a v)) (Sum.elim q id) (allowsLeft allows)
      (M η : ℕ∞) := by
  have h : FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η)) (Sum.elim q id) (allowsLeft allows)
      (M η : ℕ∞) := hη
  rw [heval] at h
  exact Tm.isChargeBoundUnder_toVal_of_bind π h hv

end Budget

/-! ## The induction -/

section Compile

variable (C : StepClass.{0, v}) [P : C.HasProd] [S : C.HasSum] [O : C.HasOption] [C.HasSize]
  [DecidableEq E.toPFunctor.A] (ρ : LeafRepr C B)
  (interface : InterfaceBoundary C (E.toPFunctor + PFunctor.y))
  -- The hypotheses on the step class: counters, constant maps, the tag test of
  -- `E.toPFunctor + PFunctor.y`, and the calls and answers of `E`.
  (hnat : StepClass.IsNatRep ρ.nat)
  (hconst : ∀ {α β : Type} (a : C.Str α) (b : C.Str β) (value : β), C.Hom a b fun _ => value)
  (htag : ∀ {α β : Type} (input : C.Str α) (out : C.Str β),
    (PFunctor.Lens.id (E.toPFunctor + PFunctor.y)).IsAdmissible C
      (⟨input, out, interface.pos, interface.idx⟩ :
        Boundary C (E.toPFunctor + PFunctor.y) α β) interface.pos interface.idx)
  (hcall : ∀ e : E.E, C.Hom (ρ.data (E.dom e)) interface.pos
    fun x => (Sum.inl ⟨e, x⟩ : (E.toPFunctor + PFunctor.y).A))
  (hanswer : ∀ e : E.E, ∃ answer : (E.dom e).den B.den × (E.toPFunctor + PFunctor.y).Idx →
      (E.cod e).den B.den,
    C.Hom (P.prod (ρ.data (E.dom e)) interface.idx) (ρ.data (E.cod e)) answer ∧
      ∀ x d, answer (x, ⟨Sum.inl ⟨e, x⟩, d⟩) = d)
  (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
  (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop)
  -- The hypotheses on the rounds of a loop and on the call charges.
  (hrounds : 1 ≤ π.step ∨ ∀ n : ℕ, n ≤ StepClass.HasSize.size ρ.nat n)
  (hcallOut : ∀ e : E.E, ∃ c : ℕ, ∀ (x : (E.dom e).den B.den) (d : (E.cod e).den B.den),
    allows ⟨e, x⟩ d → (ρ.leafMaxData (E.cod e) d : ℕ∞) ≤ q ⟨e, x⟩ + c)

/-- The statement proved by induction on a first-order term: for every polynomial budget `M` on the
environments, the first-order denotation has a polynomial run with silent calls on the environments
whose evaluation stays within `M` along the allowed answers. -/
private def CompilesOn {Γ : List (Ty B.G)} {a : Ty B.G} (t : Tm E Γ a) : Prop :=
  ∀ (hΓ : Ty.FirstOrderCtx Γ) (ha : a.FirstOrder) (M : FOEnv B Γ → ℕ),
    IsPolyBounded (ρ.env Γ hΓ) M →
      IsPolyRealizableWithSilentOn C
        (⟨ρ.env Γ hΓ, ρ.val a ha, interface.pos, interface.idx⟩ :
          Boundary C (E.toPFunctor + PFunctor.y) (FOEnv B Γ) (FOVal B a))
        allows (Within π q allows t M) fun η => toFO a ha <$> t.den (toEnv Γ η)

variable {C ρ interface π q allows}

/-! ### Maps of the result -/

/-- A term whose evaluation is that of `x` followed by the rest, and whose first-order denotation
is an admissible map of that of `x`, has a run where `x` has one. -/
private theorem compilesOn_map {Γ : List (Ty B.G)} {a b : Ty B.G} {x : Tm E Γ a} {t : Tm E Γ b}
    (ihx : CompilesOn C ρ interface π q allows x)
    (hfo : Ty.FirstOrderCtx Γ → b.FirstOrder → a.FirstOrder)
    {k : Env (Val B (Ticked E.toPFunctor ℕ∞)) Γ → Val B (Ticked E.toPFunctor ℕ∞) a →
      PFunctor.FreeM (Ticked E.toPFunctor ℕ∞) (Val B (Ticked E.toPFunctor ℕ∞) b)}
    (heval : ∀ η, t.eval π η = x.eval π η >>= k η) {f : FOVal B a → FOVal B b}
    (hf : ∀ ha hb, C.Hom (ρ.val a ha) (ρ.val b hb) f)
    (hden : ∀ ha hb (η : FOEnv B Γ),
      f <$> (toFO a ha <$> x.den (toEnv Γ η)) = toFO b hb <$> t.den (toEnv Γ η)) :
    CompilesOn C ρ interface π q allows t := fun hΓ hb M hM =>
  (((ihx hΓ (hfo hΓ hb) M hM).mapResult (hf _ hb)).mono
    (within_subset_of_eval_eq_bind heval M)).congr (hden _ hb)

variable [C.IsPolySize]

/-! ### Values without a call -/

private theorem compilesOn_var {Γ : List (Ty B.G)} {a : Ty B.G} (x : ScopedVar Γ a) :
    CompilesOn C ρ interface π q allows (Tm.var (E := E) x) := fun hΓ _ _ _ =>
  (isPolyRealizableWithSilentOn_ofFn (ρ.get_mem hΓ x)).congr fun η => by
    rw [Tm.den_var, map_pure, toEnv_apply, toFO_toVal]

include hconst in
/-- A term whose first-order denotation is a fixed value has a run. -/
private theorem compilesOn_const {Γ : List (Ty B.G)} {a : Ty B.G} {t : Tm E Γ a} (v : FOVal B a)
    (hden : ∀ ha (η : FOEnv B Γ), pure v = toFO a ha <$> t.den (toEnv Γ η)) :
    CompilesOn C ρ interface π q allows t := fun _ ha _ _ =>
  (isPolyRealizableWithSilentOn_ofFn (hconst _ _ v)).congr (hden ha)

/-! ### Binds -/

variable [C.IsDistributive]

private theorem compilesOn_letE {Γ : List (Ty B.G)} {a b : Ty B.G} {e : Tm E Γ a}
    {body : Tm E (a :: Γ) b} (ha : a.FirstOrder) (ihe : CompilesOn C ρ interface π q allows e)
    (ihb : CompilesOn C ρ interface π q allows body) :
    CompilesOn C ρ interface π q allows (Tm.letE e body) := by
  intro hΓ hb M hM
  refine (((ihe hΓ ha M hM).mono
    (within_subset_of_eval_eq_bind (Tm.eval_letE π · e body) M)).bindWith
    (next := fun η v => toFO b hb <$> body.den (toEnv (a :: Γ) (v, η)))
    ((ihb ⟨ha, hΓ⟩ hb (fun η => M η.2) (hM.comp (P.snd_mem _ _))).mono ?_)).congr fun η => ?_
  · rintro ⟨v, η⟩ ⟨hη, hv⟩
    exact (isChargeBoundUnder_of_tick_bind
      (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_letE π · e body) hη hv)).2
  · simp only [Tm.den_letE, map_bind, bind_map_left, ← cons_toEnv ha]

private theorem compilesOn_seq {Γ : List (Ty B.G)} {a b : Ty B.G} {e : Tm E Γ a}
    {body : Tm E Γ b} (ha : a.FirstOrder) (ihe : CompilesOn C ρ interface π q allows e)
    (ihb : CompilesOn C ρ interface π q allows body) :
    CompilesOn C ρ interface π q allows (Tm.seq e body) := by
  intro hΓ hb M hM
  refine (((ihe hΓ ha M hM).mono
    (within_subset_of_eval_eq_bind (Tm.eval_seq π · e body) M)).bindWith
    (next := fun η _ => toFO b hb <$> body.den (toEnv Γ η))
    (((ihb hΓ hb M hM).precomp (P.snd_mem _ _)).mono ?_)).congr fun η => ?_
  · rintro ⟨v, η⟩ ⟨hη, hv⟩
    exact (isChargeBoundUnder_of_tick_bind
      (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_seq π · e body) hη hv)).2
  · simp only [Tm.den_seq, map_bind, bind_map_left]

private theorem compilesOn_pair {Γ : List (Ty B.G)} {a b : Ty B.G} {x : Tm E Γ a} {y : Tm E Γ b}
    (ihx : CompilesOn C ρ interface π q allows x) (ihy : CompilesOn C ρ interface π q allows y) :
    CompilesOn C ρ interface π q allows (Tm.pair x y) := by
  intro hΓ ha M hM
  refine (((ihx hΓ ha.1 M hM).mono
    (within_subset_of_eval_eq_bind (Tm.eval_pair π · x y) M)).bindWith
    (next := fun η v => (toFO b ha.2 <$> y.den (toEnv Γ η)) >>= fun w => pure (v, w))
    ((((ihy hΓ ha.2 M hM).precomp (P.snd_mem _ _)).mono ?_).bindWith
      (next := fun _ w => pure (_, w))
      (isPolyRealizableWithSilentOn_ofFn
        (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)) (P.fst_mem _ _))))).congr
    fun η => ?_
  · rintro ⟨v, η⟩ ⟨hη, hv⟩
    exact (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_pair π · x y) hη hv).of_bind_left
  · simp [Tm.den_pair, map_bind, bind_map_left, toFO]

private theorem compilesOn_case {Γ : List (Ty B.G)} {a b c : Ty B.G} {s : Tm E Γ (.sum a b)}
    {l : Tm E (a :: Γ) c} {r : Tm E (b :: Γ) c} (ha : a.FirstOrder) (hb : b.FirstOrder)
    (ihs : CompilesOn C ρ interface π q allows s) (ihl : CompilesOn C ρ interface π q allows l)
    (ihr : CompilesOn C ρ interface π q allows r) :
    CompilesOn C ρ interface π q allows (Tm.case s l r) := by
  intro hΓ hc M hM
  refine (((ihs hΓ ⟨ha, hb⟩ M hM).mono
    (within_subset_of_eval_eq_bind (Tm.eval_case π · s l r) M)).bindWith
    (next := fun η v => Sum.elim (fun x => toFO c hc <$> l.den (toEnv (a :: Γ) (x, η)))
      (fun y => toFO c hc <$> r.den (toEnv (b :: Γ) (y, η))) v)
    ((((ihl ⟨ha, hΓ⟩ hc (fun η => M η.2) (hM.comp (P.snd_mem _ _))).branch
      (ihr ⟨hb, hΓ⟩ hc (fun η => M η.2) (hM.comp (P.snd_mem _ _)))
      (IsDistributive.distrib_mem (ρ.val a ha) (ρ.val b hb) (ρ.env Γ hΓ))).mono ?_).congr
      ?_)).congr fun η => ?_
  · rintro ⟨v, η⟩ ⟨hη, hv⟩
    have h := (isChargeBoundUnder_of_tick_bind
      (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_case π · s l r) hη hv)).2
    cases v with
    | inl x => exact h
    | inr y => exact h
  · rintro ⟨v | v, η⟩ <;> rfl
  · simp only [Tm.den_case, map_bind, bind_map_left]
    congr 1
    funext v
    cases v with
    | inl x => simp [toFO, ← cons_toEnv ha]
    | inr y => simp [toFO, ← cons_toEnv hb]

/-! ### Calls -/

include htag hcall hanswer hcallOut in
private theorem compilesOn_query {Γ : List (Ty B.G)} (e : E.E) {x : Tm E Γ (E.dom e).toTy}
    (ihx : CompilesOn C ρ interface π q allows x) :
    CompilesOn C ρ interface π q allows (Tm.query e x) := by
  intro hΓ hcod M hM
  have hdom := (E.dom e).firstOrder_toTy
  obtain ⟨answer, hanswerMem, hanswerEq⟩ := hanswer e
  obtain ⟨c, hc⟩ := hcallOut e
  obtain ⟨k, d, hsize⟩ := ρ.exists_size_le _ hcod
  have hMsnd : IsPolyBounded (P.prod (ρ.val _ hdom) (ρ.env Γ hΓ))
      fun pair : FOVal B (E.dom e).toTy × FOEnv B Γ => M pair.2 :=
    hM.comp (P.snd_mem _ _)
  have harg : C.Hom (P.prod (ρ.val _ hdom) (ρ.env Γ hΓ)) (ρ.data (E.dom e))
      fun pair : FOVal B (E.dom e).toTy × FOEnv B Γ => FOVal.toData _ pair.1 :=
    C.comp_mem (P.fst_mem _ _) (ρ.toData_mem _)
  -- The call at the data of the argument, on the pairs of an argument and an environment whose
  -- budget covers the charge of the call. The answer is read back as a first-order value, whose
  -- size the leaves of the answer bound.
  have hcallRun : IsPolyRealizableWithSilentOn C
      (⟨P.prod (ρ.val _ hdom) (ρ.env Γ hΓ), ρ.val _ hcod, interface.pos, interface.idx⟩ :
        Boundary C (E.toPFunctor + PFunctor.y) (FOVal B (E.dom e).toTy × FOEnv B Γ)
          (FOVal B (E.cod e).toTy))
      allows {pair | q ⟨e, FOVal.toData _ pair.1⟩ ≤ (M pair.2 : ℕ∞)} fun pair =>
        PFunctor.FreeM.lift (P := E.toPFunctor) ⟨e, FOVal.toData _ pair.1⟩ >>= fun y =>
          pure (FOVal.ofData (E.cod e) y) := by
    refine (isPolyRealizableWithSilentOn_call
      (query := fun pair => (⟨e, FOVal.toData _ pair.1⟩ : E.toPFunctor.A))
      (answer := fun z => FOVal.ofData (E.cod e) (answer (FOVal.toData _ z.1.1, z.2)))
      ((C.comp_mem harg (hcall e)).congr fun _ => rfl)
      (C.comp_mem (C.comp_mem (P.pairRight_mem harg) hanswerMem) (ρ.ofData_mem _)) (htag _ _)
      ⟨fun pair => k * (M pair.2 + c + 1) ^ d,
        (hMsnd.add (isPolyBounded_const _ c)).mul_succ_pow k d,
        fun pair hpair y hy => ?_⟩).congr fun pair => ?_
    · simp only [hanswerEq]
      refine (hsize _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _))
      rw [LeafRepr.leafMax_ofData]
      exact_mod_cast (hc _ y hy).trans (add_le_add_left hpair _)
    · simp only [hanswerEq]
  refine (((ihx hΓ hdom M hM).mono
    (within_subset_of_eval_eq_bind (Tm.eval_query π · e x) M)).bindWith
    (next := fun _ v => PFunctor.FreeM.lift (P := E.toPFunctor) ⟨e, FOVal.toData _ v⟩ >>= fun y =>
      pure (FOVal.ofData (E.cod e) y))
    (hcallRun.mono ?_)).congr fun η => ?_
  · rintro ⟨v, η⟩ ⟨hη, hv⟩
    simpa [call] using ((isChargeBoundUnder_call_bind_iff _ _).1
      (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_query π · e x) hη hv)).1
  · simp only [Tm.den_query, map_bind, bind_map_left]
    congr 1
    funext v
    rw [FOVal.toData_toFO]
    simp

/-! ### Loops -/

/-- A cost of at least one plus `a`, within a finite budget `M`, has a larger natural part than
`a`. -/
private theorem toNat_lt_toNat_of_add_le {a b s : ℕ∞} {M : ℕ} (hs : 1 ≤ s) (h : s + a ≤ b)
    (hb : b ≤ M) : a.toNat < b.toNat := by
  have hb' : b ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top M) hb
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top hb' (le_add_self.trans h)
  lift b to ℕ using hb'
  lift a to ℕ using ha'
  have h1 : ((1 + a : ℕ) : ℕ∞) ≤ b := by
    push_cast
    exact (add_le_add_left hs _).trans h
  simp only [ENat.toNat_natCast]
  have := Nat.cast_le.1 h1
  omega

/-! ### Primitives -/

section Prims

-- The primitives that the hypotheses cover, among which are those of the term.
variable {K : Set (Σ a b : FOTy B.G, B.Prim a b)}
  (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ K →
    C.Hom (ρ.data a) (ρ.data b) (B.apply p))
  (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ K → ∃ c : ℕ, ∀ x : a.den B.den,
    (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c)

include hnat hconst htag hrounds hprimOut hcallOut in
/-- The loop of `iter n (λ x. body) i` from its initial state, its count and the environment, on
the inputs whose rounds stay within the budget. -/
private theorem compilesOn_loop {Γ : List (Ty B.G)} {c : Ty B.G} {body : Tm E (c :: Γ) c}
    (hc : c.FirstOrder) (hbody : body.FirstOrder) (hbodyK : body.prims ⊆ K)
    (ihb : CompilesOn C ρ interface π q allows body) (hΓ : Ty.FirstOrderCtx Γ)
    (M : FOEnv B Γ → ℕ) (hM : IsPolyBounded (ρ.env Γ hΓ) M) :
    IsPolyRealizableWithSilentOn C
      (⟨P.prod (ρ.val c hc) (P.prod ρ.nat (ρ.env Γ hΓ)), ρ.val c hc, interface.pos,
        interface.idx⟩ :
        Boundary C (E.toPFunctor + PFunctor.y) (FOVal B c × ℕ × FOEnv B Γ) (FOVal B c))
      allows {input | RoundsWithin π q allows body M input.2.2 input.1 input.2.1}
      fun input => Nat.iterateM input.2.1
        (fun value => toFO c hc <$> body.den (toEnv (c :: Γ) (value, input.2.2))) input.1 := by
  obtain ⟨L, hL⟩ := hbody.exists_leafMax_le ρ hcallOut (fun p hp => hprimOut p (hbodyK hp))
    ⟨hc, hΓ⟩ hc
  obtain ⟨k, d, hsize⟩ := ρ.exists_size_le c hc
  have hsnd : C.Hom (P.prod (ρ.val c hc) (P.prod ρ.nat (ρ.env Γ hΓ))) (ρ.env Γ hΓ)
      fun input => input.2.2 := C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)
  have hcount : C.Hom (P.prod (ρ.val c hc) (P.prod ρ.nat (ρ.env Γ hΓ))) ρ.nat
      fun input => input.2.1 := C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)
  -- The bound on the leaves of every state of the loop.
  let leafBound : FOVal B c × ℕ × FOEnv B Γ → ℕ := fun input =>
    max (ρ.leafMax c input.1) (max (ρ.leafMaxEnv Γ input.2.2) (L + M input.2.2))
  have hleafBound : IsPolyBounded (P.prod (ρ.val c hc) (P.prod ρ.nat (ρ.env Γ hΓ))) leafBound :=
    (((ρ.isPolyBounded_leafMax c hc).comp (P.fst_mem _ _)).add
      ((((ρ.isPolyBounded_leafMaxEnv Γ hΓ).add (isPolyBounded_const _ L)).add hM).comp
        hsnd)).mono fun input => by
      simp only [leafBound]
      omega
  -- The rank of the loop: the rounds left when each count is at most its size, and otherwise the
  -- cost of the rounds left, which each round lowers by its step.
  obtain ⟨rank, hrank_step, hrank_le⟩ : ∃ rank : FOVal B c × ℕ × FOEnv B Γ → FOVal B c → ℕ → ℕ,
      (∀ input value left, RoundsWithin π q allows body M input.2.2 value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows)
          (toFO c hc <$> body.den (toEnv (c :: Γ) (value, input.2.2))) fun value' =>
            rank input value' left < rank input value (left + 1)) ∧
      ∃ bound : FOVal B c × ℕ × FOEnv B Γ → ℕ,
        IsPolyBounded (P.prod (ρ.val c hc) (P.prod ρ.nat (ρ.env Γ hΓ))) bound ∧
          ∀ input, RoundsWithin π q allows body M input.2.2 input.1 input.2.1 →
            rank input input.1 input.2.1 ≤ bound input := by
    rcases hrounds with hstep | hle
    · let rank : FOVal B c × ℕ × FOEnv B Γ → FOVal B c → ℕ → ℕ := fun input value left =>
        (FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (iterT (Runner.timed E ℕ∞) π
          (fun x => body.eval π (Env.cons x (toEnv Γ input.2.2))) (toVal c value) left)).toNat
      refine ⟨rank, fun input value left hwithin => ?_, fun input => M input.2.2, hM.comp hsnd,
        fun input hinput => ENat.toNat_le_of_le_natCast
          (by simpa using FreeM.costUnder_le_of_isChargeBoundUnder hinput)⟩
      have hcost := FreeM.costUnder_le_of_isChargeBoundUnder hwithin
      rw [zero_add] at hcost
      rw [FreeM.wpFold_map]
      refine (Tm.wpFold_demonicUnder_eval_iff π allows body hc (value, input.2.2)
        fun v => rank input v left < rank input value (left + 1)).1 ?_
      refine FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _ (fun w hw => ?_)
        (wpFold_costUnder_iterT_succ q allows π
          (fun x => body.eval π (Env.cons x (toEnv Γ input.2.2))) (toVal c value) left)
      simp only [rank, toVal_toFO]
      exact toNat_lt_toNat_of_add_le hstep hw hcost
    · exact ⟨fun _ _ left => left,
        fun _ _ _ _ => FreeM.wpFold_demonicUnder_of_forall _ (fun _ => Nat.lt_succ_self _) _,
        fun input => HasSize.size ρ.nat input.2.1, hcount.isPolyBounded_size,
        fun input _ => hle input.2.1⟩
  obtain ⟨bound, hbound, hrank_bound⟩ := hrank_le
  refine IsPolyRealizableWithSilentOn.iterateM
    (bd := ⟨P.prod (ρ.val c hc) (P.prod ρ.nat (ρ.env Γ hΓ)), ρ.val c hc, interface.pos,
      interface.idx⟩)
    (count := fun input : FOVal B c × ℕ × FOEnv B Γ => input.2.1)
    (init := fun input : FOVal B c × ℕ × FOEnv B Γ => input.1)
    (step := fun (input : FOVal B c × ℕ × FOEnv B Γ) value =>
      toFO c hc <$> body.den (toEnv (c :: Γ) (value, input.2.2))) hnat
    ((ihb ⟨hc, hΓ⟩ hc (fun η => M η.2) (hM.comp (P.snd_mem _ _))).precomp
      (P.pair_mem (P.snd_mem _ _)
        (C.comp_mem (C.comp_mem (P.fst_mem _ _) (P.snd_mem _ _)) (P.snd_mem _ _))))
    (hconst _ _ _) (htag _ _) hcount (P.fst_mem _ _)
    (fun input value left => RoundsWithin π q allows body M input.2.2 value left ∧
      ρ.leafMax c value ≤ leafBound input)
    (fun input hinput => ⟨hinput, le_max_left _ _⟩)
    (fun input _ value left _ hinv => (isChargeBoundUnder_iterT_succ hinv.1).1) ?_
    ⟨fun input => k * (leafBound input + 1) ^ d, hleafBound.mul_succ_pow k d,
      fun input _ value _ _ hinv =>
        (hsize value).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.succ_le_succ hinv.2) _))⟩
    rank (fun input _ value left _ hinv => hrank_step input value left hinv.1)
    ⟨bound, hbound, hrank_bound⟩
  -- A round from a state within the invariant: the budget on the rounds left, and the leaf bound.
  intro input _ value left _ hinv
  obtain ⟨hbound, hrest⟩ := isChargeBoundUnder_iterT_succ hinv.1
  rw [FreeM.wpFold_map]
  refine (Tm.wpFold_demonicUnder_eval_iff π allows body hc (value, input.2.2)
    fun v => RoundsWithin π q allows body M input.2.2 v left ∧
      ρ.leafMax c v ≤ leafBound input).1 ?_
  refine FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _ (fun w hw => ⟨?_, ?_⟩)
    (FreeM.wpFold_demonicUnder_and.2 ⟨hrest, hL (value, input.2.2) _ hbound⟩)
  · simp only [RoundsWithin, toVal_toFO]
    exact hw.1
  · have hw₂ : ρ.leafMax c (toFO c hc w) ≤
        max (ρ.leafMaxEnv (c :: Γ) (value, input.2.2)) (L + M input.2.2) := by
      have h := hw.2
      rw [← Nat.cast_add, ← Nat.mono_cast.map_max] at h
      exact Nat.cast_le.1 h
    have hinv₂ := hinv.2
    simp only [LeafRepr.leafMaxEnv, leafBound] at hw₂ hinv₂ ⊢
    omega

include hnat hconst htag hrounds hprimOut hcallOut in
private theorem compilesOn_iterLam {Γ : List (Ty B.G)} {c : Ty B.G} {n : Tm E Γ .nat}
    {body : Tm E (c :: Γ) c} {i : Tm E Γ c} (hc : c.FirstOrder) (hbody : body.FirstOrder)
    (hbodyK : body.prims ⊆ K) (ihn : CompilesOn C ρ interface π q allows n)
    (ihb : CompilesOn C ρ interface π q allows body)
    (ihi : CompilesOn C ρ interface π q allows i) :
    CompilesOn C ρ interface π q allows (Tm.iter n (Tm.lam body) i) := by
  intro hΓ _ M hM
  refine (((ihn hΓ trivial M hM).mono
    (within_subset_of_eval_eq_bind (Tm.eval_iterLam π · n body i) M)).bindWith
    (next := fun (η : FOEnv B Γ) (k : ℕ) => (toFO c hc <$> i.den (toEnv Γ η)) >>= fun s =>
      Nat.iterateM k (fun value => toFO c hc <$> body.den (toEnv (c :: Γ) (value, η))) s)
    ((((ihi hΓ hc M hM).precomp (P.snd_mem ρ.nat (ρ.env Γ hΓ))).mono ?_).bindWith
      (next := fun (input : ℕ × FOEnv B Γ) s => Nat.iterateM input.1
        (fun value => toFO c hc <$> body.den (toEnv (c :: Γ) (value, input.2))) s)
      ((compilesOn_loop hnat hconst htag hrounds hcallOut hprimOut hc hbody hbodyK ihb hΓ M
        hM).mono ?_))).congr fun η => ?_
  · rintro ⟨k, η⟩ ⟨hη, hk⟩
    exact (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_iterLam π · n body i) hη
      hk).of_bind_left
  · rintro ⟨s, k, η⟩ ⟨⟨hη, hk⟩, hs⟩
    exact Tm.isChargeBoundUnder_toVal_of_bind π
      (isChargeBoundUnder_toVal_of_mem_within (Tm.eval_iterLam π · n body i) hη hk) hs
  · simp only [Tm.den_iterLam, map_bind, bind_map_left]
    congr 1
    funext k
    congr 1
    funext s
    rw [Nat.map_iterateM_of_leftInverse (g := toVal c) (toVal_toFO c hc)]
    rfl

/-! ### The induction -/

include hnat hconst htag hcall hanswer hrounds hcallOut hprim hprimOut in
private theorem Tm.FirstOrder.compilesOn {Γ : List (Ty B.G)} {a : Ty B.G} {t : Tm E Γ a}
    (ht : t.FirstOrder) (hK : t.prims ⊆ K) : CompilesOn C ρ interface π q allows t := by
  induction ht with
  | var x => exact compilesOn_var x
  | letE ha _ _ ihe ihb =>
    exact compilesOn_letE ha (ihe ((Tm.prims_arg_subset _ _ 0).trans hK))
      (ihb ((Tm.prims_arg_subset _ _ 1).trans hK))
  | seq ha _ _ ihe ihb =>
    exact compilesOn_seq ha (ihe ((Tm.prims_arg_subset _ _ 0).trans hK))
      (ihb ((Tm.prims_arg_subset _ _ 1).trans hK))
  | lit g v => exact compilesOn_const hconst v fun _ _ => rfl
  | natLit n => exact compilesOn_const hconst n fun _ _ => rfl
  | unit => exact compilesOn_const hconst PUnit.unit fun _ _ => rfl
  | @prim Γ a b p x _ ih =>
    exact compilesOn_map (ih ((Tm.prims_arg_subset _ _ 0).trans hK))
      (fun _ _ => a.firstOrder_toTy) (Tm.eval_prim π · p _)
      (f := FOVal.ofData b ∘ B.apply p ∘ FOVal.toData a)
      (fun _ _ => C.comp_mem (C.comp_mem (ρ.toData_mem a)
        (hprim p (hK (Tm.mem_prims_prim p x)))) (ρ.ofData_mem b))
      fun _ _ _ => by simp [Tm.den_prim, Function.comp_def]
  | fst hp ih =>
    exact compilesOn_map (ih ((Tm.prims_arg_subset _ _ 0).trans hK))
      (fun hΓ _ => hp.type_firstOrder hΓ) (Tm.eval_fst π · _)
      (fun _ _ => P.fst_mem _ _) fun _ _ _ => by simp [Tm.den_fst, toFO]
  | snd hp ih =>
    exact compilesOn_map (ih ((Tm.prims_arg_subset _ _ 0).trans hK))
      (fun hΓ _ => hp.type_firstOrder hΓ) (Tm.eval_snd π · _)
      (fun _ _ => P.snd_mem _ _) fun _ _ _ => by simp [Tm.den_snd, toFO]
  | inl _ _ ih =>
    exact compilesOn_map (ih ((Tm.prims_arg_subset _ _ 0).trans hK)) (fun _ h => h.1)
      (Tm.eval_inl π · _) (fun _ h => S.inl_mem _ (ρ.val _ h.2))
      fun _ _ _ => by simp [Tm.den_inl, toFO]
  | inr _ _ ih =>
    exact compilesOn_map (ih ((Tm.prims_arg_subset _ _ 0).trans hK)) (fun _ h => h.2)
      (Tm.eval_inr π · _) (fun _ h => S.inr_mem (ρ.val _ h.1) _)
      fun _ _ _ => by simp [Tm.den_inr, toFO]
  | pair _ _ ihx ihy =>
    exact compilesOn_pair (ihx ((Tm.prims_arg_subset _ _ 0).trans hK))
      (ihy ((Tm.prims_arg_subset _ _ 1).trans hK))
  | case ha hb _ _ _ ihs ihl ihr =>
    exact compilesOn_case ha hb (ihs ((Tm.prims_arg_subset _ _ 0).trans hK))
      (ihl ((Tm.prims_arg_subset _ _ 1).trans hK)) (ihr ((Tm.prims_arg_subset _ _ 2).trans hK))
  | iterLam hc _ hbody _ ihn ihb ihi =>
    have hbodyK := (Tm.prims_arg_subset _ _ 0).trans ((Tm.prims_arg_subset _ _ 1).trans hK)
    exact compilesOn_iterLam hnat hconst htag hrounds hcallOut hprimOut hc hbody hbodyK
      (ihn ((Tm.prims_arg_subset _ _ 0).trans hK)) (ihb hbodyK)
      (ihi ((Tm.prims_arg_subset _ _ 2).trans hK))
  | query e _ ih =>
    exact compilesOn_query htag hcall hanswer hcallOut e
      (ih ((Tm.prims_arg_subset _ _ 0).trans hK))

end Prims

variable (C ρ interface π q allows)

include hnat hconst htag hcall hanswer hrounds hcallOut in
/-- **Polynomial runs of the first-order terms of D.** Let a step class represent the leaves of the
values of D (`ρ`) and the counters, by sizes monotone in the count, and admit constant maps, the
tag test of `E.toPFunctor + PFunctor.y`, the calls and answers of `E`, and the primitives that `t`
applies, on the structural representations of their data (`LeafRepr.data`). Let each count be at
most its size or a step cost at least one, and let the prices cover the size of each leaf of the
result of each primitive that `t` applies and the call charges the size of each leaf of each allowed
answer (`LeafRepr.leafMaxData`), up to a constant for each primitive and each operation. Then for
a first-order term `t` in a first-order context and a polynomial budget `M` on the environments,
the first-order denotation of `t` has a polynomial run with silent calls on the environments whose
evaluation stays within `M` along the allowed answers. -/
theorem Tm.FirstOrder.isPolyRealizableWithSilentOn {Γ : List (Ty B.G)} {a : Ty B.G}
    {t : Tm E Γ a} (ht : t.FirstOrder)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      C.Hom (ρ.data a) (ρ.data b) (B.apply p))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c)
    (hΓ : Ty.FirstOrderCtx Γ) (ha : a.FirstOrder) {M : FOEnv B Γ → ℕ}
    (hM : IsPolyBounded (ρ.env Γ hΓ) M) :
    IsPolyRealizableWithSilentOn C
      (⟨ρ.env Γ hΓ, ρ.val a ha, interface.pos, interface.idx⟩ :
        Boundary C (E.toPFunctor + PFunctor.y) (FOEnv B Γ) (FOVal B a))
      allows {η | FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η)) (Sum.elim q id)
        (allowsLeft allows) (M η : ℕ∞)}
      fun η => toFO a ha <$> t.den (toEnv Γ η) :=
  ht.compilesOn hnat hconst htag hcall hanswer hrounds hcallOut hprim hprimOut subset_rfl hΓ ha M
    hM

include hnat hconst htag hcall hanswer hrounds hcallOut in
/-- **Compilation of D to polynomial runs with silent calls.** Let `t` be a fixed term of
the first-order fragment of D, with a counter and one ground input. Suppose that a step class
represents the leaves of its values (`ρ`) and the counters, by sizes monotone in the count, and
admits the term's primitives, calls and answers on the structural representations of their data
(`LeafRepr.data`). Suppose that each count is at most its size or a step costs at least one, that
the prices cover the size of each leaf of the result of each primitive that `t` applies and the call
charges the size of each leaf of each allowed answer (`LeafRepr.leafMaxData`), up to a constant for
each primitive and each operation, and that the cost of the evaluation over the allowed answers is
at most a polynomial `bound` in the size of the input. Then the denotation of `t` has a polynomial
run with silent calls on every input.

With binary counts only a step price meets `hrounds`. When every call also has an allowed answer,
no loop over the counter is then reached, so the result does not depend on the counter (see the
module docstring).

Each hypothesis is used by a construction or forced by a term:

* universe `0`: the loop rule `IsPolyRealizableWithSilentOn.iterateM`, whose counts are natural
  numbers;
* `C.IsPolySize`, `C.IsDistributive`: the bind, branch and loop rules
  (`IsPolyRealizableWithSilentOn.bindWith`, `IsPolyRealizableWithSilentOn.branch`,
  `IsPolyRealizableWithSilentOn.iterateM`);
* `ρ.unit`: the value of `Tm.unit`, the empty environment `FOEnv B []`, and the data of the unit
  arity (`LeafRepr.data .unit`); a step class has no representation of the unit of its own;
* `hnat`: the loop rule tests a count for zero and decrements it, and bounds the space of its state
  by the size of the count it starts from. Sizes monotone in the count meet it, unary and binary
  alike;
* `hrounds`: the loop rule bounds the rounds by a rank, the rounds left when each count is at most
  its size and the cost of the rounds left when a step costs at least one, so a step price is
  needed only when a count can exceed its size. Without it, at `StepClass.unconstrained` with zero
  sizes, which meet `hnat`, the loop `iter n (λ s. query e s) x` meets every other hypothesis at
  zero prices and charges, and makes `n` calls, while a polynomial run there takes a bounded number
  of rounds. The loop `iter n (λ s. s) x` refutes the statement with visible ticks the same way;
* `hconst`: `Tm.lit`, `Tm.natLit` and `Tm.unit` return fixed values, the input is paired with the
  unit to make an environment, and the loop rule's silent call is at a fixed position; the mixins
  give no constant maps;
* `htag`: the call rule `isPolyRealizableWithSilentOn_call` and the loop rule test the position of
  an answer index; the identity lens is not admissible from the mixins (`Lens.IsAdmissible`);
* `hcall`, `hanswer`: the query and answer maps of the call rule. The positions of
  `E.toPFunctor` are dependent pairs, which a step class need not represent, so encoding a call
  at the data of its argument and reading its answer are hypotheses. The answer map of the call rule
  is total, and an index of `E.toPFunctor + PFunctor.y` may be the silent answer, so `hanswer` fails
  for an operation with an inhabited argument type and an empty answer type, such as an abort: such
  a signature needs another call rule;
* `hprim`: the map rule `IsPolyRealizableWithSilentOn.mapResult` at `Tm.prim`, for the primitives
  that `t` applies (`Tm.prims`), between the data of their arities;
* `hprimOut`: doubling a word at the price `1`, `iter n (λ s. s ++ s) x`, meets every other
  hypothesis, and no constant covers the length of `s ++ s` beyond that price. Its result has
  length `2 ^ n` times that of `x`, which no polynomial run returns (`PolyRun.exists_result_le`);
* `hcallOut`, informally: the loop `iter n (λ s. query e s) x` whose call answers `s ++ s`, at
  charge `1`, has cost `2 * n` and the same exponential result;
* `hpoly`, `hcost`, informally: doubling priced by the length of its result meets every other
  hypothesis, and has the same exponential result;
* `ht`: a value of a function type is a Lean function, which a step class does not represent;
* one fixed term: a family of terms indexed by the input could store advice. -/
theorem Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le {gIn gOut : B.G}
    (t : Tm E [.nat, .base gIn] (.base gOut))
    (ht : t.FirstOrder)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      C.Hom (ρ.data a) (ρ.data b) (B.apply p))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c)
    {bound : ℕ × B.den gIn → ℕ}
    (hpoly : StepClass.IsPolyBounded (P.prod ρ.nat (ρ.ground gIn)) bound)
    (hcost : ∀ p : ℕ × B.den gIn,
      FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (t.eval π (counterEnv p.1 p.2)) ≤
        (bound p : ℕ∞)) :
    IsPolyRealizableWithSilentOn C
      (⟨P.prod ρ.nat (ρ.ground gIn), ρ.ground gOut, interface.pos, interface.idx⟩ :
        Boundary C (E.toPFunctor + PFunctor.y) (ℕ × B.den gIn) (B.den gOut))
      allows Set.univ fun p => t.den (counterEnv p.1 p.2) := by
  have hΓ : Ty.FirstOrderCtx [Ty.nat, Ty.base gIn] := ⟨trivial, trivial, trivial⟩
  -- The budget of an environment is the bound at its counter and its input.
  have hM : StepClass.IsPolyBounded (ρ.env _ hΓ)
      fun η : FOEnv B [.nat, .base gIn] => bound (η.1, η.2.1) :=
    hpoly.comp (P.pair_mem (P.fst_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)))
  have hinput : C.Hom (P.prod ρ.nat (ρ.ground gIn)) (ρ.env _ hΓ)
      fun p : ℕ × B.den gIn => (p.1, p.2, PUnit.unit) :=
    P.pair_mem (P.fst_mem _ _) (P.pair_mem (P.snd_mem _ _) (hconst _ _ _))
  refine (((ht.isPolyRealizableWithSilentOn C ρ interface hnat hconst htag hcall hanswer π q allows
    hrounds hcallOut hprim hprimOut hΓ trivial hM).precomp hinput).mono fun p _ =>
      FreeM.isChargeBoundUnder_of_costUnder_le ?_).congr fun p => id_map _
  rw [zero_add]
  exact hcost p

end Compile

end IPFunctor.CostD

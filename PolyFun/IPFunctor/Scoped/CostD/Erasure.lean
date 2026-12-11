/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Semantics
public import PolyFun.PFunctor.Free.Code

/-!
# Erasure of the ticks of D

The evaluator of D with its ticks erased is related to the denotation (`Tm.eval_erase_rel`). The
values of the two readings differ at function types, since the closures of the evaluator tick, so
the statement is a logical relation `VRel`: equality at the ground types, the natural numbers and
unit, componentwise at products and sums, and at a function type, related arguments go to
programs that are related by `FreeRel` after erasing the ticks. At a ground type the relation is
equality, so the erased evaluation of a term is its denotation (`Tm.erase_eval`).

The same holds at every first-order type (`Ty.FirstOrder`: no function type). A value of such a
type contains no closure, and `Val.ofFirstOrder` reads it as a value of the denotation. The
relation is the graph of this reading (`vRel_iff_of_firstOrder`), so the erased evaluation of a
term, with its value read this way, is its denotation (`Tm.erase_eval_of_firstOrder`). At the type
of a first-order arity, two values are related exactly when they have the same data
(`vRel_toTy_iff`), so a primitive operation and a call send related arguments to related results.

The proof is an instance of `Term.denoteCBV_related`, defined in
`PolyFun/IPFunctor/Scoped/CBVInterpretation.lean`. Its right-hand side is an ordinary
interpretation, so the denotation is read as one, by `CBVInterpretation.toInterpretation` and
`Term.denote_toInterpretation` of the same file.

## Main definitions

* `VRel`: the logical relation between values of the evaluator and of the denotation.
* `RV`, `RC`: its lifts to a returned value and to a computation, against a computation of the
  denotation.

## Main statements

* `Tm.eval_erase_rel`: in related environments, the evaluator with its ticks erased and the
  denotation are related.
* `vRel_iff_of_firstOrder`: at a first-order type, the relation is the graph of
  `Val.ofFirstOrder`.
* `vRel_toTy_iff`: at the type of a first-order arity, the relation is equality of the data.
* `Tm.erase_eval_of_firstOrder`: at a first-order type, the evaluator with its ticks erased is
  the denotation.
* `Tm.erase_eval`: the same at a ground type, as an equation without `Val.ofFirstOrder`.
* `Tm.erase_eval_closed`: the same for a closed term.
* `Tm.cost_den_le`, `Tm.costUnder_den_le`: at a first-order type, the calls of the denotation
  cost no more than the evaluation. At charge one, the denotation makes at most as many calls as
  the evaluation costs.

## Implementation notes

`VRel` is exposed: a user of `Tm.eval_erase_rel` at a product, a sum or a function type needs
its clauses.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

variable {B : Ground.{u}} {E : Effect B} {ω : Type u}

/-- The logical relation between the values of the evaluator and of the denotation: equality at
the ground types, unit and the natural numbers, componentwise at products and sums, and at a
function type, related arguments go to programs related by `FreeRel` after erasing the ticks. -/
@[expose] def VRel (E : Effect B) (ω : Type u) :
    (a : Ty B.G) → Val B (Ticked E.toPFunctor ω) a → Val B E.toPFunctor a → Prop
  | .base _, v, w => v = w
  | .unit, _, _ => True
  | .nat, v, w => v = w
  | .prod a b, v, w => VRel E ω a v.1 w.1 ∧ VRel E ω b v.2 w.2
  | .sum a b, v, w => Sum.LiftRel (VRel E ω a) (VRel E ω b) v w
  | .arr a b, v, w => ∀ x y, VRel E ω a x y →
      FreeRel E.toPFunctor (VRel E ω b) (erase (v x)) (w y)

/-- At a first-order type, the logical relation is the graph of `Val.ofFirstOrder`. -/
theorem vRel_iff_of_firstOrder {a : Ty B.G} (h : a.FirstOrder)
    {v : Val B (Ticked E.toPFunctor ω) a} {w : Val B E.toPFunctor a} :
    VRel E ω a v w ↔ Val.ofFirstOrder a h v = w := by
  induction a with
  | base g => exact Iff.rfl
  | unit => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | nat => exact Iff.rfl
  | prod a b iha ihb =>
    change VRel E ω a v.1 w.1 ∧ VRel E ω b v.2 w.2 ↔ (_, _) = w
    rw [iha h.1, ihb h.2]
    grind
  | sum a b iha ihb =>
    cases v <;> cases w <;> simp [VRel, Val.ofFirstOrder, iha h.1, ihb h.2]
  | arr a b => exact h.elim

/-- At the type of a first-order arity, two values are related exactly when they have the same
data. -/
theorem vRel_toTy_iff {a : FOTy B.G} {v : Val B (Ticked E.toPFunctor ω) a.toTy}
    {w : Val B E.toPFunctor a.toTy} : VRel E ω a.toTy v w ↔ Val.toData a v = Val.toData a w := by
  induction a with
  | base g => exact Iff.rfl
  | unit => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | prod a b iha ihb =>
    change VRel E ω a.toTy v.1 w.1 ∧ VRel E ω b.toTy v.2 w.2 ↔ (_, _) = (_, _)
    rw [iha, ihb, Prod.mk.injEq]
  | sum a b iha ihb =>
    cases v <;> cases w <;> simp [VRel, Val.toData, iha, ihb]

/-- The values of the same data are related. -/
theorem vRel_ofData (a : FOTy B.G) (d : a.den B.den) :
    VRel E ω a.toTy (Val.ofData a d) (Val.ofData a d) :=
  vRel_toTy_iff.mpr (by rw [Val.toData_ofData, Val.toData_ofData])

section Rel

variable {α β γ δ : Type u} {R : α → β → Prop} {R' : γ → δ → Prop}

/-- Related values returned by `pure` are related after erasure. -/
theorem freeRel_erase_pure {a : α} {b : β} (h : R a b) :
    FreeRel E.toPFunctor R (erase (pure a : PFunctor.FreeM (Ticked E.toPFunctor ω) α))
      (pure b) :=
  .pure h

/-- Related programs continued by related continuations are related after erasure. -/
theorem freeRel_erase_bind {x : PFunctor.FreeM (Ticked E.toPFunctor ω) α}
    {y : PFunctor.FreeM E.toPFunctor β} {f : α → PFunctor.FreeM (Ticked E.toPFunctor ω) γ}
    {g : β → PFunctor.FreeM E.toPFunctor δ} (hxy : FreeRel E.toPFunctor R (erase x) y)
    (hfg : ∀ a b, R a b → FreeRel E.toPFunctor R' (erase (f a)) (g b)) :
    FreeRel E.toPFunctor R' (erase (x >>= f)) (y >>= g) := by
  rw [erase_bind]
  exact FreeRel.bind hxy hfg

/-- A tick is erased: a tick before a program is related to an answered step before a related
program. -/
theorem freeRel_erase_tick {w : ω} {x : PFunctor.FreeM (Ticked E.toPFunctor ω) γ}
    {y : PFunctor.FreeM E.toPFunctor δ} (h : FreeRel E.toPFunctor R' (erase x) y) :
    FreeRel E.toPFunctor R' (erase (tick w >>= fun _ => x))
      (pure PUnit.unit >>= fun _ => y) :=
  freeRel_erase_bind (R := fun _ _ => True) (.pure trivial) fun _ _ _ => h

end Rel

variable (π : Price B ω)

/-- The iterations of related functions from related seeds are related after erasure. -/
theorem freeRel_erase_iterT {c : Ty B.G} {f : Val B (Ticked E.toPFunctor ω) (.arr c c)}
    {f' : Val B E.toPFunctor (.arr c c)} (hf : VRel E ω (.arr c c) f f')
    {i : Val B (Ticked E.toPFunctor ω) c} {i' : Val B E.toPFunctor c} (hi : VRel E ω c i i')
    (n : ℕ) :
    FreeRel E.toPFunctor (VRel E ω c) (erase (iterT (Runner.timed E ω) π f i n))
      (iterT (Runner.untimed E) (Price.unit B) f' i' n) := by
  induction n with
  | zero => exact .pure hi
  | succ n ih => exact freeRel_erase_bind ih fun s s' hs => freeRel_erase_tick (hf s s' hs)

/-- The relation between computed values and computations of the denotation: the computation
returns a related value. -/
abbrev RV (E : Effect B) (ω : Type u) (a : Ty B.G) (v : Val B (Ticked E.toPFunctor ω) a)
    (w : PFunctor.FreeM E.toPFunctor (Val B E.toPFunctor a)) : Prop :=
  FreeRel E.toPFunctor (VRel E ω a) (pure v) w

/-- The relation between computations of the evaluator and of the denotation: related after
erasing the ticks. -/
abbrev RC (E : Effect B) (ω : Type u) (a : Ty B.G)
    (c : PFunctor.FreeM (Ticked E.toPFunctor ω) (Val B (Ticked E.toPFunctor ω) a))
    (w : PFunctor.FreeM E.toPFunctor (Val B E.toPFunctor a)) : Prop :=
  FreeRel E.toPFunctor (VRel E ω a) (erase c) w

/-- The empty environments are related by `RV`. -/
theorem liftRel_rv_empty :
    Env.LiftRel (RV E ω) Env.empty (Env.pureEach (m := PFunctor.FreeM E.toPFunctor)
      (Env.empty : Env (Val B E.toPFunctor) [])) :=
  fun _ x => nomatch x

/-- Related values give related environments of one variable. -/
theorem liftRel_rv_cons {a : Ty B.G} {x : Val B (Ticked E.toPFunctor ω) a}
    {y : Val B E.toPFunctor a} (h : VRel E ω a x y) :
    Env.LiftRel (RV E ω) (Env.cons x Env.empty)
      (Env.pureEach (m := PFunctor.FreeM E.toPFunctor) (Env.cons y Env.empty)) := by
  rintro _ (_ | x)
  · exact .pure h
  · nomatch x

/-- The constructors of D without effects are related at every head. -/
theorem coreCBV_relatedOn :
    CBVInterpretation.RelatedOn Set.univ (RV E ω) (RC E ω) (coreCBV (Runner.timed E ω) π)
      (CBVInterpretation.toInterpretation (coreCBV (Runner.untimed E) (Price.unit B))) := by
  rintro ⟨a, op⟩ - k k' hk
  have h0 := liftRel_rv_empty (E := E) (ω := ω)
  cases op with
  | lam a b => exact freeRel_erase_pure fun x y hxy => hk 0 _ _ (liftRel_rv_cons hxy)
  | app a b =>
    exact freeRel_erase_bind (hk 0 _ _ h0) fun g g' hg =>
      freeRel_erase_bind (hk 1 _ _ h0) fun x x' hx => freeRel_erase_tick (hg x x' hx)
  | letE a b =>
    exact freeRel_erase_bind (hk 0 _ _ h0) fun x x' hx =>
      freeRel_erase_tick (hk 1 _ _ (liftRel_rv_cons hx))
  | seq a b =>
    exact freeRel_erase_bind (hk 0 _ _ h0) fun _ _ _ => freeRel_erase_tick (hk 1 _ _ h0)
  | lit g v => exact freeRel_erase_pure rfl
  | natLit n => exact freeRel_erase_pure rfl
  | prim p =>
    refine freeRel_erase_bind (hk 0 _ _ h0) fun x x' hx => ?_
    rw [vRel_toTy_iff.mp hx]
    exact freeRel_erase_tick (freeRel_erase_pure (vRel_ofData _ _))
  | unit => exact freeRel_erase_pure trivial
  | pair a b =>
    exact freeRel_erase_bind (hk 0 _ _ h0) fun x x' hx =>
      freeRel_erase_bind (hk 1 _ _ h0) fun y y' hy => freeRel_erase_pure ⟨hx, hy⟩
  | fst a b => exact freeRel_erase_bind (hk 0 _ _ h0) fun _ _ hp => freeRel_erase_pure hp.1
  | snd a b => exact freeRel_erase_bind (hk 0 _ _ h0) fun _ _ hp => freeRel_erase_pure hp.2
  | inl a b =>
    exact freeRel_erase_bind (hk 0 _ _ h0) fun _ _ hx => freeRel_erase_pure (Sum.LiftRel.inl hx)
  | inr a b =>
    exact freeRel_erase_bind (hk 0 _ _ h0) fun _ _ hy => freeRel_erase_pure (Sum.LiftRel.inr hy)
  | case a b c =>
    refine freeRel_erase_bind (hk 0 _ _ h0) fun s s' hs => freeRel_erase_tick ?_
    cases hs with
    | inl h => exact hk 1 _ _ (liftRel_rv_cons h)
    | inr h => exact hk 2 _ _ (liftRel_rv_cons h)
  | iter c =>
    refine freeRel_erase_bind (hk 0 _ _ h0) fun n n' hn => ?_
    cases hn
    exact freeRel_erase_bind (hk 1 _ _ h0) fun f f' hf =>
      freeRel_erase_bind (hk 2 _ _ h0) fun i i' hi => freeRel_erase_iterT π hf hi _

/-- The calls are related at every head: erasing keeps them. -/
theorem queryCBV_relatedOn :
    CBVInterpretation.RelatedOn Set.univ (RV E ω) (RC E ω) (queryCBV (Runner.timed E ω))
      (CBVInterpretation.toInterpretation (queryCBV (Runner.untimed E))) := by
  rintro ⟨a, op⟩ - k k' hk
  cases op with
  | query e =>
    refine freeRel_erase_bind (hk 0 _ _ liftRel_rv_empty) fun x x' hx => ?_
    rw [vRel_toTy_iff.mp hx]
    exact .liftBind _ fun _ => .pure (vRel_ofData _ _)

/-- The call-by-value reading of D is related at every head. -/
theorem cbv_relatedOn :
    CBVInterpretation.RelatedOn Set.univ (RV E ω) (RC E ω) (cbv (Runner.timed E ω) π)
      (CBVInterpretation.toInterpretation (cbv (Runner.untimed E) (Price.unit B))) := by
  rintro ⟨a, op | op⟩ - k k' hk
  · exact coreCBV_relatedOn π ⟨a, op⟩ trivial k k' hk
  · exact queryCBV_relatedOn ⟨a, op⟩ trivial k k' hk

namespace Tm

variable {Γ : List (Ty B.G)}

/-- **Tick erasure.** In related environments, the evaluator with its ticks erased and the
denotation are related. -/
theorem eval_erase_rel {a : Ty B.G} (t : Tm E Γ a) {η : Env (Val B (Ticked E.toPFunctor ω)) Γ}
    {ζ : Env (Val B E.toPFunctor) Γ} (hη : Env.LiftRel (VRel E ω) η ζ) :
    FreeRel E.toPFunctor (VRel E ω a) (erase (t.eval π η)) (t.den ζ) := by
  have h := Term.denoteCBV_related (RV := RV E ω) (RC := RC E ω)
    (alg' := CBVInterpretation.toInterpretation (cbv (Runner.untimed E) (Price.unit B)))
    (fun _ _ _ h => h) (cbv_relatedOn π) t (Set.subset_univ _)
    (ζ := Env.pureEach ζ) fun b x => .pure (hη b x)
  rwa [Term.denote_toInterpretation] at h

/-- At a first-order type, the evaluator with its ticks erased is the denotation, with each value
of the evaluator read as a value of the denotation by `Val.ofFirstOrder`. -/
theorem erase_eval_of_firstOrder {a : Ty B.G} (ha : a.FirstOrder) (t : Tm E Γ a)
    {η : Env (Val B (Ticked E.toPFunctor ω)) Γ} {ζ : Env (Val B E.toPFunctor) Γ}
    (hη : Env.LiftRel (VRel E ω) η ζ) :
    Val.ofFirstOrder a ha <$> erase (t.eval π η) = t.den ζ :=
  freeRel_graph_iff.mp
    ((eval_erase_rel π t hη).mono fun _ _ h => (vRel_iff_of_firstOrder ha).mp h)

/-- At a ground type, the evaluator with its ticks erased is the denotation. -/
theorem erase_eval {g : B.G} (t : Tm E Γ (.base g)) {η : Env (Val B (Ticked E.toPFunctor ω)) Γ}
    {ζ : Env (Val B E.toPFunctor) Γ} (hη : Env.LiftRel (VRel E ω) η ζ) :
    erase (t.eval π η) = t.den ζ :=
  freeRel_eq_iff.mp (eval_erase_rel π t hη)

/-- A closed term of a ground type: the evaluator with its ticks erased is the denotation. -/
theorem erase_eval_closed {g : B.G} (t : Tm E [] (.base g)) :
    erase (t.eval π Env.empty) = t.den Env.empty :=
  erase_eval π t (Env.liftRel_empty _)

section CallBound

variable [AddMonoid ω] [CompleteLattice ω] [CanonicallyOrderedAdd ω] [AddLeftMono ω]
  [AddRightMono ω] {c q : E.toPFunctor.A → ω} {a : Ty B.G}

/-- **Calls cost no more than evaluation.** At a first-order type, the calls of the denotation, at
any charge `c` that the price `q` of a call covers, cost at most the evaluation of the term, which
also pays for its steps. At `c = 1` the left side is the number of calls on the worst branch. -/
theorem cost_den_le (ha : a.FirstOrder) (hc : c ≤ q) (t : Tm E Γ a)
    {η : Env (Val B (Ticked E.toPFunctor ω)) Γ} {ζ : Env (Val B E.toPFunctor) Γ}
    (hη : Env.LiftRel (VRel E ω) η ζ) :
    PFunctor.FreeM.cost c (t.den ζ) ≤ CostD.cost q (t.eval π η) := by
  rw [← erase_eval_of_firstOrder π ha t hη, PFunctor.FreeM.cost_map']
  exact cost_erase_le hc _

/-- `cost_den_le` over the allowed answers of the calls. -/
theorem costUnder_den_le (ha : a.FirstOrder) (hc : c ≤ q)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) (t : Tm E Γ a)
    {η : Env (Val B (Ticked E.toPFunctor ω)) Γ} {ζ : Env (Val B E.toPFunctor) Γ}
    (hη : Env.LiftRel (VRel E ω) η ζ) :
    PFunctor.FreeM.costUnder c allows (t.den ζ) ≤
      PFunctor.FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (t.eval π η) := by
  rw [← erase_eval_of_firstOrder π ha t hη, PFunctor.FreeM.costUnder_map']
  exact costUnder_erase_le hc allows _

end CallBound

end Tm

end IPFunctor.CostD

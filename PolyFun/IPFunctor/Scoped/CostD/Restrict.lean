/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
public import PolyFun.IPFunctor.Scoped.CostD.Uses
public import PolyFun.PFunctor.Free.Code
import Mathlib.Tactic.FinCases

/-!
# Restricting the effect signature of a term of D

A term of D calls finitely many operations of its effect signature (`Tm.queries`,
`Tm.queries_finite`, in `CostD/Uses.lean`). `E.restrict K` keeps only the operations in `K`, and a
term whose calls are in `K` is a term over `E.restrict K` with the same structure (`Tm.restrict`).
It stays in the first-order fragment (`Tm.FirstOrder.restrict`) and applies no other primitives
(`Tm.prims_restrict_subset`).

The restricted term means the same once its calls are relabelled along the inclusion
`E.inclLens K`. At a function type, the values of the two readings differ in the interface of
their programs, so the statement is a logical relation `LRel l` along a lens `l`: equality at the
ground types, the natural numbers and unit, componentwise at products and sums, and at a function
type, related arguments go to programs related by `FreeRel` after relabelling along `l`. At the type
of a first-order arity it relates the values with the same data (`lRel_toTy_iff`), so a primitive
and a call send related arguments to related results. It holds for any two runners whose steps and
calls agree along the lens (`Tm.restrict_rel`), and at a ground type it is an equation for the
denotation (`Tm.den_restrict`) and for the evaluator (`Tm.eval_restrict`). So the restricted term
costs what the term costs, with the call charges and the allowed answers read through the inclusion
(`Tm.costUnder_eval_restrict`).

## Main definitions

* `IPFunctor.CostD.Effect.restrict`, `IPFunctor.CostD.Effect.inclLens`: the restricted effect
  signature and the inclusion of its calls.
* `IPFunctor.CostD.Tm.restrict`: a term as a term over the operations it calls.
* `IPFunctor.CostD.LRel`: the logical relation along a lens.

## Main statements

* `IPFunctor.CostD.Tm.FirstOrder.restrict`, `IPFunctor.CostD.Tm.prims_restrict_subset`:
  restriction keeps the first-order fragment and the primitives.
* `IPFunctor.CostD.lRel_toTy_iff`: at the type of a first-order arity, the relation along a lens
  is equality of the data.
* `IPFunctor.CostD.Tm.restrict_rel`: the restricted term and the term are related along a lens.
* `IPFunctor.CostD.Tm.den_restrict`, `IPFunctor.CostD.Tm.eval_restrict`: at a ground type, the
  relabelled reading of the restricted term is the reading of the term.
* `IPFunctor.CostD.Tm.costUnder_eval_restrict`: at a ground type, the restricted term costs what
  the term costs.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

variable {B : Ground.{u}}

/-! ## Restricted effect signatures -/

/-- The effect signature with only the operations in `K`. -/
@[expose] def Effect.restrict (E : Effect B) (K : Set E.E) : Effect B where
  E := K
  dom e := E.dom e.val
  cod e := E.cod e.val

/-- The inclusion of the calls of a restricted effect signature. -/
@[expose] def Effect.inclLens (E : Effect B) (K : Set E.E) :
    PFunctor.Lens (E.restrict K).toPFunctor E.toPFunctor :=
  ⟨fun x => ⟨x.1.val, x.2⟩, fun _ d => d⟩

variable {E : Effect B} {K : Set E.E}

/-! ## Restricting a term -/

/-- The operations a constructor calls: the operation of a call, and none otherwise. -/
@[expose] def opQueries : {a : Ty B.G} → (signature E).Op a → Set E.E
  | _, .inl _ => ∅
  | _, .inr (.query e) => {e}

theorem queryHead_eq_of_mem_opQueries : {a : Ty B.G} → (op : (signature E).Op a) → {e : E.E} →
    e ∈ opQueries op → queryHead e = ⟨a, op⟩
  | _, .inl _, _, he => he.elim
  | _, .inr (.query _), _, he => by
    obtain rfl := Set.mem_singleton_iff.1 he
    rfl

/-- A constructor over the operations in `K`, from its arguments. -/
@[expose] def restrictNode : {Γ : List (Ty B.G)} → {a : Ty B.G} → (op : (signature E).Op a) →
    opQueries op ⊆ K →
    ((p : (signature E).Arg op) →
      Tm (E.restrict K) ((signature E).binders op p ++ Γ) ((signature E).sort op p)) →
    Tm (E.restrict K) Γ a
  | _, _, .inl op, _, args => Term.node (σ := signature (E.restrict K)) (.inl op) args
  | _, _, .inr (.query e), h, args =>
    Term.node (σ := signature (E.restrict K))
      (Sum.inr (QueryOp.query (E := E.restrict K) ⟨e, h rfl⟩)) args

/-- Restrict a tree of syntax at any judgment; `Tm.restrict` is its reading at a context and a
type. -/
@[expose] def restrictAux (K : Set E.E) : {s : Judgment (Ty B.G)} →
    (t : IFreeM (signature E).polynomial (fun j => ScopedVar j.1 j.2) s) →
    (∀ e, queryHead e ∈ Term.heads (Γ := s.1) (a := s.2) t → e ∈ K) → Tm (E.restrict K) s.1 s.2
  | _, .pure x, _ => Term.var x
  | s, .liftBind op r, h =>
    restrictNode (Γ := s.1) (a := s.2) op
      (fun e he => h e (by
        rw [queryHead_eq_of_mem_opQueries op he]
        exact Term.mem_heads_node_self (σ := signature E) (Γ := s.1) (a := s.2) op r))
      fun p => restrictAux K (r p) fun e he =>
        h e (Term.heads_subset_heads_node (σ := signature E) (Γ := s.1) (a := s.2) op r p he)

/-- A term whose calls are in `K`, as a term over `E.restrict K`. -/
@[expose] def Tm.restrict {Γ : List (Ty B.G)} {a : Ty B.G} (t : Tm E Γ a) (h : t.queries ⊆ K) :
    Tm (E.restrict K) Γ a :=
  restrictAux K t h

namespace Tm

variable {Γ : List (Ty B.G)} {a b c : Ty B.G}

@[simp] theorem restrict_var (x : ScopedVar Γ a) (h : (Tm.var (E := E) x).queries ⊆ K) :
    (Tm.var x).restrict h = Tm.var x :=
  rfl

theorem restrict_lam (body : Tm E (a :: Γ) b) (h : (Tm.lam body).queries ⊆ K)
    (hbody : body.queries ⊆ K) : (Tm.lam body).restrict h = Tm.lam (body.restrict hbody) :=
  rfl

theorem restrict_letE (e : Tm E Γ a) (body : Tm E (a :: Γ) b) (h : (Tm.letE e body).queries ⊆ K)
    (he : e.queries ⊆ K) (hbody : body.queries ⊆ K) :
    (Tm.letE e body).restrict h = Tm.letE (e.restrict he) (body.restrict hbody) := by
  refine congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.letE a b)))
    (funext fun p => ?_)
  fin_cases p <;> rfl

theorem restrict_seq (e : Tm E Γ a) (body : Tm E Γ b) (h : (Tm.seq e body).queries ⊆ K)
    (he : e.queries ⊆ K) (hbody : body.queries ⊆ K) :
    (Tm.seq e body).restrict h = Tm.seq (e.restrict he) (body.restrict hbody) := by
  refine congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.seq a b))) (funext fun p => ?_)
  fin_cases p <;> rfl

theorem restrict_lit (g : B.G) (v : B.den g) (h : (Tm.lit (E := E) (Γ := Γ) g v).queries ⊆ K) :
    (Tm.lit g v).restrict h = Tm.lit g v :=
  congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.lit g v))) (funext fun p => p.elim0)

theorem restrict_natLit (n : ℕ) (h : (Tm.natLit (E := E) (Γ := Γ) n).queries ⊆ K) :
    (Tm.natLit n).restrict h = Tm.natLit n :=
  congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.natLit n))) (funext fun p => p.elim0)

theorem restrict_prim {a' b' : FOTy B.G} (p : B.Prim a' b') (x : Tm E Γ a'.toTy)
    (h : (Tm.prim p x).queries ⊆ K) (hx : x.queries ⊆ K) :
    (Tm.prim p x).restrict h = Tm.prim p (x.restrict hx) :=
  rfl

theorem restrict_unit (h : (Tm.unit (E := E) (Γ := Γ)).queries ⊆ K) :
    Tm.unit.restrict h = Tm.unit :=
  congrArg (Term.node (σ := signature (E.restrict K)) (.inl .unit)) (funext fun p => p.elim0)

theorem restrict_pair (x : Tm E Γ a) (y : Tm E Γ b) (h : (Tm.pair x y).queries ⊆ K)
    (hx : x.queries ⊆ K) (hy : y.queries ⊆ K) :
    (Tm.pair x y).restrict h = Tm.pair (x.restrict hx) (y.restrict hy) := by
  refine congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.pair a b)))
    (funext fun p => ?_)
  fin_cases p <;> rfl

theorem restrict_fst (p : Tm E Γ (.prod a b)) (h : (Tm.fst p).queries ⊆ K)
    (hp : p.queries ⊆ K) : (Tm.fst p).restrict h = Tm.fst (p.restrict hp) :=
  rfl

theorem restrict_snd (p : Tm E Γ (.prod a b)) (h : (Tm.snd p).queries ⊆ K)
    (hp : p.queries ⊆ K) : (Tm.snd p).restrict h = Tm.snd (p.restrict hp) :=
  rfl

theorem restrict_inl (x : Tm E Γ a) (h : (Tm.inl (b := b) x).queries ⊆ K) (hx : x.queries ⊆ K) :
    (Tm.inl x).restrict h = Tm.inl (x.restrict hx) :=
  rfl

theorem restrict_inr (y : Tm E Γ b) (h : (Tm.inr (a := a) y).queries ⊆ K) (hy : y.queries ⊆ K) :
    (Tm.inr y).restrict h = Tm.inr (y.restrict hy) :=
  rfl

theorem restrict_case (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c)
    (h : (Tm.case s l r).queries ⊆ K) (hs : s.queries ⊆ K) (hl : l.queries ⊆ K)
    (hr : r.queries ⊆ K) :
    (Tm.case s l r).restrict h = Tm.case (s.restrict hs) (l.restrict hl) (r.restrict hr) := by
  refine congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.case a b c)))
    (funext fun p => ?_)
  fin_cases p <;> rfl

theorem restrict_iter (n : Tm E Γ .nat) (f : Tm E Γ (.arr c c)) (i : Tm E Γ c)
    (h : (Tm.iter n f i).queries ⊆ K) (hn : n.queries ⊆ K) (hf : f.queries ⊆ K)
    (hi : i.queries ⊆ K) :
    (Tm.iter n f i).restrict h = Tm.iter (n.restrict hn) (f.restrict hf) (i.restrict hi) := by
  refine congrArg (Term.node (σ := signature (E.restrict K)) (.inl (.iter c))) (funext fun p => ?_)
  fin_cases p <;> rfl

theorem restrict_query (e : E.E) (x : Tm E Γ (E.dom e).toTy) (h : (Tm.query e x).queries ⊆ K)
    (hx : x.queries ⊆ K) :
    (Tm.query e x).restrict h =
      Tm.query (E := E.restrict K)
        ⟨e, h (Term.mem_heads_node_self (σ := signature E) (Γ := Γ) (Sum.inr (QueryOp.query e))
          fun _ => x)⟩ (x.restrict hx) :=
  rfl

/-- Restriction applies only primitives that the term applies. -/
theorem prims_restrict_subset (t : Tm E Γ a) (h : t.queries ⊆ K) :
    (t.restrict h).prims ⊆ t.prims := by
  induction t using Term.inductionOn with
  | hvar Γ a x => exact fun _ hx => hx.elim
  | hnode Γ a op args ih =>
    rintro ⟨a', b', p⟩ hp
    have hargs : ∀ i, Tm.queries (args i) ⊆ K := fun i => (queries_arg_subset op args i).trans h
    rcases op with op | op
    · change primHead ⟨a', b', p⟩ ∈ Term.heads (Term.node (σ := signature (E.restrict K))
        (.inl op) fun i => restrictAux K (args i) (hargs i)) at hp
      rcases (Term.mem_heads_node _ _ _).1 hp with hp | ⟨i, hi⟩
      · cases hp
        exact Term.mem_heads_node_self (σ := signature E) (.inl (.prim p)) args
      · exact prims_arg_subset _ args i (ih i (hargs i) hi)
    · cases op with
      | query e =>
        have he : e ∈ K := h (Term.mem_heads_node_self (σ := signature E) (.inr (.query e)) args)
        change primHead ⟨a', b', p⟩ ∈ Term.heads (Term.node (σ := signature (E.restrict K))
          (Γ := Γ) (.inr (QueryOp.query (E := E.restrict K) ⟨e, he⟩))
          fun i => restrictAux K (args i) (hargs i)) at hp
        rcases (Term.mem_heads_node _ _ _).1 hp with hp | ⟨i, hi⟩
        · exact (Option.some_ne_none _ (congrArg headQuery hp).symm).elim
        · exact prims_arg_subset _ args i (ih i (hargs i) hi)

/-- Restriction keeps the first-order fragment. -/
theorem FirstOrder.restrict {t : Tm E Γ a} (ht : t.FirstOrder) (h : t.queries ⊆ K) :
    (t.restrict h).FirstOrder := by
  induction ht with
  | var x => exact .var x
  | letE ha _ _ ihe ihb =>
    rw [restrict_letE _ _ h ((queries_arg_subset _ _ 0).trans h)
      ((queries_arg_subset _ _ 1).trans h)]
    exact .letE ha (ihe _) (ihb _)
  | seq ha _ _ ihe ihb =>
    rw [restrict_seq _ _ h ((queries_arg_subset _ _ 0).trans h)
      ((queries_arg_subset _ _ 1).trans h)]
    exact .seq ha (ihe _) (ihb _)
  | lit g v => rw [restrict_lit]; exact .lit g v
  | natLit n => rw [restrict_natLit]; exact .natLit n
  | prim p _ ih =>
    rw [restrict_prim _ _ h ((queries_arg_subset _ _ 0).trans h)]
    exact .prim p (ih _)
  | unit => rw [restrict_unit]; exact .unit
  | pair _ _ ihx ihy =>
    rw [restrict_pair _ _ h ((queries_arg_subset _ _ 0).trans h)
      ((queries_arg_subset _ _ 1).trans h)]
    exact .pair (ihx _) (ihy _)
  | fst _ ih =>
    rw [restrict_fst _ h ((queries_arg_subset _ _ 0).trans h)]
    exact .fst (ih _)
  | snd _ ih =>
    rw [restrict_snd _ h ((queries_arg_subset _ _ 0).trans h)]
    exact .snd (ih _)
  | inl hb _ ih =>
    rw [restrict_inl _ h ((queries_arg_subset _ _ 0).trans h)]
    exact .inl hb (ih _)
  | inr ha _ ih =>
    rw [restrict_inr _ h ((queries_arg_subset _ _ 0).trans h)]
    exact .inr ha (ih _)
  | case ha hb _ _ _ ihs ihl ihr =>
    rw [restrict_case _ _ _ h ((queries_arg_subset _ _ 0).trans h)
      ((queries_arg_subset _ _ 1).trans h) ((queries_arg_subset _ _ 2).trans h)]
    exact .case ha hb (ihs _) (ihl _) (ihr _)
  | iterLam hc _ _ _ ihn ihb ihi =>
    have hf := (queries_arg_subset _ _ 1).trans h
    rw [restrict_iter _ _ _ h ((queries_arg_subset _ _ 0).trans h) hf
      ((queries_arg_subset _ _ 2).trans h), restrict_lam _ hf ((queries_arg_subset _ _ 0).trans hf)]
    exact .iterLam hc (ihn _) (ihb _) (ihi _)
  | query e _ ih =>
    rw [restrict_query _ _ h ((queries_arg_subset _ _ 0).trans h)]
    exact .query _ (ih _)

end Tm

/-! ## The logical relation along a lens -/

section Rel

variable {Q' Q : PFunctor.{u, u}} (l : PFunctor.Lens Q' Q)

/-- The logical relation along a lens `l` between values whose programs run in `Q'` and in `Q`:
equality at the ground types, unit and the natural numbers, componentwise at products and sums,
and at a function type, related arguments go to programs related by `FreeRel` after relabelling
along `l`. -/
@[expose] def LRel : (a : Ty B.G) → Val B Q' a → Val B Q a → Prop
  | .base _, v, w => v = w
  | .unit, _, _ => True
  | .nat, v, w => v = w
  | .prod a b, v, w => LRel a v.1 w.1 ∧ LRel b v.2 w.2
  | .sum a b, v, w => Sum.LiftRel (LRel a) (LRel b) v w
  | .arr a b, v, w => ∀ x y, LRel a x y → FreeRel Q (LRel b) ((v x).mapLens l) (w y)

/-- At the type of a first-order arity, two values are related along a lens exactly when they
have the same data. -/
theorem lRel_toTy_iff {a : FOTy B.G} {v : Val B Q' a.toTy} {w : Val B Q a.toTy} :
    LRel l a.toTy v w ↔ Val.toData a v = Val.toData a w := by
  induction a with
  | base g => exact Iff.rfl
  | unit => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | prod a b iha ihb =>
    change LRel l a.toTy v.1 w.1 ∧ LRel l b.toTy v.2 w.2 ↔ (_, _) = (_, _)
    rw [iha, ihb, Prod.mk.injEq]
  | sum a b iha ihb =>
    cases v <;> cases w <;> simp [LRel, Val.toData, iha, ihb]

/-- The values of the same data are related along a lens. -/
theorem lRel_ofData (a : FOTy B.G) (d : a.den B.den) :
    LRel l a.toTy (Val.ofData (Q := Q') a d) (Val.ofData (Q := Q) a d) :=
  (lRel_toTy_iff l).mpr (by rw [Val.toData_ofData, Val.toData_ofData])

variable {l} {α β γ δ : Type u} {R : α → β → Prop} {R' : γ → δ → Prop}

/-- Related programs continued by related continuations are related after relabelling. -/
theorem freeRel_mapLens_bind {x : PFunctor.FreeM Q' α} {y : PFunctor.FreeM Q β}
    {f : α → PFunctor.FreeM Q' γ} {g : β → PFunctor.FreeM Q δ}
    (hxy : FreeRel Q R (x.mapLens l) y)
    (hfg : ∀ a b, R a b → FreeRel Q R' ((f a).mapLens l) (g b)) :
    FreeRel Q R' ((x >>= f).mapLens l) (y >>= g) := by
  rw [FreeM.mapLens_bind']
  exact FreeRel.bind hxy hfg

/-- A program that relabels to another, followed by related programs. -/
theorem freeRel_mapLens_seq {x : PFunctor.FreeM Q' PUnit} {y : PFunctor.FreeM Q PUnit}
    (hxy : x.mapLens l = y) {f : PFunctor.FreeM Q' γ} {g : PFunctor.FreeM Q δ}
    (hfg : FreeRel Q R' (f.mapLens l) g) :
    FreeRel Q R' ((x >>= fun _ => f).mapLens l) (y >>= fun _ => g) :=
  freeRel_mapLens_bind (R := fun _ _ => True)
    (FreeRel.mono (fun _ _ _ => trivial) (freeRel_eq_iff.2 hxy)) fun _ _ _ => hfg

variable {E' : Effect B} {ω : Type u} {M' : Runner E' Q' ω} {M : Runner E Q ω} (π : Price B ω)

/-- The iterations of related functions from related seeds are related after relabelling, when
the runners' steps agree along the lens. -/
theorem freeRel_mapLens_iterT {c : Ty B.G} (hstep : ∀ w, (M'.step w).mapLens l = M.step w)
    {f' : Val B Q' (.arr c c)} {f : Val B Q (.arr c c)} (hf : LRel l (.arr c c) f' f)
    {i' : Val B Q' c} {i : Val B Q c} (hi : LRel l c i' i) (n : ℕ) :
    FreeRel Q (LRel l c) ((iterT M' π f' i' n).mapLens l) (iterT M π f i n) := by
  induction n with
  | zero => exact .pure hi
  | succ n ih =>
    exact freeRel_mapLens_bind ih fun s s' hs => freeRel_mapLens_seq (hstep _) (hf s s' hs)

/-- Related values give related environments of one variable. -/
theorem liftRel_lRel_cons {a : Ty B.G} {x : Val B Q' a} {y : Val B Q a} (h : LRel l a x y) :
    Env.LiftRel (LRel l) (Env.cons x Env.empty) (Env.cons y Env.empty) :=
  (Env.liftRel_empty _).cons h

/-- The constructors of D without effects send related arguments to related results, when the
runners' steps agree along the lens. -/
theorem coreCBV_lRel (hstep : ∀ w, (M'.step w).mapLens l = M.step w) {a : Ty B.G}
    (op : CoreOp B a)
    (k' : (p : (core B).Arg op) → Env (Val B Q') ((core B).binders op p) →
      PFunctor.FreeM Q' (Val B Q' ((core B).sort op p)))
    (k : (p : (core B).Arg op) → Env (Val B Q) ((core B).binders op p) →
      PFunctor.FreeM Q (Val B Q ((core B).sort op p)))
    (hk : ∀ p ξ' ξ, Env.LiftRel (LRel l) ξ' ξ →
      FreeRel Q (LRel l _) ((k' p ξ').mapLens l) (k p ξ)) :
    FreeRel Q (LRel l a) ((coreCBV M' π op k').mapLens l) (coreCBV M π op k) := by
  have h0 := Env.liftRel_empty (LRel (B := B) l)
  cases op with
  | lam a b => exact .pure fun x y hxy => hk 0 _ _ (liftRel_lRel_cons hxy)
  | app a b =>
    exact freeRel_mapLens_bind (hk 0 _ _ h0) fun g g' hg =>
      freeRel_mapLens_bind (hk 1 _ _ h0) fun x x' hx => freeRel_mapLens_seq (hstep _) (hg x x' hx)
  | letE a b =>
    exact freeRel_mapLens_bind (hk 0 _ _ h0) fun x x' hx =>
      freeRel_mapLens_seq (hstep _) (hk 1 _ _ (liftRel_lRel_cons hx))
  | seq a b =>
    exact freeRel_mapLens_bind (hk 0 _ _ h0) fun _ _ _ =>
      freeRel_mapLens_seq (hstep _) (hk 1 _ _ h0)
  | lit g v => exact .pure rfl
  | natLit n => exact .pure rfl
  | prim p =>
    refine freeRel_mapLens_bind (hk 0 _ _ h0) fun x x' hx => ?_
    rw [← (lRel_toTy_iff l).mp hx]
    exact freeRel_mapLens_seq (hstep _) (.pure (lRel_ofData l _ _))
  | unit => exact .pure trivial
  | pair a b =>
    exact freeRel_mapLens_bind (hk 0 _ _ h0) fun x x' hx =>
      freeRel_mapLens_bind (hk 1 _ _ h0) fun y y' hy => .pure ⟨hx, hy⟩
  | fst a b => exact freeRel_mapLens_bind (hk 0 _ _ h0) fun _ _ hp => .pure hp.1
  | snd a b => exact freeRel_mapLens_bind (hk 0 _ _ h0) fun _ _ hp => .pure hp.2
  | inl a b => exact freeRel_mapLens_bind (hk 0 _ _ h0) fun _ _ hx => .pure (Sum.LiftRel.inl hx)
  | inr a b => exact freeRel_mapLens_bind (hk 0 _ _ h0) fun _ _ hy => .pure (Sum.LiftRel.inr hy)
  | case a b c =>
    refine freeRel_mapLens_bind (hk 0 _ _ h0) fun s s' hs => freeRel_mapLens_seq (hstep _) ?_
    cases hs with
    | inl h => exact hk 1 _ _ (liftRel_lRel_cons h)
    | inr h => exact hk 2 _ _ (liftRel_lRel_cons h)
  | iter c =>
    refine freeRel_mapLens_bind (hk 0 _ _ h0) fun n n' hn => ?_
    cases hn
    exact freeRel_mapLens_bind (hk 1 _ _ h0) fun f f' hf =>
      freeRel_mapLens_bind (hk 2 _ _ h0) fun i i' hi => freeRel_mapLens_iterT π hstep hf hi _

end Rel

namespace Tm

variable {Q' Q : PFunctor.{u, u}} (l : PFunctor.Lens Q' Q) {ω : Type u}
  {M' : Runner (E.restrict K) Q' ω} {M : Runner E Q ω} (π : Price B ω)

/-- **Restriction along a lens.** For runners whose steps and calls agree along `l`, the reading
of the restricted term relabelled along `l` and the reading of the term are related, in related
environments. -/
theorem restrict_rel (hstep : ∀ w, (M'.step w).mapLens l = M.step w)
    (hcall : ∀ e x, (M'.call e x).mapLens l = M.call e.val x) {Γ : List (Ty B.G)} {a : Ty B.G}
    (t : Tm E Γ a) (h : t.queries ⊆ K) {η' : Env (Val B Q') Γ} {ζ : Env (Val B Q) Γ}
    (hη : Env.LiftRel (LRel l) η' ζ) :
    FreeRel Q (LRel l a) (((t.restrict h).denoteCBV (cbv M' π) η').mapLens l)
      (t.denoteCBV (cbv M π) ζ) := by
  induction t using Term.inductionOn with
  | hvar Γ a x => exact .pure (hη a x)
  | hnode Γ a op args ih =>
    cases op with
    | inl op => exact coreCBV_lRel π hstep op _ _ fun p ξ' ξ hξ => ih p _ (hξ.append hη)
    | inr op =>
      cases op with
      | query e =>
        refine freeRel_mapLens_bind (ih 0 _ ((Env.liftRel_empty _).append hη)) fun x x' hx => ?_
        rw [← (lRel_toTy_iff l).mp hx]
        exact freeRel_mapLens_bind (freeRel_eq_iff.2 (hcall _ _)) fun _ _ hy =>
          hy ▸ .pure (lRel_ofData l _ _)

/-- At a ground type, the denotation of the restricted term with its calls relabelled along the
inclusion is the denotation of the term, in related environments. -/
theorem den_restrict {Γ : List (Ty B.G)} {g : B.G} (t : Tm E Γ (.base g)) (h : t.queries ⊆ K)
    {η' : Env (Val B (E.restrict K).toPFunctor) Γ} {ζ : Env (Val B E.toPFunctor) Γ}
    (hη : Env.LiftRel (LRel (E.inclLens K)) η' ζ) :
    ((t.restrict h).den η').mapLens (E.inclLens K) = t.den ζ :=
  freeRel_eq_iff.1 (restrict_rel (E.inclLens K) (Price.unit B) (fun _ => rfl) (fun _ _ => rfl)
    t h hη)

/-- At a ground type, the evaluation of the restricted term with its calls relabelled along the
inclusion is the evaluation of the term, in related environments. -/
theorem eval_restrict {Γ : List (Ty B.G)} {g : B.G} (t : Tm E Γ (.base g)) (h : t.queries ⊆ K)
    {η' : Env (Val B (Ticked (E.restrict K).toPFunctor ω)) Γ}
    {ζ : Env (Val B (Ticked E.toPFunctor ω)) Γ}
    (hη : Env.LiftRel (LRel ((E.inclLens K).sumMap (PFunctor.Lens.id _))) η' ζ) :
    ((t.restrict h).eval π η').mapLens ((E.inclLens K).sumMap (PFunctor.Lens.id _)) =
      t.eval π ζ :=
  freeRel_eq_iff.1 (restrict_rel _ π (fun _ => rfl) (fun _ _ => rfl) t h hη)

/-- At a ground type, the cost of the evaluation of the restricted term, with the call charges and
the allowed answers read through the inclusion, is the cost of the evaluation of the term, in
related environments. -/
theorem costUnder_eval_restrict [AddMonoid ω] [CompleteLattice ω] {Γ : List (Ty B.G)} {g : B.G}
    (t : Tm E Γ (.base g)) (h : t.queries ⊆ K) (q : E.toPFunctor.A → ω)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop)
    {η' : Env (Val B (Ticked (E.restrict K).toPFunctor ω)) Γ}
    {ζ : Env (Val B (Ticked E.toPFunctor ω)) Γ}
    (hη : Env.LiftRel (LRel ((E.inclLens K).sumMap (PFunctor.Lens.id _))) η' ζ) :
    FreeM.costUnder (Sum.elim (q ∘ (E.inclLens K).toFunA) id)
        (allowsLeft fun x => allows ((E.inclLens K).toFunA x)) ((t.restrict h).eval π η') =
      FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (t.eval π ζ) := by
  rw [← eval_restrict π t h hη, FreeM.costUnder_mapLens]
  congr 1
  · funext x
    rcases x with x | w <;> rfl
  · funext x d
    rcases x with x | w
    · exact propext ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨_, hd, he⟩ => he ▸ hd⟩
    · exact propext ⟨fun _ => ⟨d, trivial, rfl⟩, fun _ => trivial⟩

end Tm

/-! ## First-order environments -/

section FirstOrder

variable {B : Ground.{0}} {Q' Q : PFunctor.{0, 0}} (l : PFunctor.Lens Q' Q)

/-- Embedded first-order values are related to themselves along every lens. -/
theorem lRel_toVal : (a : Ty B.G) → (v : FOVal B a) → LRel l a (toVal a v) (toVal a v)
  | .base _, _ | .nat, _ => rfl
  | .unit, _ => trivial
  | .prod a b, v => ⟨lRel_toVal a v.1, lRel_toVal b v.2⟩
  | .sum a _, .inl v => .inl (lRel_toVal a v)
  | .sum _ b, .inr v => .inr (lRel_toVal b v)
  | .arr _ _, v => v.elim

/-- The two embeddings of a first-order environment are related along every lens. -/
theorem liftRel_lRel_toEnv (Γ : List (Ty B.G)) (η : FOEnv B Γ) :
    Env.LiftRel (LRel l) (toEnv Γ η) (toEnv Γ η) := fun a x => by
  rw [toEnv_apply, toEnv_apply]
  exact lRel_toVal l a _

end FirstOrder

end IPFunctor.CostD

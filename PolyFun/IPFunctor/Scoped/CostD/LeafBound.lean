/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
public import PolyFun.IPFunctor.Scoped.CostD.Uses

/-!
# The leaves of a first-order result are bounded by the budget

A first-order value of D is built from leaves: ground values and natural numbers. A run of a
first-order term builds the leaves of its result from the leaves of its environment, the literals
of the term, the leaves of the results of primitives and those of the answers of calls. When each
leaf of the result of each primitive the term applies exceeds its price in size by at most a
constant of the primitive (`LeafRepr.leafMaxData`), and each leaf of each allowed answer exceeds
the call's charge by at most a constant of the operation, a budget `b` on the evaluation bounds the
last two up to these constants. So there is a constant `L`, from the literals and the constants of
the primitives and operations the term uses, such that every result the evaluation returns along
allowed answers within budget `b` has its leaves of size at most the largest of the environment's
leaves and `L + b` (`Tm.FirstOrder.exists_leafMax_le`).
Duplication does not grow a leaf, so the bound holds at every round of an `iter`, whatever the
count.

The proof unfolds the evaluator one constructor at a time (`Tm.eval_letE` and its siblings in
`CostD/Semantics.lean` and `CostD/Unfold.lean`), and passes the hypothesis on the primitives to
each subterm (`Tm.prims_arg_subset`).

## Main statements

* `IPFunctor.CostD.Tm.FirstOrder.exists_leafMax_le`: the leaves of every result are bounded by
  those of the environment, a constant and the budget.
-/

public section

universe u v

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

/-! ## The leaf bound -/

section Leaf

variable {B : Ground.{0}} {E : Effect B} {C : StepClass.{0, v}} [C.HasSize] (ρ : LeafRepr C B)
  {π : Price B ℕ∞} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop}

private theorem le_bound_of_le {x e : ℕ∞} {L L' : ℕ} {b : ℕ∞} (h : x ≤ max e ((L : ℕ∞) + b))
    (hL : L ≤ L') : x ≤ max e ((L' : ℕ∞) + b) :=
  h.trans (max_le_max le_rfl (add_le_add_left (Nat.cast_le.2 hL) _))

private theorem cast_max (m n : ℕ) : ((max m n : ℕ) : ℕ∞) = max (m : ℕ∞) n :=
  Nat.mono_cast.map_max

/-- A size at most a charge plus `c`, where the budget `b` covers the charge, is within the bound
`L + b` once `c ≤ L`. -/
private theorem le_max_add_of_le {x w b e : ℕ∞} {c : ℕ} (hx : x ≤ w + c) (hw : w ≤ b) :
    x ≤ max e ((c : ℕ∞) + b) :=
  le_max_of_le_right (hx.trans (by rw [add_comm]; exact add_le_add_right hw _))

/-- The leaf bound of a term whose primitives are among those in `K` that the hypothesis covers.
-/
private theorem Tm.FirstOrder.exists_leafMax_le_of_subset
    {K : Set (Σ a b : FOTy B.G, B.Prim a b)}
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ K → ∃ c : ℕ, ∀ x : a.den B.den,
      (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e : E.E, ∃ c : ℕ, ∀ (x : (E.dom e).den B.den) (d : (E.cod e).den B.den),
      allows ⟨e, x⟩ d → (ρ.leafMaxData (E.cod e) d : ℕ∞) ≤ q ⟨e, x⟩ + c)
    {Γ : List (Ty B.G)} {a : Ty B.G} {t : Tm E Γ a} (ht : t.FirstOrder) (hK : t.prims ⊆ K)
    (hΓ : Ty.FirstOrderCtx Γ) (ha : a.FirstOrder) :
    ∃ L : ℕ, ∀ (η : FOEnv B Γ) (b : ℕ∞),
      FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η)) (Sum.elim q id) (allowsLeft allows) b →
      FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (t.eval π (toEnv Γ η)) fun v =>
        (ρ.leafMax a (toFO a ha v) : ℕ∞) ≤ max (ρ.leafMaxEnv Γ η : ℕ∞) ((L : ℕ∞) + b) := by
  -- Binding a value within the final bound keeps the bound of the body within the final bound.
  have hcons {Γ : List (Ty B.G)} {a : Ty B.G} {η : FOEnv B Γ} {v : FOVal B a} {L L' : ℕ}
      {w m : ℕ∞} (hv : (ρ.leafMax a v : ℕ∞) ≤ max (ρ.leafMaxEnv Γ η : ℕ∞) (L' + m)) (hL : L ≤ L')
      (hw : w ≤ max (ρ.leafMaxEnv (a :: Γ) (v, η) : ℕ∞) (L + m)) :
      w ≤ max (ρ.leafMaxEnv Γ η : ℕ∞) (L' + m) :=
    (le_bound_of_le hw hL).trans
      (max_le ((cast_max _ _).trans_le (max_le hv (le_max_left _ _))) (le_max_right _ _))
  induction ht with
  | var x =>
    refine ⟨0, fun η m _ => ?_⟩
    change (ρ.leafMax _ (toFO _ ha (toEnv _ η _ x)) : ℕ∞) ≤ _
    rw [toEnv_apply, toFO_toVal]
    exact le_max_of_le_left (Nat.cast_le.2 (ρ.leafMax_get_le η x))
  | lit g v =>
    exact ⟨StepClass.HasSize.size (ρ.ground g) v, fun η m _ => le_max_of_le_right le_self_add⟩
  | natLit n =>
    exact ⟨StepClass.HasSize.size ρ.nat n, fun η m _ => le_max_of_le_right le_self_add⟩
  | unit =>
    exact ⟨0, fun η m _ => le_max_of_le_left (Nat.cast_le.2 (Nat.zero_le _))⟩
  | @prim Γ a' b' p x _ _ =>
    obtain ⟨c, hc⟩ := hprimOut p (hK (Tm.mem_prims_prim p x))
    refine ⟨c, fun η m hb => ?_⟩
    rw [Tm.eval_prim] at hb ⊢
    rw [FreeM.wpFold_bind]
    refine FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _ (fun v hv _ _ => ?_)
      hb.wpFold_demonicUnder_bind
    change (ρ.leafMax b'.toTy (toFO b'.toTy ha _) : ℕ∞) ≤ _
    rw [toFO_ofData, LeafRepr.leafMax_ofData]
    exact le_max_add_of_le (hc _) (isChargeBoundUnder_of_tick_bind hv).1
  | @pair Γ a b x y hx hy ihx ihy =>
    obtain ⟨Lx, hLx⟩ := ihx ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ ha.1
    obtain ⟨Ly, hLy⟩ := ihy ((Tm.prims_arg_subset _ _ 1).trans hK) hΓ ha.2
    refine ⟨max Lx Ly, fun η m hb => ?_⟩
    rw [Tm.eval_pair] at hb ⊢
    exact hb.wpFold_demonicUnder_bind_of (hLx η m) fun v hv hbv =>
      hbv.wpFold_demonicUnder_bind_of (hLy η m) fun w hw _ => (cast_max _ _).trans_le
        (max_le (le_bound_of_le hv (le_max_left _ _)) (le_bound_of_le hw (le_max_right _ _)))
  | @fst Γ a b p hp ihp =>
    obtain ⟨L, hL⟩ := ihp ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ (hp.type_firstOrder hΓ)
    refine ⟨L, fun η m hb => ?_⟩
    rw [Tm.eval_fst] at hb ⊢
    exact hb.wpFold_demonicUnder_bind_of (hL η m) fun _ hv _ =>
      (Nat.cast_le.2 (le_max_left _ (ρ.leafMax b _))).trans hv
  | @snd Γ a b p hp ihp =>
    obtain ⟨L, hL⟩ := ihp ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ (hp.type_firstOrder hΓ)
    refine ⟨L, fun η m hb => ?_⟩
    rw [Tm.eval_snd] at hb ⊢
    exact hb.wpFold_demonicUnder_bind_of (hL η m) fun _ hv _ =>
      (Nat.cast_le.2 (le_max_right (ρ.leafMax a _) _)).trans hv
  | inl _ _ ih =>
    obtain ⟨L, hL⟩ := ih ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ ha.1
    refine ⟨L, fun η m hb => ?_⟩
    rw [Tm.eval_inl] at hb ⊢
    exact hb.wpFold_demonicUnder_bind_of (hL η m) fun v hv _ => hv
  | inr _ _ ih =>
    obtain ⟨L, hL⟩ := ih ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ ha.2
    refine ⟨L, fun η m hb => ?_⟩
    rw [Tm.eval_inr] at hb ⊢
    exact hb.wpFold_demonicUnder_bind_of (hL η m) fun v hv _ => hv
  | @letE Γ a' b' e body ha' _ _ ihe ihb =>
    obtain ⟨Le, hLe⟩ := ihe ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ ha'
    obtain ⟨Lb, hLb⟩ := ihb ((Tm.prims_arg_subset _ _ 1).trans hK) ⟨ha', hΓ⟩ ha
    refine ⟨max Le Lb, fun η m hb => ?_⟩
    rw [Tm.eval_letE] at hb ⊢
    refine hb.wpFold_demonicUnder_bind_of (hLe η m) fun v hv hbv => ?_
    obtain ⟨-, hbody⟩ := isChargeBoundUnder_of_tick_bind hbv
    intro _ _
    rw [cons_toEnv ha'] at hbody ⊢
    exact FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _
      (fun _ => hcons (le_bound_of_le hv (le_max_left _ _)) (le_max_right _ _)) (hLb _ m hbody)
  | @seq Γ a' b' e body ha' _ _ ihe ihb =>
    obtain ⟨Le, hLe⟩ := ihe ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ ha'
    obtain ⟨Lb, hLb⟩ := ihb ((Tm.prims_arg_subset _ _ 1).trans hK) hΓ ha
    refine ⟨Lb, fun η m hb => ?_⟩
    rw [Tm.eval_seq] at hb ⊢
    exact hb.wpFold_demonicUnder_bind_of (hLe η m) fun _ _ hbv _ _ =>
      hLb η m (isChargeBoundUnder_of_tick_bind hbv).2
  | @case Γ a' b' c s l r ha' hb' _ _ _ ihs ihl ihr =>
    obtain ⟨Ls, hLs⟩ := ihs ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ ⟨ha', hb'⟩
    obtain ⟨Ll, hLl⟩ := ihl ((Tm.prims_arg_subset _ _ 1).trans hK) ⟨ha', hΓ⟩ ha
    obtain ⟨Lr, hLr⟩ := ihr ((Tm.prims_arg_subset _ _ 2).trans hK) ⟨hb', hΓ⟩ ha
    refine ⟨max Ls (max Ll Lr), fun η m hb => ?_⟩
    rw [Tm.eval_case] at hb ⊢
    refine hb.wpFold_demonicUnder_bind_of (hLs η m) fun v hv hbv => ?_
    obtain ⟨-, hbranch⟩ := isChargeBoundUnder_of_tick_bind hbv
    intro _ _
    cases v with
    | inl x =>
      simp only [Sum.elim_inl, cons_toEnv ha'] at hbranch ⊢
      exact FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _
        (fun _ => hcons (le_bound_of_le hv (le_max_left _ _))
          (le_max_of_le_right (le_max_left _ _))) (hLl _ m hbranch)
    | inr y =>
      simp only [Sum.elim_inr, cons_toEnv hb'] at hbranch ⊢
      exact FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _
        (fun _ => hcons (le_bound_of_le hv (le_max_left _ _))
          (le_max_of_le_right (le_max_right _ _))) (hLr _ m hbranch)
  | @iterLam Γ c n body i hc _ _ _ ihn ihb ihi =>
    obtain ⟨Ln, hLn⟩ := ihn ((Tm.prims_arg_subset _ _ 0).trans hK) hΓ trivial
    obtain ⟨Lb, hLb⟩ := ihb ((Tm.prims_arg_subset _ _ 0).trans
      ((Tm.prims_arg_subset _ _ 1).trans hK)) ⟨hc, hΓ⟩ hc
    obtain ⟨Li, hLi⟩ := ihi ((Tm.prims_arg_subset _ _ 2).trans hK) hΓ hc
    refine ⟨max Li Lb, fun η m hb => ?_⟩
    rw [Tm.eval_iterLam] at hb ⊢
    -- The invariant of the loop: every state's leaves are within the final bound.
    have hloop : ∀ (k : ℕ) (s : Val B (Ticked E.toPFunctor ℕ∞) c),
        (ρ.leafMax c (toFO c hc s) : ℕ∞) ≤ max (ρ.leafMaxEnv Γ η : ℕ∞) (↑(max Li Lb) + m) →
        FreeM.IsChargeBoundUnder
          (iterT (Runner.timed E ℕ∞) π (fun x => body.eval π (Env.cons x (toEnv Γ η))) s k)
          (Sum.elim q id) (allowsLeft allows) m →
        FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows))
          (iterT (Runner.timed E ℕ∞) π (fun x => body.eval π (Env.cons x (toEnv Γ η))) s k)
          fun v => (ρ.leafMax c (toFO c hc v) : ℕ∞) ≤
            max (ρ.leafMaxEnv Γ η : ℕ∞) (↑(max Li Lb) + m) := by
      intro k s hs
      induction k with
      | zero => exact fun _ => hs
      | succ k ih =>
        refine fun hk => hk.wpFold_demonicUnder_bind_of ih fun v hv hbv => ?_
        obtain ⟨-, hbody⟩ := isChargeBoundUnder_of_tick_bind hbv
        intro _ _
        simp only [cons_toEnv hc] at hbody ⊢
        exact FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _
          (fun _ => hcons hv (le_max_right _ _)) (hLb _ m hbody)
    exact hb.wpFold_demonicUnder_bind_of (hLn η m) fun k _ hbk =>
      hbk.wpFold_demonicUnder_bind_of (hLi η m) fun s hs hbs =>
        hloop _ s (le_bound_of_le hs (le_max_left _ _)) hbs
  | @query Γ e x _ _ =>
    obtain ⟨c, hc⟩ := hcallOut e
    refine ⟨c, fun η m hb => ?_⟩
    rw [Tm.eval_query] at hb ⊢
    rw [FreeM.wpFold_bind]
    refine FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _ (fun v hv d hd => ?_)
      hb.wpFold_demonicUnder_bind
    change (ρ.leafMax (E.cod e).toTy (toFO (E.cod e).toTy ha _) : ℕ∞) ≤ _
    rw [toFO_ofData, LeafRepr.leafMax_ofData]
    exact le_max_add_of_le (hc _ d hd) (by simpa using hv.1)

/-- **The leaf bound.** Let each leaf of the result of each primitive that a first-order term
applies exceed its price in size by at most a constant of the primitive, and each leaf of each
allowed answer of a call exceed the call's charge by at most a constant of the operation. Then the
term, in a first-order context, has a constant `L` such that, within a budget `b` from nothing
spent, every result of its evaluation along allowed answers has leaves of size at most the largest
of the environment's leaves and `L + b`. -/
theorem Tm.FirstOrder.exists_leafMax_le
    (hcallOut : ∀ e : E.E, ∃ c : ℕ, ∀ (x : (E.dom e).den B.den) (d : (E.cod e).den B.den),
      allows ⟨e, x⟩ d → (ρ.leafMaxData (E.cod e) d : ℕ∞) ≤ q ⟨e, x⟩ + c)
    {Γ : List (Ty B.G)} {a : Ty B.G} {t : Tm E Γ a} (ht : t.FirstOrder)
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, (ρ.leafMaxData b (B.apply p x) : ℕ∞) ≤ π.prim p x + c)
    (hΓ : Ty.FirstOrderCtx Γ) (ha : a.FirstOrder) :
    ∃ L : ℕ, ∀ (η : FOEnv B Γ) (b : ℕ∞),
      FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η)) (Sum.elim q id) (allowsLeft allows) b →
      FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (t.eval π (toEnv Γ η)) fun v =>
        (ρ.leafMax a (toFO a ha v) : ℕ∞) ≤ max (ρ.leafMaxEnv Γ η : ℕ∞) ((L : ℕ∞) + b) :=
  ht.exists_leafMax_le_of_subset ρ hprimOut hcallOut subset_rfl hΓ ha

end Leaf

end IPFunctor.CostD

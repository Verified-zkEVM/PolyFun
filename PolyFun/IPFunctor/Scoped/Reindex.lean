/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.Transport
public import PolyFun.IPFunctor.Free.Reindex

/-!
# Reindexing binding signatures

A homomorphism `Hom σ τ f` of binding signatures along a map of sorts `f : S → T` translates each
constructor of `σ` to a constructor of `τ`. For each target argument it selects a source
argument, whose binder list and result sort must match after applying `f`. This selection can
drop or repeat subterms. `Term.map` translates a term along a homomorphism, with `f` acting on its
context and result sort. Binding positions stay distinct even when the sort map identifies
sorts, as can happen when instantiating type variables.

## Main definitions

* `IPFunctor.ScopedSignature.Hom`: a constructor map compatible with a map of sorts.
* `IPFunctor.ScopedSignature.Hom.toReindexing`: the reindexing of syntax polynomials that a
  homomorphism gives.
* `IPFunctor.ScopedSignature.Term.map`: translate a term along the constructor and argument
  maps, keeping the positions of the variables it translates.
* `IPFunctor.ScopedSignature.Substitution.map`: translate each image of a substitution.
* `IPFunctor.ScopedSignature.Term.cast` and `IPFunctor.ScopedSignature.Substitution.cast`:
  transport along equalities of contexts and sorts.

## Main statements

* `IPFunctor.ScopedSignature.Term.map_node`: a translated constructor reads each target argument
  from its selected source child, transported to the target binders and sort.
* `IPFunctor.ScopedSignature.Term.map_rename`: translation commutes with renaming.
* `IPFunctor.ScopedSignature.Term.map_subst`: translation commutes with simultaneous
  substitution, including under binders.

## Implementation notes

The term map uses `IFreeM.reindex`, defined in `PolyFun/IPFunctor/Free/Reindex.lean`.
-/

public section

universe u v w u' v' w'

namespace IPFunctor.ScopedSignature

variable {S : Type u} {T : Type u'}

/-- A constructor map compatible with a change of sorts and binding scopes. -/
structure Hom (σ : ScopedSignature.{u, v, w} S) (τ : ScopedSignature.{u', v', w'} T)
    (f : S → T) where
  /-- Translate a constructor. -/
  op : {a : S} → σ.Op a → τ.Op (f a)
  /-- Supply each target argument from an original argument. -/
  arg : ∀ {a} (o : σ.Op a), τ.Arg (op o) → σ.Arg o
  /-- Translate every newly bound sort in its original order. -/
  binders : ∀ {a} (o : σ.Op a) p,
    (σ.binders o (arg o p)).map f = τ.binders (op o) p
  /-- Translate the result sort of each argument. -/
  sort : ∀ {a} (o : σ.Op a) p, f (σ.sort o (arg o p)) = τ.sort (op o) p

variable {σ : ScopedSignature.{u, v, w} S} {τ : ScopedSignature.{u', v', w'} T} {f : S → T}

/-- Translate the context and result sort of a typing judgment. -/
@[expose, reducible] def mapJudgment (f : S → T) (j : Judgment S) : Judgment T :=
  (j.1.map f, f j.2)

/-- A binding-signature homomorphism gives an indexed-polynomial reindexing. -/
@[expose] def Hom.toReindexing (h : Hom σ τ f) :
    Reindexing σ.polynomial τ.polynomial (mapJudgment f) where
  op _ o := h.op o
  arg _ o p := h.arg o p
  source j o p := by
    apply Prod.ext
    · change (σ.binders o (h.arg o p) ++ j.1).map f = _
      rw [List.map_append, h.binders]
    · exact h.sort o p

/-- Translate a term along `h`, applying the sort map to its context and result sort and
preserving variable positions. Each target argument translates the source argument that
`h.arg` selects, which lets the homomorphism drop or repeat subterms. -/
@[expose] def Term.map (h : Hom σ τ f) {Γ : List S} {a : S}
    (t : σ.Term Γ a) : τ.Term (Γ.map f) (f a) :=
  t.reindex h.toReindexing (fun _ x => x.map f)

@[simp] theorem Term.map_var (h : Hom σ τ f) {Γ : List S} {a : S} (x : ScopedVar Γ a) :
    (Term.var (σ := σ) x).map h = Term.var (x.map f) := rfl

/-- The mapped context of a child contains its translated binders before the ambient variables. -/
theorem Hom.context (h : Hom σ τ f) {Γ : List S} {a : S} (op : σ.Op a) (p : τ.Arg (h.op op)) :
    (σ.binders op (h.arg op p) ++ Γ).map f = τ.binders (h.op op) p ++ Γ.map f := by
  rw [List.map_append, h.binders]

namespace Term

/-- Transport a term along equalities of its context and result sort. -/
@[expose] def cast {Γ Δ : List S} {a b : S} (hc : Γ = Δ) (hs : a = b)
    (t : σ.Term Γ a) : σ.Term Δ b := hs ▸ hc ▸ t

/-- Mapping a node selects its source children and transports their binding judgments. -/
theorem map_node (h : Hom σ τ f) {Γ : List S} {a : S} (op : σ.Op a)
    (args : (p : σ.Arg op) → σ.Term (σ.binders op p ++ Γ) (σ.sort op p)) :
    (node op args).map h = node (h.op op) (fun p =>
      ((args (h.arg op p)).map h).cast (h.context op p) (h.sort op p)) := by
  change IFreeM.liftBind _ _ = IFreeM.liftBind _ _
  congr 1
  funext p
  exact transport _ _ _ _
where
  transport {Γ Δ : List T} {a b : T} (hc : Γ = Δ) (hs : a = b) (t : τ.Term Γ a)
      (e : (Γ, a) = (Δ, b)) :
      Eq.rec (motive := fun j _ => τ.Term j.1 j.2) t e = t.cast hc hs := by
    cases hc
    cases hs
    rfl

/-- Context normalization commutes with renaming. -/
theorem cast_rename {Γ Δ Γ' Δ' : List S} {a b : S}
    (hc : Γ = Γ') (hd : Δ = Δ') (hs : a = b) (ρ : Renaming Γ Δ) (t : σ.Term Γ a) :
    (t.rename ρ).cast hd hs = (t.cast hc hs).rename (Renaming.cast hc hd ρ) := by
  cases hc
  cases hd
  cases hs
  rfl

/-- Translating constructors commutes with renaming variables by position. -/
theorem map_rename (h : Hom σ τ f) {Γ Δ : List S} {a : S} (ρ : Renaming Γ Δ) (t : σ.Term Γ a) :
    (t.rename ρ).map h = (t.map h).rename (Renaming.map f ρ) := by
  induction t using Term.inductionOn generalizing Δ with
  | hvar => simp only [rename_var, map_var, Renaming.map_apply]
  | hnode Γ a op args ih =>
    simp only [rename_node, map_node]
    congr 1
    funext p
    rw [ih (h.arg op p), cast_rename (h.context op p)]
    congr 1
    apply eq_of_heq
    apply (Renaming.cast_heq _ _ _).trans
    apply (Renaming.cast_heq List.map_append List.map_append _).symm.trans
    apply (heq_of_eq (Renaming.map_liftMany _ _ _)).trans
    exact Renaming.liftMany_heq rfl rfl HEq.rfl (h.binders op p)

end Term

namespace Substitution

/-- Normalize the source and target contexts of a substitution. -/
@[expose] def cast {Γ Δ Γ' Δ' : List S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (θ : σ.Substitution Γ Δ) :
    σ.Substitution Γ' Δ' := hΔ ▸ hΓ ▸ θ

@[simp] theorem cast_self {Γ Δ : List S}
    (hΓ : Γ = Γ) (hΔ : Δ = Δ) (θ : σ.Substitution Γ Δ) :
    θ.cast hΓ hΔ = θ := rfl

@[simp] theorem cast_heq {Γ Δ Γ' Δ' : List S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (θ : σ.Substitution Γ Δ) :
    HEq (θ.cast hΓ hΔ) θ := by
  cases hΓ
  cases hΔ
  rfl

/-- Translate the images of a simultaneous substitution without merging positions. -/
@[expose] def map (h : Hom σ τ f)
    {Γ Δ : List S} (θ : σ.Substitution Γ Δ) :
    τ.Substitution (Γ.map f) (Δ.map f) :=
  Env.reindex f fun _ x => (θ _ x).map h

@[simp] theorem map_apply (h : Hom σ τ f)
    {Γ Δ : List S} (θ : σ.Substitution Γ Δ) {a : S} (x : ScopedVar Γ a) :
    θ.map h (f a) (x.map f) = (θ a x).map h :=
  Env.reindex_map _ _ x

/-- Context normalization commutes with protecting one fresh value variable. -/
theorem cast_lift {Γ Δ Γ' Δ' : List S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (θ : σ.Substitution Γ Δ) (a : S) :
    cast (congrArg (a :: ·) hΓ) (congrArg (a :: ·) hΔ) (lift θ a) =
      lift (cast hΓ hΔ θ) a := by
  cases hΓ
  cases hΔ
  rfl

/-- Translating a substitution commutes with lifting it under one binder. -/
theorem map_lift (h : Hom σ τ f)
    {Γ Δ : List S} (θ : σ.Substitution Γ Δ) (a : S) :
    map h (lift θ a) = lift (map h θ) (f a) := by
  funext b x
  induction x using ScopedVar.map_inductionOn f with
  | h b x =>
      rw [map_apply]
      cases x with
      | zero => rfl
      | succ x =>
          simp only [lift, ScopedVar.map, map_apply, Term.weaken, Term.map_rename]
          congr 1
          funext b y
          induction y using ScopedVar.map_inductionOn f with
          | h b y => simp only [Renaming.map_apply, ScopedVar.map]

/-- Translating a substitution commutes with lifting it under a list of binders. -/
theorem map_liftMany (h : Hom σ τ f)
    {Γ Δ : List S} (θ : σ.Substitution Γ Δ) (Ξ : List S) :
    cast List.map_append List.map_append (map h (liftMany θ Ξ)) =
      liftMany (map h θ) (Ξ.map f) := by
  induction Ξ with
  | nil => rfl
  | cons a Ξ ih =>
      change cast (congrArg (f a :: ·) List.map_append)
        (congrArg (f a :: ·) List.map_append) (map h (lift (liftMany θ Ξ) a)) = _
      rw [map_lift, cast_lift
        (show (Ξ ++ Γ).map f = Ξ.map f ++ Γ.map f from List.map_append)
        (show (Ξ ++ Δ).map f = Ξ.map f ++ Δ.map f from List.map_append), ih]
      rfl

/-- Lifting respects equal contexts, images and fresh binding blocks. -/
theorem liftMany_heq {Γ Δ Γ' Δ' Ξ Ξ' : List S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    {θ : σ.Substitution Γ Δ} {η : σ.Substitution Γ' Δ'}
    (hθ : HEq θ η) (hΞ : Ξ = Ξ') :
    HEq (liftMany θ Ξ) (liftMany η Ξ') := by
  cases hΓ
  cases hΔ
  cases hΞ
  cases eq_of_heq hθ
  rfl

end Substitution

/-- Normalizing a context before substitution also normalizes its variable assignment. -/
theorem Term.cast_subst
    {Γ Δ Γ' Δ' : List S} {a b : S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (ha : a = b)
    (θ : σ.Substitution Γ Δ) (t : σ.Term Γ a) :
    (t.subst θ).cast hΔ ha = (t.cast hΓ ha).subst (θ.cast hΓ hΔ) := by
  cases hΓ
  cases hΔ
  cases ha
  rfl

/-- Translating a substituted term substitutes the translated images at the same positions. -/
theorem Term.map_subst (h : Hom σ τ f) {Γ Δ : List S} {a : S}
    (θ : σ.Substitution Γ Δ) (t : σ.Term Γ a) :
    (t.subst θ).map h = (t.map h).subst (θ.map h) := by
  induction t using Term.inductionOn generalizing Δ with
  | hvar => simp only [subst_var, map_var, Substitution.map_apply]
  | hnode Γ a op args ih =>
    simp only [subst_node, map_node]
    congr 1
    funext p
    rw [ih (h.arg op p), cast_subst (h.context op p)]
    congr 1
    apply eq_of_heq
    apply (Substitution.cast_heq _ _ _).trans
    apply (Substitution.cast_heq List.map_append List.map_append _).symm.trans
    apply (heq_of_eq (Substitution.map_liftMany _ _ _)).trans
    exact Substitution.liftMany_heq rfl rfl HEq.rfl (h.binders op p)

end IPFunctor.ScopedSignature

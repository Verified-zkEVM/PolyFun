/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.Basic

/-!
# Renaming laws for typed polynomial syntax

This file proves the laws of renaming for the terms and environments defined in
`PolyFun/IPFunctor/Scoped/Basic.lean`.
`Env.rename ρ η` reads the environment `η` through the renaming `ρ`. Renamings and
substitutions are environments, so the same operation composes a renaming with either:
`Env.rename ρ τ` applies `ρ` and then `τ`.

## Main definitions

* `IPFunctor.ScopedSignature.Env.rename`: read an environment through a renaming.
* `IPFunctor.ScopedSignature.Renaming.swapBlocks`: the exchange of two blocks of positions behind
  a nearer one.

## Main statements

* `IPFunctor.ScopedSignature.Env.rename_rename`: reading through two renamings is reading through
  their composite.
* `IPFunctor.ScopedSignature.Env.rename_swapBlocks`: reading through `Renaming.swapBlocks`
  exchanges the two blocks of an environment.
* `IPFunctor.ScopedSignature.Term.rename_id`: renaming a term by the identity does not change it.
* `IPFunctor.ScopedSignature.Term.rename_rename`: successive renamings of a term compose.
-/

public section

universe u v w z

namespace IPFunctor.ScopedSignature

variable {S : Type u} {Γ Δ Θ : List S}

namespace Env

variable {V : S → Type z}

/-- Read an environment through a renaming of its binding positions. -/
@[expose] def rename (ρ : Renaming Γ Δ) (η : Env V Δ) : Env V Γ := fun a x => η a (ρ a x)

@[simp] theorem rename_apply (ρ : Renaming Γ Δ) (η : Env V Δ) {a : S} (x : ScopedVar Γ a) :
    rename ρ η a x = η a (ρ a x) := rfl

@[simp] theorem rename_id (η : Env V Γ) : rename (fun _ x => x) η = η := rfl

/-- Reading through two renamings reads through their composite. -/
theorem rename_rename (ρ : Renaming Γ Δ) (τ : Renaming Δ Θ) (η : Env V Θ) :
    rename ρ (rename τ η) = rename (rename ρ τ) η := rfl

/-- Protecting a fresh variable preserves its value. -/
theorem rename_cons (ρ : Renaming Γ Δ) {a : S} (x : V a) (η : Env V Δ) :
    rename (ρ.lift a) (cons x η) = cons x (rename ρ η) := by
  funext b v
  cases v <;> rfl

/-- The fresh block is unchanged when the ambient environment is renamed. -/
theorem rename_append (ρ : Renaming Γ Δ) {Ξ : List S} (ξ : Env V Ξ) (η : Env V Δ) :
    rename (ρ.liftMany Ξ) (append ξ η) = append ξ (rename ρ η) := by
  induction Ξ with
  | nil => rfl
  | cons a Ξ ih =>
      change rename (Renaming.lift (ρ.liftMany Ξ) a) (cons _ _) = _
      rw [rename_cons, ih]
      rfl

/-! ## Blocks of positions -/

/-- Reading an appended environment at the positions of its first block gives that block. -/
@[simp] theorem rename_appendLeft_append {Ξ : List S} (ξ : Env V Ξ) (η : Env V Γ) :
    rename (fun _ x => x.appendLeft Γ) (append ξ η) = ξ :=
  funext fun _ => funext fun x => append_appendLeft ξ η x

/-- Reading an appended environment past its first block gives the older positions. -/
@[simp] theorem rename_weakenMany_append {Ξ : List S} (ξ : Env V Ξ) (η : Env V Γ) :
    rename (fun _ x => x.weakenMany Ξ) (append ξ η) = η :=
  funext fun _ => funext fun x => append_weakenMany ξ η x

/-- Reading through an appended pair of renamings reads each block through its own. -/
theorem rename_append_renaming {Ξ : List S} (ρ₁ : Renaming Ξ Δ) (ρ₂ : Renaming Γ Δ)
    (η : Env V Δ) : rename (append ρ₁ ρ₂) η = append (rename ρ₁ η) (rename ρ₂ η) := by
  induction Ξ with
  | nil => rfl
  | cons a Ξ ih =>
    funext b x
    cases x with
    | zero => rfl
    | succ x => exact congrFun (congrFun (ih fun _ y => ρ₁ _ y.succ) b) x

/-- Reading through the exchange of two blocks exchanges their values. -/
@[simp] theorem rename_swapBlocks {Ξ Δ₁ Δ₂ : List S} (ξ : Env V Ξ) (η₁ : Env V Δ₁)
    (η₂ : Env V Δ₂) :
    rename (Renaming.swapBlocks Ξ Δ₁ Δ₂) (append (append ξ η₂) η₁) =
      append (append ξ η₁) η₂ := by
  rw [Renaming.swapBlocks, rename_append_renaming, rename_append_renaming,
    rename_weakenMany_append]
  refine congrArg₂ append (congrArg (append · η₁) ?_) ?_ <;> funext a x <;> simp

end Env

namespace Renaming

@[simp] theorem lift_id (b : S) {a : S} (x : ScopedVar (b :: Γ) a) :
    lift (fun _ x => x) b a x = x := by cases x <;> rfl

@[simp] theorem liftMany_id (Ξ : List S) {a : S} (x : ScopedVar (Ξ ++ Γ) a) :
    liftMany (fun _ x => x) Ξ a x = x := by
  induction Ξ with
  | nil => rfl
  | cons b Ξ ih =>
    cases x with
    | zero => rfl
    | succ x => exact congrArg ScopedVar.succ (ih x)

/-- Weakening and then lifting a renaming is renaming and then weakening. -/
theorem rename_succ_lift (ρ : Renaming Γ Δ) (b : S) :
    Env.rename (fun _ => ScopedVar.succ) (lift ρ b) = Env.rename ρ fun _ => ScopedVar.succ :=
  rfl

theorem lift_comp (ρ : Renaming Γ Δ) (τ : Renaming Δ Θ) (b : S)
    {a : S} (x : ScopedVar (b :: Γ) a) :
    lift (Env.rename ρ τ) b a x = lift τ b a (lift ρ b a x) := by cases x <;> rfl

theorem liftMany_comp (ρ : Renaming Γ Δ) (τ : Renaming Δ Θ) (Ξ : List S)
    {a : S} (x : ScopedVar (Ξ ++ Γ) a) :
    liftMany (Env.rename ρ τ) Ξ a x = liftMany τ Ξ a (liftMany ρ Ξ a x) := by
  induction Ξ with
  | nil => rfl
  | cons b Ξ ih =>
    cases x with
    | zero => rfl
    | succ x => exact congrArg ScopedVar.succ (ih x)

end Renaming

namespace Term

variable {σ : ScopedSignature.{u, v, w} S}

/-- Renaming by the identity does not change syntax. -/
@[simp] theorem rename_id {Γ : List S} {a : S} (t : σ.Term Γ a) :
    t.rename (fun _ x => x) = t := by
  induction t using Term.inductionOn with
  | hvar Γ a x => rfl
  | hnode Γ a op args ih =>
    rw [rename_node]
    congr 1
    funext p
    have h : (Renaming.liftMany (fun _ x => x) (σ.binders op p) :
        Renaming (σ.binders op p ++ Γ) _) = fun _ x => x := by
      funext a x
      exact Renaming.liftMany_id _ x
    rw [h]
    exact ih p

/-- Successive renamings compose, including under arbitrary binder lists. -/
theorem rename_rename {Γ Δ Θ : List S} {a : S} (t : σ.Term Γ a)
    (ρ : Renaming Γ Δ) (τ : Renaming Δ Θ) :
    (t.rename ρ).rename τ = t.rename (Env.rename ρ τ) := by
  induction t using Term.inductionOn generalizing Δ Θ with
  | hvar Γ a x => rfl
  | hnode Γ a op args ih =>
    simp only [rename_node]
    congr 1
    funext p
    rw [ih p]
    congr 1
    funext a x
    exact (Renaming.liftMany_comp ρ τ _ x).symm

end Term
end IPFunctor.ScopedSignature

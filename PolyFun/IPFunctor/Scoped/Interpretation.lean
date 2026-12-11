/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.Substitution

/-!
# Interpretations of binding signatures

An interpretation `Interpretation σ V` of a binding signature in a family of value types `V` is
an algebra for its constructors. An argument meaning is a function of its newly bound variables.
Constructor interpretations receive these functions without evaluating their bodies.
`Term.denote alg t ρ` folds a term `t` into its meaning in the environment `ρ` of values for its
free variables. Renaming and substitution have uniform semantic laws for every such algebra.
Renaming reads the environment through the renaming (`Term.denote_rename`). A substituted term
means the original term in the environment of the meanings of the substitution images
(`Term.denote_subst`).

## Main definitions

* `IPFunctor.ScopedSignature.Interpretation`: an algebra that receives each argument as a
  function of its bound variables.
* `IPFunctor.ScopedSignature.Term.denote`: the meaning of a term in an environment.
* `IPFunctor.ScopedSignature.Term.substitutionEnv`: the environment of the meanings of the images
  of a substitution.

## Main statements

* `IPFunctor.ScopedSignature.Term.denote_rename`: renaming a term reads its environment through
  the renaming.
* `IPFunctor.ScopedSignature.Term.denote_rename_swapBlocks`: a term renamed by the exchange of two
  blocks means, in the exchanged environment, what the original means.
* `IPFunctor.ScopedSignature.Term.denote_subst`: a term substituted by `θ` means the original term
  in the environment of the meanings of the images of `θ`.
* `IPFunctor.ScopedSignature.Term.denote_substOne`: substituting for the innermost variable
  extends the environment with the meaning of the substituted term.
* `IPFunctor.ScopedSignature.Term.denote_weakenMany`: a term weakened below a block of fresh
  variables ignores their values.
-/

public section

universe u v w z

namespace IPFunctor.ScopedSignature

variable {S : Type u} {V : S → Type z} {Γ Δ : List S}

/-- An algebra receiving each argument as a function of its bound variables. -/
abbrev Interpretation (σ : ScopedSignature.{u, v, w} S) (V : S → Type z) :=
  ∀ {a} (op : σ.Op a), ((p : σ.Arg op) → Env V (σ.binders op p) → V (σ.sort op p)) → V a

namespace Term

variable {σ : ScopedSignature.{u, v, w} S}

/-- Fold a typed term into an environment-indexed meaning. -/
@[expose] def denote (alg : Interpretation σ V) {a : S} (t : σ.Term Γ a)
    (ρ : Env V Γ) : V a :=
  t.fold (D := fun j : Judgment S => Env V j.1 → V j.2)
    (fun _ x ρ => ρ _ x)
    (fun _ op next ρ => alg op (fun p η => next p (Env.append η ρ))) ρ

@[simp] theorem denote_var (alg : Interpretation σ V) {a : S}
    (x : ScopedVar Γ a) (ρ : Env V Γ) : (var (σ := σ) x).denote alg ρ = ρ a x := rfl

@[simp] theorem denote_node (alg : Interpretation σ V) {a : S} (op : σ.Op a)
    (args : (p : σ.Arg op) → σ.Term (σ.binders op p ++ Γ) (σ.sort op p))
    (ρ : Env V Γ) :
    (node op args).denote alg ρ = alg op (fun p η => (args p).denote alg (Env.append η ρ)) :=
  rfl

/-- Renaming syntax reads its semantic environment through the renaming. -/
theorem denote_rename (alg : Interpretation σ V) {a : S} (t : σ.Term Γ a)
    (ρ : Renaming Γ Δ) (η : Env V Δ) :
    (t.rename ρ).denote alg η = t.denote alg (Env.rename ρ η) := by
  induction t using Term.inductionOn generalizing Δ with
  | hvar Γ a x => rfl
  | hnode Γ a op args ih =>
    simp only [rename_node, denote_node]
    congr 1
    funext p ξ
    rw [ih p, Env.rename_append]

/-- A term renamed by the exchange of two blocks, read in an environment whose blocks are
exchanged, means what the original term means. -/
theorem denote_rename_swapBlocks (alg : Interpretation σ V) {Ξ Δ₁ Δ₂ : List S} {a : S}
    (t : σ.Term (Ξ ++ Δ₁ ++ Δ₂) a) (ξ : Env V Ξ) (η₁ : Env V Δ₁) (η₂ : Env V Δ₂) :
    (t.rename (Renaming.swapBlocks Ξ Δ₁ Δ₂)).denote alg (Env.append (Env.append ξ η₂) η₁) =
      t.denote alg (Env.append (Env.append ξ η₁) η₂) := by
  rw [denote_rename, Env.rename_swapBlocks]

/-- Interpret every substitution image in the same environment. -/
@[expose] def substitutionEnv (alg : Interpretation σ V) (θ : σ.Substitution Γ Δ)
    (η : Env V Δ) : Env V Γ := fun a x => (θ a x).denote alg η

theorem substitutionEnv_liftMany (alg : Interpretation σ V) (θ : σ.Substitution Γ Δ)
    (Ξ : List S) (ξ : Env V Ξ) (η : Env V Δ) :
    substitutionEnv alg (Substitution.liftMany θ Ξ) (Env.append ξ η) =
      Env.append ξ (substitutionEnv alg θ η) := by
  induction Ξ with
  | nil => rfl
  | cons b Ξ ih =>
    funext a x
    cases x with
    | zero => rfl
    | succ x =>
      change ((Substitution.liftMany θ Ξ a x).rename fun _ => ScopedVar.succ).denote alg _ = _
      rw [denote_rename]
      exact congrFun (congrFun (ih (fun b x => ξ b (.succ x))) a) x

/-- Substitution composes meanings; each language supplies only its constructor algebra. -/
theorem denote_subst (alg : Interpretation σ V) {a : S} (t : σ.Term Γ a)
    (θ : σ.Substitution Γ Δ) (η : Env V Δ) :
    (t.subst θ).denote alg η = t.denote alg (substitutionEnv alg θ η) := by
  induction t using Term.inductionOn generalizing Δ with
  | hvar Γ a x => rfl
  | hnode Γ a op args ih =>
    simp only [subst_node, denote_node]
    congr 1
    funext p ξ
    rw [ih p, substitutionEnv_liftMany]

/-- Entering a binder extends the semantic environment with the argument's meaning. -/
theorem denote_substOne (alg : Interpretation σ V) {a b : S}
    (body : σ.Term (a :: Γ) b) (value : σ.Term Γ a) (η : Env V Γ) :
    (body.substOne value).denote alg η =
      body.denote alg (Env.cons (value.denote alg η) η) := by
  rw [substOne, denote_subst]
  congr 1
  funext a x
  cases x <;> rfl

/-- A term weakened below a block of fresh variables ignores their values. -/
theorem denote_weakenMany (alg : Interpretation σ V) {a : S} (t : σ.Term Γ a) {Ξ : List S}
    (ξ : Env V Ξ) (η : Env V Γ) :
    (t.subst (Substitution.weakenMany Ξ)).denote alg (Env.append ξ η) = t.denote alg η := by
  rw [denote_subst]
  congr 1
  funext b x
  exact Env.append_weakenMany ξ η x

end Term

end IPFunctor.ScopedSignature

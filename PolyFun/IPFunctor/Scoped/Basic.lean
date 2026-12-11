/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Free.Fold

/-!
# Typed binding signatures and polynomial syntax

A binding signature `σ : ScopedSignature S` lists the constructors of a typed language with
variable binding, over a type `S` of sorts. A constructor specifies a result sort and, for each
argument, the sorts it binds and the argument's result sort. A term `σ.Term Γ a` is a term of
sort `a` in the context `Γ : List S`, whose variables are typed de Bruijn indices (`ScopedVar`).
Its trees use `IFreeM`: variables are leaves, and constructor children carry their extended
typing judgments.

An environment `Env V Γ` assigns a value to each binding position of `Γ`. Renamings
and substitutions are the environments whose values are variables and terms. They
lift under each argument's binders. `Term.rename` and `Term.subst` are folds of the tree that
lift the renaming or the substitution under the binders of each argument, which makes them
capture-avoiding. Their laws are in `PolyFun/IPFunctor/Scoped/Renaming.lean` and
`PolyFun/IPFunctor/Scoped/Substitution.lean`. A context has finitely many positions, so a
decidable property of every variable, or of every entry of an environment, is decidable.

## Main definitions

* `IPFunctor.ScopedVar`: typed de Bruijn variables of a context of sorts.
* `IPFunctor.ScopedSignature`: constructors with the binders and result sort of each argument.
* `IPFunctor.ScopedSignature.polynomial`: the indexed polynomial whose free trees are the terms.
* `IPFunctor.ScopedSignature.Term`: typed terms, built by `IPFunctor.ScopedSignature.Term.var`
  and `IPFunctor.ScopedSignature.Term.node`.
* `IPFunctor.ScopedSignature.Env`: environments, extended by
  `IPFunctor.ScopedSignature.Env.cons` and `IPFunctor.ScopedSignature.Env.append`.
* `IPFunctor.ScopedSignature.Renaming` and `IPFunctor.ScopedSignature.Substitution`: the
  environments of variables and of terms.
* `IPFunctor.ScopedSignature.Term.rename` and `IPFunctor.ScopedSignature.Term.subst`:
  capture-avoiding renaming and simultaneous substitution.

## Main statements

* `IPFunctor.ScopedSignature.Term.inductionOn`: structural induction on terms, with the extended
  context of each child explicit.
* `IPFunctor.ScopedVar.decidableForall`: a decidable property of every variable of a context is
  decidable.
-/

public section

universe u v w z

namespace IPFunctor

/-- A typed de Bruijn variable in a list of sorts. -/
inductive ScopedVar {S : Type u} : List S → S → Type u where
  | zero {Γ : List S} {a : S} : ScopedVar (a :: Γ) a
  | succ {Γ : List S} {a b : S} : ScopedVar Γ a → ScopedVar (b :: Γ) a

/-- The numerical de Bruijn index; sorts and scope membership remain in the type. -/
@[expose] def ScopedVar.index {S : Type u} {Γ : List S} {a : S} : ScopedVar Γ a → Nat
  | .zero => 0
  | .succ x => x.index + 1

/-- Change the sorts of all variables while retaining their binding positions. -/
@[expose] def ScopedVar.map {S : Type u} {T : Type v} (f : S → T) :
    {Γ : List S} → {a : S} → ScopedVar Γ a → ScopedVar (Γ.map f) (f a)
  | _, _, .zero => .zero
  | _, _, .succ x => .succ (x.map f)

@[simp] theorem ScopedVar.index_map {S : Type u} {T : Type v} (f : S → T)
    {Γ : List S} {a : S} (x : ScopedVar Γ a) : (x.map f).index = x.index := by
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg (· + 1) ih

/-- A variable's numerical position determines its sort and typed occurrence. -/
theorem ScopedVar.sigma_eq_of_index_eq {S : Type u} {Γ : List S} {a b : S}
    (x : ScopedVar Γ a) (y : ScopedVar Γ b) (h : x.index = y.index) :
    (⟨a, x⟩ : (s : S) × ScopedVar Γ s) = ⟨b, y⟩ := by
  induction x generalizing b with
  | zero =>
    cases y with
    | zero => rfl
    | succ y => simp only [index] at h; omega
  | succ x ih =>
    cases y with
    | zero => simp only [index] at h; omega
    | succ y =>
      have he := ih y (Nat.add_right_cancel h)
      cases he
      rfl

/-- Move a variable past a block of fresh bindings. -/
@[expose] def ScopedVar.weakenMany {S : Type u} {Γ : List S} {a : S} :
    (Ξ : List S) → ScopedVar Γ a → ScopedVar (Ξ ++ Γ) a
  | [], x => x
  | _ :: Ξ, x => .succ (weakenMany Ξ x)

@[simp] theorem ScopedVar.index_weakenMany {S : Type u} {Γ : List S} {a : S} (Ξ : List S)
    (x : ScopedVar Γ a) : (x.weakenMany Ξ).index = x.index + Ξ.length := by
  induction Ξ with
  | nil => rfl
  | cons b Ξ ih =>
    change (x.weakenMany Ξ).index + 1 = _
    rw [ih, List.length_cons, Nat.add_assoc]

/-- Keep a variable of a block at its position in front of an ambient context. This is the
counterpart of `weakenMany`, as `List.mem_append_left` is of `List.mem_append_right`. -/
@[expose] def ScopedVar.appendLeft {S : Type u} (Γ : List S) :
    {Ξ : List S} → {a : S} → ScopedVar Ξ a → ScopedVar (Ξ ++ Γ) a
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ x => .succ (appendLeft Γ x)

@[simp] theorem ScopedVar.index_appendLeft {S : Type u} (Γ : List S) {Ξ : List S} {a : S}
    (x : ScopedVar Ξ a) : (x.appendLeft Γ).index = x.index := by
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg (· + 1) ih

/-- A variable's sort occurs in its context. -/
theorem ScopedVar.mem {S : Type u} : {Γ : List S} → {a : S} → ScopedVar Γ a → a ∈ Γ
  | _, _, .zero => List.mem_cons_self
  | _, _, .succ x => List.mem_cons_of_mem _ x.mem

private theorem ScopedVar.nonempty_of_mem {S : Type u} {a : S} :
    {Γ : List S} → a ∈ Γ → Nonempty (ScopedVar Γ a)
  | _, .head _ => ⟨.zero⟩
  | _, .tail _ h => (nonempty_of_mem h).map .succ

/-- A context has a variable of a sort exactly when the sort occurs in it. -/
theorem nonempty_scopedVar_iff {S : Type u} {Γ : List S} {a : S} :
    Nonempty (ScopedVar Γ a) ↔ a ∈ Γ :=
  ⟨fun ⟨x⟩ => x.mem, ScopedVar.nonempty_of_mem⟩

/-- A property of every variable of a context is decidable when it is decidable at each
variable: the positions are checked from the nearest outwards. A property of every entry of an
environment `η`, `∀ a x, q a (η a x)`, is the case `p a x := q a (η a x)`. -/
instance ScopedVar.decidableForall {S : Type u} :
    {Γ : List S} → {p : ∀ a, ScopedVar Γ a → Prop} → [∀ a x, Decidable (p a x)] →
      Decidable (∀ a x, p a x)
  | [], _, _ => isTrue fun _ x => nomatch x
  | _ :: _, p, _ =>
    haveI := decidableForall (p := fun a x => p a (.succ x))
    decidable_of_iff (p _ .zero ∧ ∀ a x, p a (.succ x))
      ⟨fun h a x => by
        cases x with
        | zero => exact h.1
        | succ x => exact h.2 a x,
        fun h => ⟨h _ .zero, fun a x => h a x.succ⟩⟩

/-- Constructor shapes with explicit binding information for every argument. -/
structure ScopedSignature (S : Type u) where
  /-- Constructors producing the given sort. -/
  Op : S → Type v
  /-- Argument positions of a constructor. -/
  Arg : {a : S} → Op a → Type w
  /-- Variables bound in the selected argument, nearest first. -/
  binders : {a : S} → (op : Op a) → Arg op → List S
  /-- Result sort of the selected argument. -/
  sort : {a : S} → (op : Op a) → Arg op → S

namespace ScopedSignature

variable {S : Type u}

/-- Scope and result sort, indexing the polynomial syntax. -/
abbrev Judgment (S : Type u) := List S × S

/-- The indexed polynomial associated with a binding signature. -/
@[expose, reducible] def polynomial (σ : ScopedSignature.{u, v, w} S) :
    Endo (Judgment S) where
  A j := σ.Op j.2
  B _ op := σ.Arg op
  src j op p := (σ.binders op p ++ j.1, σ.sort op p)

/-- Typed syntax, with variables at the leaves of the indexed free tree. -/
abbrev Term (σ : ScopedSignature.{u, v, w} S) (Γ : List S) (a : S) :=
  IFreeM σ.polynomial (fun j => ScopedVar j.1 j.2) (Γ, a)

/-! ## Environments -/

/-- A value for every binding position of a typed context. The sort is an explicit
argument, so an environment is an ordinary dependent function: Mathlib's pointwise
order, bottom and continuity results apply to it unchanged. -/
abbrev Env (V : S → Type z) (Γ : List S) := ∀ a, ScopedVar Γ a → V a

namespace Env

variable {V : S → Type z} {Γ : List S}

/-- The unique environment of an empty context. -/
@[expose] def empty : Env V [] := fun _ x => nomatch x

/-- Every environment of the empty context is `empty`. -/
theorem eq_empty (η : Env V []) : η = empty := by
  funext a x
  nomatch x

/-- Add a value at the nearest binding position. -/
@[expose] def cons {a : S} (x : V a) (η : Env V Γ) : Env V (a :: Γ)
  | _, .zero => x
  | _, .succ v => η _ v

@[simp] theorem cons_zero {a : S} (x : V a) (η : Env V Γ) : cons x η a .zero = x := rfl

@[simp] theorem cons_succ {a b : S} (x : V a) (η : Env V Γ) (v : ScopedVar Γ b) :
    cons x η b (.succ v) = η b v := rfl

/-- An environment of a non-empty context is its nearest value followed by the others. -/
theorem cons_eta {a : S} (η : Env V (a :: Γ)) : cons (η a .zero) (fun b x => η b x.succ) = η := by
  funext b x
  cases x <;> rfl

/-- The environment of a context with one variable. -/
@[expose] def single {a : S} (x : V a) : Env V [a] := cons x empty

@[simp] theorem single_eq_cons {a : S} (x : V a) : single x = cons x empty := rfl

/-- Extend an environment with a whole block of bindings, nearest first. -/
@[expose] def append : {Ξ : List S} → Env V Ξ → Env V Γ → Env V (Ξ ++ Γ)
  | [], _, η => η
  | _ :: _, ξ, η => cons (ξ _ .zero) (append (fun b v => ξ b (.succ v)) η)

/-- A block of fresh bindings does not hide the older positions. -/
@[simp] theorem append_weakenMany {Ξ : List S} (ξ : Env V Ξ) (η : Env V Γ) {a : S}
    (x : ScopedVar Γ a) : append ξ η a (x.weakenMany Ξ) = η a x := by
  induction Ξ with
  | nil => rfl
  | cons b Ξ ih => exact ih (fun c y => ξ c (.succ y))

/-- The positions of a fresh block keep their values. -/
@[simp] theorem append_appendLeft : {Ξ : List S} → (ξ : Env V Ξ) → (η : Env V Γ) → {a : S} →
    (x : ScopedVar Ξ a) → append ξ η a (x.appendLeft Γ) = ξ a x
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, ξ, η, _, .succ x => append_appendLeft (fun _ y => ξ _ y.succ) η x

/-- A property holds at every position of an appended environment exactly when it holds at
every position of each block. -/
theorem forall_append {p : ∀ a, V a → Prop} {Ξ : List S} {ξ : Env V Ξ} {η : Env V Γ} :
    (∀ a x, p a (append ξ η a x)) ↔ (∀ a x, p a (ξ a x)) ∧ ∀ a x, p a (η a x) := by
  constructor
  · intro h
    exact ⟨fun a x => by simpa only [append_appendLeft] using h a (x.appendLeft Γ),
      fun a x => by simpa only [append_weakenMany] using h a (x.weakenMany Ξ)⟩
  · rintro ⟨hξ, hη⟩
    induction Ξ with
    | nil => exact hη
    | cons b Ξ ih =>
      rintro a (_ | x)
      · exact hξ _ .zero
      · exact ih (fun c y => hξ c y.succ) a x

/-- Assemble an environment from its values listed by position. -/
@[expose] def ofFin : {Ξ : List S} → ((i : Fin Ξ.length) → V Ξ[i]) → Env V Ξ
  | _ :: _, f, _, .zero => f 0
  | _ :: _, f, _, .succ x => ofFin (fun i => f i.succ) _ x

/-- Assembly separates the nearest position from the remaining positions. -/
theorem ofFin_cons {a : S} (xs : (i : Fin (a :: Γ).length) → V (a :: Γ)[i]) :
    ofFin xs = cons (xs 0) (ofFin (fun i => xs i.succ)) := by
  funext b x
  cases x <;> rfl

end Env

/-- A sort-preserving map between variable contexts: an environment of variables. -/
abbrev Renaming (Γ Δ : List S) := Env (ScopedVar Δ) Γ

namespace Renaming

/-- Lift a renaming past one freshly bound variable. -/
@[expose] def lift {Γ Δ : List S} (ρ : Renaming Γ Δ) (a : S) :
    Renaming (a :: Γ) (a :: Δ)
  | _, .zero => .zero
  | _, .succ x => .succ (ρ _ x)

/-- Lift a renaming under a list of binders. -/
@[expose] def liftMany {Γ Δ : List S} (ρ : Renaming Γ Δ) :
    (Ξ : List S) → Renaming (Ξ ++ Γ) (Ξ ++ Δ)
  | [] => ρ
  | a :: Ξ => lift (liftMany ρ Ξ) a

@[simp] theorem liftMany_nil {Γ Δ : List S} (ρ : Renaming Γ Δ)
    {a : S} (x : ScopedVar Γ a) : ρ.liftMany [] a x = ρ a x := rfl

@[simp] theorem liftMany_cons {Γ Δ : List S} (ρ : Renaming Γ Δ)
    (b : S) (Ξ : List S) {a : S} (x : ScopedVar (b :: Ξ ++ Γ) a) :
    ρ.liftMany (b :: Ξ) a x = lift (liftMany ρ Ξ) b a x := rfl

/-- Exchange two adjacent blocks `Δ₁` and `Δ₂` of positions behind a block `Ξ` of nearer ones,
which keep their places. With `Ξ = []` it exchanges the two blocks of a context, and with
singleton blocks it exchanges the two outermost positions. -/
@[expose] def swapBlocks (Ξ Δ₁ Δ₂ : List S) : Renaming (Ξ ++ Δ₁ ++ Δ₂) (Ξ ++ Δ₂ ++ Δ₁) :=
  Env.append
    (Env.append (fun _ x => (x.appendLeft Δ₂).appendLeft Δ₁) fun _ x => x.weakenMany (Ξ ++ Δ₂))
    fun _ x => (x.weakenMany Ξ).appendLeft Δ₁

end Renaming

namespace Term

variable {σ : ScopedSignature.{u, v, w} S} {Γ Δ Θ : List S} {a : S}

/-- A variable occurrence. -/
@[expose, match_pattern] def var (x : ScopedVar Γ a) : σ.Term Γ a := .pure x

/-- A constructor with typed arguments in their extended contexts. -/
@[expose, match_pattern] def node (op : σ.Op a)
    (args : (p : σ.Arg op) → σ.Term (σ.binders op p ++ Γ) (σ.sort op p)) :
    σ.Term Γ a := .liftBind op args

/-- Structural induction with each child's extended context explicit. -/
@[elab_as_elim] protected theorem inductionOn
    {C : ∀ (Γ : List S) (a : S), σ.Term Γ a → Prop}
    (hvar : ∀ Γ a (x : ScopedVar Γ a), C Γ a (var x))
    (hnode : ∀ Γ a (op : σ.Op a)
      (args : (p : σ.Arg op) → σ.Term (σ.binders op p ++ Γ) (σ.sort op p)),
      (∀ p, C _ _ (args p)) → C Γ a (node op args))
    (t : σ.Term Γ a) : C Γ a t :=
  IFreeM.inductionOn (C := fun j t => C j.1 j.2 t)
    (fun j => hvar j.1 j.2) (fun j => hnode j.1 j.2) t

/-- Capture-avoiding renaming, lifting the variable map under each child scope. -/
@[expose] def rename {Γ Δ : List S} {a : S}
    (ρ : Renaming Γ Δ) (t : σ.Term Γ a) : σ.Term Δ a :=
  t.fold (D := fun j => ∀ {Δ}, Renaming j.1 Δ → σ.Term Δ j.2)
    (fun _ x {_} ρ => .pure (ρ _ x))
    (fun _ op next {_} ρ => .liftBind op
      (fun p => next p (Renaming.liftMany ρ (σ.binders op p)))) ρ

@[simp] theorem rename_var (ρ : Renaming Γ Δ) (x : ScopedVar Γ a) :
    (var (σ := σ) x).rename ρ = var (ρ a x) := rfl

@[simp] theorem rename_node (ρ : Renaming Γ Δ) (op : σ.Op a)
    (args : (p : σ.Arg op) → σ.Term (σ.binders op p ++ Γ) (σ.sort op p)) :
    (node op args).rename ρ = node op
      (fun p => (args p).rename (ρ.liftMany (σ.binders op p))) := rfl

/-- Embed a term below one fresh binder. -/
@[expose] def weaken (t : σ.Term Γ a) (b : S) : σ.Term (b :: Γ) a :=
  t.rename fun _ => ScopedVar.succ

end Term

/-- A simultaneous substitution, preserving each variable's sort: an environment of terms. -/
abbrev Substitution (σ : ScopedSignature.{u, v, w} S) (Γ Δ : List S) :=
  Env (σ.Term Δ) Γ

namespace Substitution

variable {σ : ScopedSignature.{u, v, w} S} {Γ Δ : List S}

/-- Extend a substitution with a fresh variable, weakening all older images. -/
@[expose] def lift (θ : σ.Substitution Γ Δ) (a : S) :
    σ.Substitution (a :: Γ) (a :: Δ)
  | _, .zero => .pure .zero
  | _, .succ x => (θ _ x).weaken a

/-- Lift a substitution through all binders of one constructor argument. -/
@[expose] def liftMany (θ : σ.Substitution Γ Δ) :
    (Ξ : List S) → σ.Substitution (Ξ ++ Γ) (Ξ ++ Δ)
  | [] => θ
  | a :: Ξ => lift (liftMany θ Ξ) a

end Substitution

namespace Term

variable {σ : ScopedSignature.{u, v, w} S} {Γ Δ : List S} {a : S}

/-- Capture-avoiding simultaneous substitution. -/
@[expose] def subst {Γ Δ : List S} {a : S}
    (θ : σ.Substitution Γ Δ) (t : σ.Term Γ a) : σ.Term Δ a :=
  t.fold (D := fun j => ∀ {Δ}, σ.Substitution j.1 Δ → σ.Term Δ j.2)
    (fun _ x {_} θ => θ _ x)
    (fun _ op next {_} θ => .liftBind op
      (fun p => next p (Substitution.liftMany θ (σ.binders op p)))) θ

@[simp] theorem subst_var (θ : σ.Substitution Γ Δ) (x : ScopedVar Γ a) :
    (var (σ := σ) x).subst θ = θ a x := rfl

@[simp] theorem subst_node (θ : σ.Substitution Γ Δ) (op : σ.Op a)
    (args : (p : σ.Arg op) → σ.Term (σ.binders op p ++ Γ) (σ.sort op p)) :
    (node op args).subst θ = node op
      (fun p => (args p).subst (θ.liftMany (σ.binders op p))) := rfl

end Term
end ScopedSignature
end IPFunctor

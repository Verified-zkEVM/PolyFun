/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Tutorials.ScopedFamily
import PolyFun.IPFunctor.Scoped.FamilyMapSubstitution
import PolyFun.IPFunctor.Scoped.FamilyMapCongr

/-! # Ordinary-import checks for context-changing binding families -/

open IPFunctor

/-! The identity traversal, identity family maps and casts of renamings, terms and substitutions
simplify by `simp` through ordinary imports. These checks fail if one of those simp lemmas loses
its attribute or stops matching. -/

example {I : Type} {P : Endo I} {X : I → Type} {i j : I}
    (s : PLift (i = j)) (t : IFreeM P X i) :
    t.traverse (Traversal.identity P) (fun s x => .pure (s.down ▸ x)) s = s.down ▸ t := by
  simp

example {S : Type} {Γ Δ : List S} (hΓ : Γ = Γ) (hΔ : Δ = Δ)
    (ρ : ScopedSignature.Renaming Γ Δ) :
    ScopedSignature.Renaming.cast hΓ hΔ ρ = ρ := by
  simp

example {S : Type} {Γ Γ' Δ Δ' : List S} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (ρ : ScopedSignature.Renaming Γ Δ) :
    HEq (ScopedSignature.Renaming.cast hΓ hΔ ρ) ρ := by
  simp

example {W : Type} {S : W → Type} {σ : ScopedFamily W S}
    {w z : W} (e : PLift (w = z)) {Γ : List (S w)} {a : S w} (t : σ.Term w Γ a) :
    HEq (t.map (ScopedFamily.Hom.identity σ) e) t := by
  simp

example {W : Type} {S : W → Type} {σ : ScopedFamily W S}
    {w : W} (e : PLift (w = w)) {Γ : List (S w)} {a : S w} (t : σ.Term w Γ a)
    (hΓ : Γ.map id = Γ) (ha : a = a) :
    (t.map (ScopedFamily.Hom.identity σ) e).cast hΓ ha = t := by
  simp

example {W : Type} {S : W → Type} {σ : ScopedFamily W S} {w : W}
    {Γ Δ : List (S w)} {a b : S w} (hΓ : Γ = Δ) (ha : a = b) (t : σ.Term w Γ a) :
    HEq (t.cast hΓ ha) t := by simp

example {W : Type} {S : W → Type} {σ : ScopedFamily W S} {w : W}
    {Γ Δ Γ' Δ' : List (S w)} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (θ : σ.Substitution Γ Δ) :
    HEq (θ.cast hΓ hΔ) θ := by simp

/-- An application keeps its parameter context, so its children take terms in the ambient
context itself, with no cast. -/
example {n : Nat} {Γ : List (Examples.ScopedFamily.ValueSort n)}
    {a b : Examples.ScopedFamily.Ty n}
    (f : Examples.ScopedFamily.Term n Γ (.mono (.arrow a b)))
    (x : Examples.ScopedFamily.Term n Γ (.mono a)) :
    Examples.ScopedFamily.Term n Γ (.mono b) :=
  IPFunctor.ScopedFamily.Term.node (.app a b) (Fin.cases f fun _ => x)

/-- A kept child reads the ambient environment unchanged. -/
example {W : Type} {S : W → Type} {w : W} {V : S w → Type} {Γ : List (S w)}
    (η : ScopedSignature.Env V Γ) :
    (ScopedFamily.Ambient.keep : ScopedFamily.Ambient S w w).env η = η := rfl

/-- Positional lookup in a mapped child context retrieves the original value. -/
example {W : Type} {S : W → Type} {w w' : W} (c : ScopedFamily.Ambient S w w')
    {V : S w' → Type} {Γ : List (S w)} (η : ScopedSignature.Env (fun a => V (c.sort a)) Γ)
    {a : S w} (x : ScopedVar Γ a) : c.env η (c.sort a) (c.var x) = η a x := by
  simp

/-- Every child of a constant family keeps its context, so the two polynomials have the same
child judgments definitionally. -/
example {S : Type} (σ : ScopedSignature S) (j : ScopedSignature.Judgment S) (o : σ.Op j.2)
    (p : σ.Arg o) :
    σ.asFamily.polynomial.src ⟨(), j⟩ o p = ⟨(), σ.polynomial.src j o p⟩ := rfl

/-- Moving a variable into the constant family and back computes definitionally through an
ordinary import. Fails if `toFamily` or `fromFamily` loses `@[expose]` or stops reducing on
variables. -/
example {S : Type} {σ : ScopedSignature S} {Γ : List S} {a : S} (x : ScopedVar Γ a) :
    (ScopedSignature.Term.var (σ := σ) x).toFamily = ScopedFamily.Term.var x ∧
      ScopedSignature.Term.fromFamily (σ := σ) (ScopedFamily.Term.var x) =
        ScopedSignature.Term.var x :=
  ⟨rfl, rfl⟩

universe uScope uSort uOp uArg

/-- Related traversals retain arbitrary endpoint equality witnesses at independent universes. -/
example {W : Type uScope} {S : W → Type uSort}
    {σ : ScopedFamily.{uScope, uSort, uOp, uArg} W S}
    {a b c : W} (μ : PLift (a = b)) (ν : PLift (a = c))
    {Γ : List (S a)} {s : S a} (t : σ.Term a Γ s) :
    HEq (t.map (ScopedFamily.Hom.identity σ) μ)
      (t.map (ScopedFamily.Hom.identity σ) ν) := by
  apply ScopedFamily.Term.map_congr (ScopedFamily.Hom.identity σ)
    (ScopedFamily.Hom.identity σ) (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial t
  · intro a b c μ ν _
    exact μ.down.symm.trans ν.down
  · intro a b c μ ν _
    cases μ.down
    cases ν.down
    rfl
  · intro a b c μ ν _ s op
    cases μ.down
    cases ν.down
    rfl
  · intro a b c μ ν _ s op p q he
    cases μ.down
    cases ν.down
    exact eq_of_heq he
  · intros
    trivial

/-! ## Value substitution below both binder kinds

The source context is `f : α → α, y : α`, with `α` as `.param 0`. Below a type binder, `α` is
`.param 1`. Every local value below the inner lambda of `lifted` has type `.param 1`, so the exact
equalities, not the typing, check its binding positions. Elaborator reduction of nested parameter
maps is expensive, so the checks evaluate one stage at a time on normal forms.
-/

namespace PolyFunTest.ModuleAPI.ScopedFamily

open Examples.ScopedFamily

@[expose] public section

/-- `Λβ. λ (x : α). f`, which uses `f` below a type binder and a value binder. -/
def source : Term 1 [.mono (.arrow (.param 0) (.param 0)), .mono (.param 0)]
    (.poly (.arrow (.param 1) (.arrow (.param 1) (.param 1)))) :=
  .liftBind (.typeAbs (.arrow (.param 1) (.arrow (.param 1) (.param 1)))) (fun _ =>
    .liftBind (.lam (.param 1) (.arrow (.param 1) (.param 1))) (fun _ => .pure (.succ .zero)))

/-- The non-variable value `λ (_ : α). y`, with a lambda at `.param 0`. -/
def value : Term 1 [.mono (.param 0)] (.mono (.arrow (.param 0) (.param 0))) :=
  .liftBind (.lam (.param 0) (.param 0)) (fun _ => .pure (.succ .zero))

/-- `value` below the type binder: its lambda is at `.param 1`. -/
def shifted : Term 2 [.mono (.param 1)] (.mono (.arrow (.param 1) (.param 1))) :=
  .liftBind (.lam (.param 1) (.param 1)) (fun _ => .pure (.succ .zero))

/-- `shifted` below the value binder: `y` is one binding position farther away. -/
def lifted : Term 2 [.mono (.param 1), .mono (.param 1)] (.mono (.arrow (.param 1) (.param 1))) :=
  .liftBind (.lam (.param 1) (.param 1)) (fun _ => .pure (.succ (.succ .zero)))

/-- The exact result `Λβ. λ (x : α). λ (_ : α). y` of substituting `value` for `f`. -/
def expected : Term 1 [.mono (.param 0)]
    (.poly (.arrow (.param 1) (.arrow (.param 1) (.param 1)))) :=
  .liftBind (.typeAbs (.arrow (.param 1) (.arrow (.param 1) (.param 1)))) (fun _ =>
    .liftBind (.lam (.param 1) (.arrow (.param 1) (.param 1))) (fun _ => lifted))

/-- Enter the type binder of `source`. -/
def belowType (t : Term 1 [.mono (.param 0)] (.mono (.arrow (.param 0) (.param 0))))
    (p : Fin 1) : Term 2 [.mono (.param 1)] (.mono (.arrow (.param 1) (.param 1))) :=
  reindexAction (.typeAbs (n := 1) (.arrow (.param 1) (.arrow (.param 1) (.param 1)))) p t

/-- Enter the value binder of `source`, which keeps the parameter context. -/
def belowValue (t : Term 2 [.mono (.param 1)] (.mono (.arrow (.param 1) (.param 1))))
    (p : Fin 1) : Term 2 [.mono (.param 1)] (.mono (.arrow (.param 1) (.param 1))) :=
  reindexAction (.lam (n := 2) (.param 1) (.arrow (.param 1) (.param 1))) p t

/-- Reindex an image at both binders of `source` and move it past the bound variable. -/
def image (t : Term 1 [.mono (.param 0)] (.mono (.arrow (.param 0) (.param 0))))
    (p₀ p₁ : Fin 1) :
    Term 2 [.mono (.param 1), .mono (.param 1)] (.mono (.arrow (.param 1) (.param 1))) :=
  (belowValue (belowType t p₀) p₁).rename fun _ => ScopedVar.succ

theorem belowType_value (p : Fin 1) : belowType value p = shifted := rfl

theorem belowValue_shifted (p : Fin 1) : belowValue shifted p = shifted := rfl

theorem rename_shifted :
    shifted.rename (fun _ => ScopedVar.succ (b := ValueSort.mono (.param 1))) = lifted := rfl

theorem image_value (p₀ p₁ : Fin 1) : image value p₀ p₁ = lifted := by
  rw [image, belowType_value, belowValue_shifted, rename_shifted]

/-- Substitution sends `f` to its image below both binders, for every substituted term. -/
theorem substOne_source (t : Term 1 [.mono (.param 0)] (.mono (.arrow (.param 0) (.param 0)))) :
    source.substOne reindexAction t =
      .liftBind (.typeAbs (.arrow (.param 1) (.arrow (.param 1) (.param 1)))) (fun p₀ =>
        .liftBind (.lam (.param 1) (.arrow (.param 1) (.param 1))) (fun p₁ => image t p₀ p₁)) :=
  rfl

/-- Substituting a non-variable term below both binders gives the exact expected term. -/
theorem substOne_source_value : source.substOne reindexAction value = expected := by
  rw [substOne_source]
  simp only [image_value]
  rfl

/-- Substitution leaves the variable bound by the lambda at the nearest position. -/
example :
    ScopedFamily.Term.substOne reindexAction
      (.liftBind (.typeAbs (.arrow (.param 1) (.param 1))) (fun _ =>
        .liftBind (.lam (.param 1) (.param 1)) (fun _ => .pure .zero)) :
          Term 1 [.mono (.arrow (.param 0) (.param 0)), .mono (.param 0)]
            (.poly (.arrow (.param 1) (.param 1)))) value =
      .liftBind (.typeAbs (.arrow (.param 1) (.param 1))) (fun _ =>
        .liftBind (.lam (.param 1) (.param 1)) (fun _ => .pure .zero)) := rfl

end

end PolyFunTest.ModuleAPI.ScopedFamily

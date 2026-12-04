/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import PolyFun.Control.Monad.Relative
public import PolyFun.IPFunctor.Scoped.Substitution

/-!
# Scoped terms form a relative monad

The typed terms of a binding signature form a relative monad over the variables of a context,
in the sense of `CategoryTheory.RelativeMonad`, defined in `PolyFun/Control/Monad/Relative.lean`.
The unit sends a variable to the term `Term.var`, and the extension sends a substitution to
`Term.subst`. The three laws of a relative monad are the identity, variable and composition laws
of substitution. This is the motivating example of Altenkirch, Chapman and Uustalu, with typed de
Bruijn variables `ScopedVar` in place of the finite sets `Fin n` of untyped variables.

Terms are indexed by contexts, not by arbitrary sort-indexed families. A term has a context,
which grows under each binder, and substitution assigns terms to the variables of a context. A
relative monad asks for terms only over the families of variables of contexts.

Contexts form the category `IPFunctor.ScopedContext S`, whose morphisms are renamings, and
`IPFunctor.ScopedContext.vars` sends a context to its family of variables. It is fully faithful,
as the inclusion of finite cardinals in sets is in the untyped example. The functor on contexts
that the relative monad induces sends a renaming to `Term.rename`.

## Main definitions

* `IPFunctor.ScopedContext`: contexts of sorts, with renamings as morphisms.
* `IPFunctor.ScopedContext.vars`: the variables of a context, as a sort-indexed family.
* `IPFunctor.ScopedContext.fullyFaithfulVars`: a morphism of variable families is a renaming.
* `IPFunctor.ScopedContext.renamingEquiv`: renamings are the morphisms of contexts.
* `IPFunctor.ScopedSignature.substEquiv`: substitutions are the morphisms from the variables of
  one context to the terms of another.
* `IPFunctor.ScopedSignature.relativeMonad`: terms as a relative monad over `vars`.

## Main statements

* `IPFunctor.ScopedSignature.relativeMonad_μ_apply`: the extension of a substitution is
  `Term.subst`.
* `IPFunctor.ScopedSignature.relativeMonad_inducedFunctor_map`: the functor that the relative
  monad induces on contexts sends a renaming to `Term.rename`.

## Implementation notes

In Mathlib a morphism of `Type`, or of an induced category, is a one-field structure, so a
renaming or a substitution is not definitionally a morphism. `ScopedContext.renamingEquiv` and
`ScopedSignature.substEquiv` convert between them.

`relativeMonad` is reducible, as an instance is, so its family `T Γ` unfolds to `σ.Term Γ` at
reducible transparency. A morphism `substEquiv θ` then has the type that the extension expects,
and `simp` computes the unit and the extension by reducing the projections, then applying
`substEquiv_apply` and `TypeCat.ofHom_apply`. `vars` is not reducible: `simp` would otherwise
rewrite `vars.obj Γ` inside the types of morphisms, where those lemmas would not match.

A variable `ScopedVar Γ a` lives in the universe of the sorts, and a term `σ.Term Γ a` in the
largest of the universes of the sorts, the constructors and the arguments. `vars` lifts
variables with `uliftFunctor`, so the relative monad needs no relation between these universes.

## References

Altenkirch, Chapman and Uustalu [ACU15]; see `REFERENCES.md`.
-/

public section

universe u v w

open CategoryTheory

namespace IPFunctor

/-- Contexts of sorts, with renamings as morphisms. A morphism `Γ ⟶ Δ` is a morphism of
sort-indexed families from `ScopedVar Γ` to `ScopedVar Δ`, so contexts form the full subcategory
of families on the variable families. -/
abbrev ScopedContext (S : Type u) : Type u :=
  InducedCategory (S → Type u) (ScopedVar (S := S))

namespace ScopedContext

variable {S : Type u} {Γ Δ : ScopedContext S}

/-- Renamings are the morphisms of contexts. -/
@[expose] def renamingEquiv : ScopedSignature.Renaming Γ Δ ≃ (Γ ⟶ Δ) where
  toFun ρ := InducedCategory.homMk fun a => TypeCat.ofHom (ρ a)
  invFun f a x := f.hom a x
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem renamingEquiv_apply_hom (ρ : ScopedSignature.Renaming Γ Δ) (a : S)
    (x : ScopedVar Γ a) : (renamingEquiv ρ).hom a x = ρ a x := rfl

@[simp] theorem renamingEquiv_symm_apply (f : Γ ⟶ Δ) (a : S) (x : ScopedVar Γ a) :
    renamingEquiv.symm f a x = f.hom a x := rfl

/-- The variables of a context, as a sort-indexed family in `Type (max u v)`. A renaming maps
each variable to its image. -/
@[expose] def vars : ScopedContext.{u} S ⥤ (S → Type (max u v)) :=
  inducedFunctor _ ⋙ Functor.pi fun _ => uliftFunctor.{v, u}

/-- `vars` is fully faithful: every morphism between the variable families of two contexts comes
from exactly one renaming. -/
def fullyFaithfulVars : (vars.{u, v} (S := S)).FullyFaithful where
  preimage f := renamingEquiv fun a x => (f a (ULift.up x)).down

end ScopedContext

namespace ScopedSignature

variable {S : Type u} {σ : ScopedSignature.{u, v, w} S} {Γ Δ : ScopedContext S}

/-- Substitutions are the morphisms of sort-indexed families from the variables of one context to
the terms of another. -/
@[expose] def substEquiv :
    σ.Substitution Γ Δ ≃ (ScopedContext.vars.{u, max v w}.obj Γ ⟶ fun a => σ.Term Δ a) where
  toFun θ a := TypeCat.ofHom fun x => θ a x.down
  invFun f a x := f a (ULift.up x)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem substEquiv_apply (θ : σ.Substitution Γ Δ) (a : S)
    (x : ULift.{max v w} (ScopedVar Γ a)) : substEquiv θ a x = θ a x.down := rfl

@[simp] theorem substEquiv_symm_apply
    (f : ScopedContext.vars.{u, max v w}.obj Γ ⟶ fun a => σ.Term Δ a) (a : S)
    (x : ScopedVar Γ a) : substEquiv.symm f a x = f a (ULift.up x) := rfl

variable (σ) in
/-- The typed terms of `σ` as a relative monad over the variables of a context. The terms over a
context `Γ` form the family `σ.Term Γ`. The unit sends a variable to `Term.var`, and the
extension sends a substitution `θ`, as a morphism through `substEquiv`, to `Term.subst θ`. -/
@[expose, reducible] def relativeMonad :
    RelativeMonad (ScopedContext S) (S → Type (max u v w)) ScopedContext.vars.{u, max v w} where
  T Γ a := σ.Term Γ a
  η := substEquiv fun _ x => Term.var x
  μ f a := TypeCat.ofHom fun t => t.subst (substEquiv.symm f)
  left_unit := by
    intro Γ
    ext a t
    exact Term.subst_id t
  right_unit _ := rfl
  assoc f g := by
    ext a t
    exact (Term.subst_subst t _ _).symm

/-- The unit at a variable is the term `Term.var`. -/
theorem relativeMonad_η_apply (a : S) (x : ULift.{max v w} (ScopedVar Γ a)) :
    σ.relativeMonad.η (X := Γ) a x = Term.var x.down := rfl

/-- The extension of a morphism substitutes by the substitution it presents. -/
theorem relativeMonad_μ_apply
    (f : ScopedContext.vars.{u, max v w}.obj Γ ⟶ σ.relativeMonad.T Δ) (a : S)
    (t : σ.Term Γ a) : σ.relativeMonad.μ f a t = t.subst (substEquiv.symm f) := rfl

/-- The functor that the relative monad induces on contexts sends a renaming to `Term.rename`: the
functoriality of terms in renamings is the case of substitution by variables. -/
theorem relativeMonad_inducedFunctor_map (ρ : Renaming Γ Δ) (a : S) (t : σ.Term Γ a) :
    σ.relativeMonad.inducedFunctor.map (ScopedContext.renamingEquiv ρ) a t = t.rename ρ :=
  (Term.rename_eq_subst t ρ).symm

end ScopedSignature
end IPFunctor

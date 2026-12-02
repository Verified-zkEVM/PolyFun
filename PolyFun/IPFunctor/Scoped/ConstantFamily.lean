/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.Family
public import PolyFun.IPFunctor.Free.Reindex

/-!
# Ordinary binding signatures as constant parameter families

An ordinary binding signature `σ` is the binding family `σ.asFamily` with the single parameter
context `()`, in which every argument keeps its parent's ambient context. `Term.toFamily` and
`Term.fromFamily` convert terms between the two representations, and both round trips are the
identity (`Term.fromFamily_toFamily`, `Term.toFamily_fromFamily`). With them, users of the
ordinary scoped API can use the family machinery without changing their syntax or relying on a
separate representation theorem.

The two representations convert by polynomial reindexing. Every argument keeps its ambient
context. The constructor and argument types therefore agree definitionally at corresponding
judgments, as do the child judgments after reindexing.

## Main definitions

* `IPFunctor.ScopedSignature.asFamily`: a binding signature as a family with one parameter
  context.
* `IPFunctor.ScopedSignature.Term.toFamily` and `IPFunctor.ScopedSignature.Term.fromFamily`: the
  conversions of terms between the two representations.

## Main statements

* `IPFunctor.ScopedSignature.Term.fromFamily_toFamily` and
  `IPFunctor.ScopedSignature.Term.toFamily_fromFamily`: both round trips are the identity.
-/

public section

universe u v w

namespace IPFunctor.ScopedSignature

variable {S : Type u}

/-- A binding signature with a single, unchanged parameter context. -/
@[expose, reducible] def asFamily (σ : ScopedSignature.{u, v, w} S) :
    ScopedFamily Unit (fun _ => S) where
  Op _ := σ.Op
  Arg := σ.Arg
  world _ _ := ()
  ambient _ _ := .keep
  binders := σ.binders
  sort := σ.sort

/-- Embed ordinary judgments into the constant family. -/
@[expose] def toFamilyReindexing (σ : ScopedSignature.{u, v, w} S) :
    Reindexing σ.polynomial σ.asFamily.polynomial (fun j => ⟨(), j⟩) where
  op _ o := o
  arg _ _ p := p
  source _ _ _ := rfl

/-- Forget the unique parameter context. -/
@[expose] def fromFamilyReindexing (σ : ScopedSignature.{u, v, w} S) :
    Reindexing σ.asFamily.polynomial σ.polynomial (fun j => j.2) where
  op _ o := o
  arg _ _ p := p
  source _ _ _ := rfl

namespace Term

variable {σ : ScopedSignature.{u, v, w} S} {Γ : List S} {a : S}

/-- Use the context-changing API on an ordinary scoped description. -/
@[expose] def toFamily (t : σ.Term Γ a) : σ.asFamily.Term () Γ a :=
  t.reindex σ.toFamilyReindexing (fun _ x => x)

/-- Recover an ordinary scoped description from the constant family. -/
@[expose] def fromFamily (t : σ.asFamily.Term () Γ a) : σ.Term Γ a :=
  t.reindex (Y := fun j : Judgment S => ScopedVar j.1 j.2)
    σ.fromFamilyReindexing (fun _ x => x)

@[simp] theorem fromFamily_toFamily (t : σ.Term Γ a) : fromFamily t.toFamily = t := by
  rw [fromFamily, toFamily, IFreeM.reindex_comp]
  exact IFreeM.reindex_id t

@[simp] theorem toFamily_fromFamily (t : σ.asFamily.Term () Γ a) :
    (fromFamily t).toFamily = t := by
  rw [fromFamily, toFamily, IFreeM.reindex_comp]
  have h : σ.fromFamilyReindexing.comp σ.toFamilyReindexing =
      Reindexing.id σ.asFamily.polynomial := rfl
  rw [h]
  exact IFreeM.reindex_id t

end Term
end IPFunctor.ScopedSignature

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.CategoryTheory.Category.KleisliCat
public import Mathlib.CategoryTheory.Functor.Basic
public import PolyFun.Control.Monad.Hom

/-!
# Monad morphisms as functors of Kleisli categories

Mathlib's `CategoryTheory.KleisliCat m` has the types of `Type u` as objects and the functions
`α → m β` as arrows from `α` to `β`. A monad morphism `φ : m →ᵐ n` sends such an arrow to
`fun x => φ (f x)`. Because `φ` preserves `pure` and `bind`, this is a functor
`KleisliCat.map φ : KleisliCat m ⥤ KleisliCat n` that is the identity on objects. The assignment
is itself functorial: the identity morphism gives the identity functor (`KleisliCat.map_id`), and a
composite gives the composite functor (`KleisliCat.map_comp`).

`KleisliCat m` needs `m : Type u → Type v`, so both monads take arguments in one universe `u`, as
`MonadHom` already requires. The category instances need lawful monads.

## Main definitions

* `CategoryTheory.KleisliCat.map`: the functor of Kleisli categories given by a monad morphism.

## Main statements

* `CategoryTheory.KleisliCat.map_id`, `CategoryTheory.KleisliCat.map_comp`: `KleisliCat.map`
  sends identities and composites of monad morphisms to identities and composites of functors.
-/

@[expose] public section

universe u v w x

namespace CategoryTheory.KleisliCat

variable {m : Type u → Type v} {n : Type u → Type w} {n' : Type u → Type x} [Monad m] [Monad n]
  [Monad n'] [LawfulMonad m] [LawfulMonad n] [LawfulMonad n']

/-- The functor of Kleisli categories given by a monad morphism `φ`: the identity on objects, and
`fun x => φ (f x)` on an arrow `f : α → m β`. -/
def map (φ : m →ᵐ n) : KleisliCat m ⥤ KleisliCat n where
  obj α := KleisliCat.mk n α
  map f x := φ (f x)
  map_id _ := funext fun x => φ.mmap_pure x
  map_comp _ _ := funext fun _ => φ.mmap_bind _ _

@[simp] theorem map_obj (φ : m →ᵐ n) (α : KleisliCat m) : (map φ).obj α = KleisliCat.mk n α :=
  rfl

@[simp] theorem map_map (φ : m →ᵐ n) {α β : KleisliCat m} (f : α ⟶ β) (x : α) :
    (map φ).map f x = φ (f x) :=
  rfl

/-- The identity monad morphism gives the identity functor. -/
theorem map_id : map (MonadHom.id m) = 𝟭 (KleisliCat m) :=
  rfl

/-- A composite of monad morphisms gives the composite of their functors. -/
theorem map_comp (G : n →ᵐ n') (F : m →ᵐ n) : map (G ∘ᵐ F) = map F ⋙ map G :=
  rfl

end CategoryTheory.KleisliCat

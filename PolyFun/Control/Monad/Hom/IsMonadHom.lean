/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import PolyFun.Control.Monad.Hom

/-!
# Bundled monad morphisms as CSLib's `Cslib.IsMonadHom`

PolyFun's `MonadHom`, defined in `PolyFun/Control/Monad/Hom.lean`, bundles a family of maps with
its `pure` and `bind` laws. CSLib's `Cslib.IsMonadHom` is the unbundled predicate that also
requires preservation of `map`, `seq`, `seqLeft` and `seqRight`. For lawful monads the two
agree. The theorem in this file turns a bundled morphism between lawful monads into the
predicate. CSLib's transport lemmas `Cslib.IsMonadHom.map_listMapM` and
`Cslib.IsMonadHom.map_pfunctorFreeMLiftM` then apply to it.

## Main statements

- `MonadHom.isMonadHom` proves CSLib's predicate for a bundled morphism between lawful monads.

## Implementation notes

The base morphism API in `PolyFun/Control/Monad/Hom.lean` has no CSLib dependency. Import this
file to use the CSLib predicate and its transport lemmas.
-/

public section

universe u v w

namespace MonadHom

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n]
  [LawfulMonad m] [LawfulMonad n]

/-- A bundled monad morphism between lawful monads is a monad morphism in cslib's sense. -/
theorem isMonadHom (F : m →ᵐ n) : Cslib.IsMonadHom m n fun {_} x => F x :=
  .mk' F.mmap_pure F.mmap_bind

end MonadHom

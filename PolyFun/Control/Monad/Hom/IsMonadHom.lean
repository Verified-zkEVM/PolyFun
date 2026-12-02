/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import PolyFun.Control.Monad.Hom

/-!
# Bundled monad morphisms as cslib's `IsMonadHom`

PolyFun's `MonadHom`, defined in `PolyFun/Control/Monad/Hom.lean`, bundles a family of maps with
its `pure` and `bind` laws. Cslib's `IsMonadHom` is the unbundled predicate on such a family and
requires preservation of every `Functor` / `Applicative` / `Monad` operator. For lawful monads the
two agree. This file proves one direction: every bundled morphism between lawful monads satisfies
the predicate (`MonadHom.isMonadHom`). Cslib's transport lemmas, such as
`IsMonadHom.map_listMapM` and `IsMonadHom.map_pfunctorFreeMLiftM`, then apply to it.

## Implementation notes

This file is separate from `PolyFun/Control/Monad/Hom.lean`. A file that imports the morphism
API then does not import cslib unless it needs it.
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

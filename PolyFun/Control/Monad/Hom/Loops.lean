/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import PolyFun.Control.Monad.Hom.IsMonadHom
public import ToCslib.Control.Monad.HomTransport

/-!
# Monad morphisms commute with loops

These lemmas are the corollaries, for `MonadHom`, of cslib's `IsMonadHom.map_list*` lemmas and of
`ToCslib.Control.Monad.HomTransport`. A monad morphism between lawful monads commutes with
`forIn'`, `forIn`, `forM`, `foldlM` and `mapM` over lists, and with `forIn` over any container
whose loop is the loop over `ForIn.toList`. Each lemma is an equation whose left-hand side is the
morphism applied to the loop. With them, `simp` pushes a morphism into loop bodies as
`MonadHom.mmap_bind` pushes it into binds, and `grind` can index the list forms. The lemmas need
lawful monads because the bundled morphism carries only its `pure` and `bind` laws, and
`MonadHom.isMonadHom` derives cslib's predicate from them under lawfulness.

## Main statements

- `MonadHom.mmap_forIn'`, `MonadHom.mmap_forIn`: a morphism commutes with `forIn'` and `forIn`
  over a list.
- `MonadHom.mmap_foldlM`, `MonadHom.mmap_mapM`, `MonadHom.mmap_forM`: the same for `foldlM`,
  `mapM` and `forM`.
- `MonadHom.mmap_forIn_of_pureForIn`: the same for `forIn` over a container with a
  `Std.Internal.PureForIn` instance.
-/

@[expose] public section

universe u v w x y

namespace MonadHom

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n]
  [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n)

@[simp, grind =]
theorem mmap_forIn' {ι : Type x} {β : Type u} (l : List ι) (init : β)
    (f : (a : ι) → a ∈ l → β → m (ForInStep β)) :
    F (forIn' l init f) = forIn' l init fun a h b => F (f a h b) :=
  F.isMonadHom.map_listForIn' l init f

/-- Not a `simp` lemma: `simp` already derives it from `mmap_forIn'` through core's
`List.forIn'_eq_forIn`. -/
@[grind =]
theorem mmap_forIn {ι : Type x} {β : Type u} (l : List ι) (init : β)
    (f : ι → β → m (ForInStep β)) :
    F (forIn l init f) = forIn l init fun a b => F (f a b) :=
  F.isMonadHom.map_listForIn l init f

/-- Stated with the class method `forM`, the simp normal form of `List.forM`. -/
@[simp, grind =]
theorem mmap_forM {ι : Type x} (l : List ι) (f : ι → m PUnit) :
    F (forM l f) = forM l fun a => F (f a) := by
  simpa only [List.forM_eq_forM, Function.comp_def] using F.isMonadHom.map_listForM l f

@[simp, grind =]
theorem mmap_foldlM {σ : Type u} {ι : Type x} (f : σ → ι → m σ) (init : σ) (l : List ι) :
    F (l.foldlM f init) = l.foldlM (fun s a => F (f s a)) init :=
  F.isMonadHom.map_listFoldlM f init l

@[simp, grind =]
theorem mmap_mapM {ι : Type x} {β : Type u} (f : ι → m β) (l : List ι) :
    F (l.mapM f) = l.mapM fun a => F (f a) :=
  F.isMonadHom.map_listMapM f l

@[simp]
theorem mmap_forIn_of_pureForIn {ρ : Type y} {ι : Type x} {β : Type u}
    [ForIn m ρ ι] [ForIn n ρ ι] [ForIn Id ρ ι]
    [Std.Internal.PureForIn m ρ ι] [Std.Internal.PureForIn n ρ ι]
    (xs : ρ) (init : β) (f : ι → β → m (ForInStep β)) :
    F (forIn xs init f) = forIn xs init fun a b => F (f a b) :=
  F.isMonadHom.map_forIn_of_pureForIn xs init f

end MonadHom

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Order.CompleteLattice.Basic

/-!
# Monad algebras

A monad algebra collapses a program `m α` into a plain value of `α`. An ordered monad algebra
collapses a program whose outputs are lattice elements into one lattice element, monotonically
in the continuation of a `bind`. Its structure map `μ` determines the predicate transformer
`wp x post := μ (x >>= fun a => pure (post a))`. For a lawful monad, the algebra's two laws
give the equations for `wp` over `pure` and `bind`. `MAlgOrdered.toWPMonad`, defined in
`PolyFun/Control/Monad/Algebra/WP.lean`, packages this interpretation as a core `WPMonad`.
That file also supplies its `ExactWPMonad` instance. Proofs then
reason on core's `wp`, under the equational `simp` set of `PolyFun/Control/Monad/ExactWP.lean`.

## Main definitions

- `MonadAlgebra`: a structure map `m α → α`, uniform in `α`.
- `LawfulMonadAlgebra`: the structure map preserves `pure` and `bind`. For a lawful endomonad it
  is a natural monad morphism from `m` to `Id`, and each component is an Eilenberg-Moore algebra
  on `α`.
- `MAlgOrdered`: an ordered monad algebra `μ : m l → l` into a complete lattice `l` that fixes
  `pure` and is monotone under `bind`.

## Main statements

- `MAlgOrdered.μ_bind`: continuations with equal images under `μ` give binds with equal images.

## Implementation notes

`MAlgOrdered` has no globally registered instance. The structure map is a choice of semantics,
not something a monad determines. See the section comment on ordered monad algebras.

## References

The ordered monad algebra perspective (`MAlgOrdered`) is adapted from the `MonadAlgebras`
development of the Loom project (https://github.com/verse-lab/loom), described in the POPL 2026
paper "Foundational Multi-Modal Program Verifiers" by Vladimir Gladshtein, George Pîrlea, Qiyuan
Zhao, Vitaly Kurin, and Ilya Sergey (DOI: https://doi.org/10.1145/3776719).
-/

@[expose] public section

universe u v

/-- An algebra for a monad `m`: a structure map collapsing a monadic value `m α` into a plain
value of `α`. -/
class MonadAlgebra (m : Type u → Type v) where
  /-- The structure map of the algebra, collapsing `m α` into `α`. -/
  monadAlg {α : Type u} : m α → α

export MonadAlgebra (monadAlg)

/-- A monad algebra is lawful when its structure map is compatible with the monad's `pure` and
`bind`: the uniform family `m α → α` preserves both, as a `pure`/`bind` morphism from `m` to `Id`.
The class constrains neither `Functor.map` nor the monad laws, and allows `m : Type u → Type v`.
When `m` is a lawful endomonad (`[LawfulMonad m]` with `v = u`), the family is moreover natural,
hence a monad morphism `m → Id`, and each component is an Eilenberg-Moore algebra on `α`. -/
class LawfulMonadAlgebra (m : Type u → Type v) [Monad m] [MonadAlgebra m] where
  /-- The structure map sends `pure a` to `a`. -/
  monadAlg_pure {α : Type u} (a : α) : monadAlg (pure a : m α) = a
  /-- Collapsing `ma`, applying `mb` and collapsing again agrees with collapsing `ma >>= mb`. -/
  monadAlg_bind {α β : Type u} (ma : m α) (mb : α → m β) :
    monadAlg (mb (monadAlg ma)) = monadAlg (ma >>= mb)

export LawfulMonadAlgebra (monadAlg_pure monadAlg_bind)

attribute [simp] monadAlg_pure monadAlg_bind

/-! ## Ordered monad algebras

There is deliberately no globally registered instance. The structure map `μ : m l → l` is a
choice of semantics. On `PFunctor.FreeM P`, `PFunctor.OpSpec.toMAlgOrdered` in
`PolyFun/PFunctor/Free/WP.lean` takes a per-operation specification and a proof of its
monotonicity. The resulting algebra folds a program using that specification.
For probabilistic semantics, `ExpectationWP.algebra` in
`PolyFun/Control/Monad/Measure/Expectation.lean` integrates over successful outputs. Install
the intended algebra locally or in a scope at a verification boundary. Core's transformer
instances lift the derived interpretation. -/

/-- An ordered monad algebra: a structure map into a complete lattice that fixes `pure` and is
monotone under `bind`. For a lawful monad, `MAlgOrdered.toWPMonad` turns it into an exact
weakest-precondition interpretation. -/
class MAlgOrdered (m : Type u → Type v) (l : Type u) [Monad m] [CompleteLattice l] where
  /-- The ordered algebra's structure map, collapsing `m l` into a lattice element `l`. -/
  μ : m l → l
  /-- The structure map fixes `pure x`. -/
  μ_pure : ∀ x : l, μ (pure x) = x
  /-- If `μ (f a) ≤ μ (g a)` for every `a`, then `μ (x >>= f) ≤ μ (x >>= g)`. -/
  μ_bind_mono {α : Type u} :
    ∀ (f g : α → m l), (∀ a, μ (f a) ≤ μ (g a)) →
      ∀ x : m α, μ (x >>= f) ≤ μ (x >>= g)

namespace MAlgOrdered

variable {m : Type u → Type v} {l : Type u} [Monad m] [CompleteLattice l] [MAlgOrdered m l]
variable {α : Type u}

/-- Continuations with equal images under `μ` give binds with equal images. -/
theorem μ_bind (x : m α) (f g : α → m l) (h : ∀ a, MAlgOrdered.μ (f a) = MAlgOrdered.μ (g a)) :
    MAlgOrdered.μ (x >>= f) = MAlgOrdered.μ (x >>= g) := by
  apply le_antisymm
  · exact MAlgOrdered.μ_bind_mono f g (fun a => by simp [h a]) x
  · exact MAlgOrdered.μ_bind_mono g f (fun a => by simp [h a]) x

end MAlgOrdered

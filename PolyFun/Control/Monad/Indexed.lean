/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Init

/-!
# Indexed monads

An **indexed monad** in the sense of Atkey [Atk09] is a family of types
`M : I → I → Type → Type` with two operations:
- `ipure : α → M i i α`
- `ibind : M i j α → (α → M j k β) → M i k β`

A computation `x : M i j α` starts at index `i`, ends at index `j` and returns a value of type
`α`. The indices act as pre- and post-conditions, as in a state-indexed computation. `ibind`
requires the post-index of the first computation to equal the pre-index of the second. Unlike the
laws of a graded monad, the indexed monad laws therefore hold as exact equalities, with no
transport along index equations.

Indexed monads and graded monads are parallel generalizations of monads. Neither subsumes the
other in general, but they are related in three ways:

1. **Graded to indexed, over groups only.** A graded monad `F : G → Type → Type` over a group `G`
   gives the indexed monad `GradedMonad.IxF F i j α := F (i⁻¹ * j) α`, defined in
   `PolyFun/Control/Monad/Graded.lean`. The construction of `ipure` needs the group inverse,
   because it uses `i⁻¹ * i = 1`.
2. **Trivial cases.** Every ordinary `Monad m` is both a `GradedMonad Unit (fun _ => m)` and an
   `IndexedMonad Unit (fun _ _ => m)`.
3. **A common generalization.** Both are special cases of *category-graded monads*
   (Fujii, Katsumata and Melliès 2016). A graded monad is graded over a one-object category (a
   monoid), and an indexed monad is graded over an indiscrete category.

## Main definitions

- `IndexedMonad`: the type class of indexed monads, with `ipure` and `ibind`.
- `LawfulIndexedMonad`: the three monad laws, as exact equalities.
- `instIndexedMonadOfMonad`: every `Monad` is an `IndexedMonad` over `Unit`.
- `instLawfulIndexedMonadOfLawfulMonad`: this indexed monad is lawful when the monad is lawful.

## References

- [Atk09] in `REFERENCES.md`: Atkey, *Parameterised notions of computation*.
- Fujii, S., Katsumata, S., Melliès, P.-A. (2016). *Towards a formal theory of graded monads*.
  FOSSACS.
- Orchard, D., Wadler, P., Eades, H. (2019). *Unifying graded and parameterised monads*.
-/
@[expose] public section

universe u v

variable {I : Type*}

/-! ## Core definition -/

/-- An indexed monad (Atkey) over an index type `I`. The type family `M : I → I → Type u → Type v`
supports `ipure` at diagonal indices and `ibind` that chains indices.

The indices track pre- and post-conditions: `M i j α` is a computation that starts in state `i`,
ends in state `j`, and produces a value of type `α`. -/
class IndexedMonad (I : Type*) (M : I → I → Type u → Type v) where
  /-- Embed a pure value at diagonal indices (state unchanged). -/
  ipure {α : Type u} {i : I} : α → M i i α
  /-- Sequentially compose two indexed computations, chaining the intermediate index. -/
  ibind {α β : Type u} {i j k : I} : M i j α → (α → M j k β) → M i k β

export IndexedMonad (ipure ibind)

namespace IndexedMonad

variable {M : I → I → Type u → Type v} [IndexedMonad I M]

/-- Indexed functor map, derived from `ipure` and `ibind`. -/
def imap {α β : Type u} {i j : I} (f : α → β) (x : M i j α) : M i j β :=
  ibind x (fun a => ipure (f a))

/-- Sequence two indexed computations, discarding the first result. -/
def iseq {α β : Type u} {i j k : I} (x : M i j α) (y : M j k β) : M i k β :=
  ibind x (fun _ => y)

end IndexedMonad

/-! ## Laws -/

/-- Laws for an indexed monad. Unlike the graded monad laws, these are exact equalities: the two
sides of each law have the same indices, and no transport along index equations is needed. -/
class LawfulIndexedMonad (I : Type*) (M : I → I → Type u → Type v)
    [IndexedMonad I M] : Prop where
  /-- Left identity: binding `ipure a` to `f` gives `f a`. -/
  ipure_ibind {α β : Type u} {i j : I} (a : α) (f : α → M i j β) :
    ibind (ipure a) f = f a
  /-- Right identity: binding `x` to `ipure` gives `x`. -/
  ibind_ipure {α : Type u} {i j : I} (x : M i j α) :
    ibind x ipure = x
  /-- Associativity: nested `ibind`s reassociate. -/
  ibind_assoc {α β γ : Type u} {i j k l : I} (x : M i j α)
      (f : α → M j k β) (g : β → M k l γ) :
    ibind (ibind x f) g = ibind x (fun a => ibind (f a) g)

export LawfulIndexedMonad (ipure_ibind ibind_ipure ibind_assoc)

attribute [simp] ipure_ibind ibind_ipure ibind_assoc

/-! ## Trivial indexing: every monad is an indexed monad over `Unit` -/

/-- Every `Monad` is an `IndexedMonad` over `Unit`,
with `ipure = pure` and `ibind = bind`. -/
instance instIndexedMonadOfMonad (m : Type u → Type v) [Monad m] :
    IndexedMonad Unit (fun _ _ => m) where
  ipure := pure
  ibind x f := x >>= f

/-- The trivial indexing of a lawful monad is a lawful indexed monad. -/
instance instLawfulIndexedMonadOfLawfulMonad (m : Type u → Type v)
    [Monad m] [LawfulMonad m] :
    LawfulIndexedMonad Unit (fun _ _ => m) where
  ipure_ibind a f := by simp [ipure, ibind]
  ibind_ipure x := by simp [ipure, ibind]
  ibind_assoc x f g := by simp [ibind, bind_assoc]

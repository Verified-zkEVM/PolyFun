/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Init

/-!
# Iterative monads

A monad `m` is *iterative* when it has a uniform iteration combinator
`MonadIter.iterM : (β → m (β ⊕ α)) → β → m α`. Its argument is a loop body, which sends each
input either to the next input (`Sum.inl`) or to a final result (`Sum.inr`). The combinator
starts the loop at an initial input and follows those two cases. A monad that is iterative can
define recursive functions uniformly across its effects. `ITree.iter` is the iteration of
interaction trees, defined in `PolyFun/ITree/Basic.lean`.
`PolyFun/Control/Monad/Iter/Instances.lean` gives the instances for the standard transformers.

## Main definitions

* `MonadIter`: the typeclass of a single iteration combinator `iterM`.
* `LawfulMonadIter`: the Elgot iteration laws (the four Conway laws and uniformity), stated up
  to a semantic equivalence `LawfulMonadIter.Eqv` supplied by the instance.

## Main statements

* `LawfulMonadIter.eqv_equivalence`: the chosen relation is an equivalence at every type.
* `LawfulMonadIter.map_eqv`: the chosen relation is a congruence for `<$>`.

## Implementation notes

`Sum.inl` means "the loop continues with a new input" and `Sum.inr` means "the loop stops with
this final result". This follows the Rocq library and the standard Bekic / iterative-monads
literature. Some Haskell libraries use the opposite convention.

Lean core provides the function
`repeatM : (β → m (β ⊕ α)) → β → m α`, with the same branch
convention as `iterM`, but not a typeclass or a corresponding lawful interface.
Core `repeatM` is implemented by partial recursion and requires `Nonempty α`;
its unfolding lemma `repeatM.Internal.eq_of_monadTail` further requires the order-theoretic
class `Lean.Order.MonadTail`.
By contrast, `MonadIter` lets a monad select its own implementation and also
supports empty result types, which are useful for non-returning resumptions.

This distinction is operationally important for `ITree`: continuing an
iteration must first expose a silent-step constructor so the coinductive tree
remains productive. Its standard iteration theory therefore holds up to weak
bisimulation, rather than raw equality. `LawfulMonadIter` accordingly lets each
instance select its semantic equivalence.

Lean's `while` notation does not call `iterM` directly. It elaborates through
`ForIn m Lean.Loop Unit`, whose generic instance uses core `repeatM`. The module
`PolyFun.ITree.Do` provides a scoped, `ITree`-specific `ForIn` instance backed
by `ITree.iter`; users opt into that interpretation with `open scoped ITree`.

## References

The notion of an iterative monad is due to Adámek, Milius and Velebil. The Rocq
`InteractionTrees` library (`Basics/Basics.v`) calls the same class `MonadIter`
([XZHHMPZ20] in `REFERENCES.md`).
-/

@[expose] public section

universe u v

/-- A monad `m` is *iterative* when it admits a uniform iteration operator
turning loop bodies of type `β → m (β ⊕ α)` into transformers of type
`β → m α`. The operator should iterate the body, restarting on each
`Sum.inl` and terminating on each `Sum.inr`.

Unlike Lean's core `repeatM`, the implementation is selected by the monad and
the result type need not have a `Nonempty` instance. -/
class MonadIter (m : Type u → Type v) where
  /-- Iterate `f`, restarting the loop on each `Sum.inl j` and terminating
  with the result of each `Sum.inr r`. -/
  iterM {α β : Type u} (f : β → m (β ⊕ α)) (init : β) : m α

export MonadIter (iterM)

/-- A lawful iterative monad satisfies the Conway/Elgot iteration laws over
a chosen semantic equivalence.

The selected relation must be an equivalence and a congruence for `bind` and
`iterM`. The characteristic laws are:

* `iter_unfold`: the fixed-point equation;
* `iter_natural`: postprocessing / parameter naturality;
* `iter_dinatural`: the composition identity for changing loop state;
* `iter_codiagonal`: flattening two nested loops (double dagger);
* `iter_uniform`: uniformity, the Elgot law that lets the loop state be changed
  along an arbitrary map `φ`, provided the two bodies agree up to `φ`. The four
  Conway laws relate loops whose states are related by *injections* only;
  uniformity is what interpreting a loop into another monad needs, since
  interpretation changes the loop-state type along a non-injective map.

Using an explicit semantic equivalence is essential for productive
coinductive monads: their iteration operator may add guards that are
observable by equality but intentionally invisible semantically. -/
class LawfulMonadIter (m : Type u → Type v) [Monad m] [LawfulMonad m]
    [MonadIter m] where
  /-- Semantic equivalence used by the iteration laws. -/
  Eqv {α : Type u} : m α → m α → Prop
  /-- The semantic relation is reflexive. -/
  eqv_refl {α : Type u} (x : m α) : Eqv x x
  /-- The semantic relation is symmetric. -/
  eqv_symm {α : Type u} {x y : m α} : Eqv x y → Eqv y x
  /-- The semantic relation is transitive. -/
  eqv_trans {α : Type u} {x y z : m α} : Eqv x y → Eqv y z → Eqv x z
  /-- Semantic equivalence is a two-sided congruence for monadic bind. -/
  bind_eqv {α β : Type u} {x y : m α} {f g : α → m β}
    (hxy : Eqv x y) (hfg : ∀ a, Eqv (f a) (g a)) :
    Eqv (x >>= f) (y >>= g)
  /-- Pointwise-equivalent loop bodies have equivalent iterations. -/
  iter_eqv {α β : Type u} {f g : β → m (β ⊕ α)}
    (hfg : ∀ b, Eqv (f b) (g b)) (init : β) :
    Eqv (iterM f init) (iterM g init)
  /-- Fixed-point / unfolding law. -/
  iter_unfold {α β : Type u} (body : β → m (β ⊕ α)) (init : β) :
    Eqv (iterM body init)
      (body init >>= fun
        | .inl next => iterM body next
        | .inr result => pure result)
  /-- Naturality in the output, also called the parameter identity. -/
  iter_natural {α β γ : Type u} (body : β → m (β ⊕ α)) (k : α → m γ) (init : β) :
    Eqv (iterM body init >>= k)
      (iterM (fun b => body b >>= fun
        | .inl next => pure (.inl next)
        | .inr result => k result >>= fun value => pure (.inr value)) init)
  /-- Dinaturality in the loop state, also called the composition identity. -/
  iter_dinatural {α β γ : Type u} (f : α → m (β ⊕ γ)) (g : β → m (α ⊕ γ)) (init : α) :
    Eqv
      (iterM (fun a => f a >>= fun
        | .inl b => g b
        | .inr result => pure (.inr result)) init)
      (f init >>= fun
        | .inl b => iterM (fun b => g b >>= fun
            | .inl a => f a
            | .inr result => pure (.inr result)) b
        | .inr result => pure result)
  /-- Codiagonal / double-dagger law: two nested loops flatten to one. -/
  iter_codiagonal {α β : Type u} (body : α → m (α ⊕ (α ⊕ β))) (init : α) :
    Eqv (iterM (iterM body) init)
      (iterM (fun a => body a >>= fun
        | .inl next => pure (.inl next)
        | .inr (.inl next) => pure (.inl next)
        | .inr (.inr result) => pure (.inr result)) init)
  /-- Uniformity: a loop whose body, after relabelling its continuing state along
  `φ`, agrees with the body of a second loop iterates like that loop from the
  relabelled initial state. The hypothesis is stated up to `Eqv`, so the second
  body may itself be a semantic rearrangement of the first. -/
  iter_uniform {α β γ : Type u} (φ : β → γ) (f : β → m (β ⊕ α)) (g : γ → m (γ ⊕ α))
    (h : ∀ b, Eqv (g (φ b)) (Sum.map φ id <$> f b)) (init : β) :
    Eqv (iterM f init) (iterM g (φ init))

namespace LawfulMonadIter

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadIter m]
  [LawfulMonadIter m]

/-- The semantic relation supplied by a lawful iteration instance is an
equivalence relation at every result type. -/
theorem eqv_equivalence (α : Type u) : Equivalence (@Eqv m _ _ _ _ α) :=
  ⟨eqv_refl, fun {_ _} => eqv_symm, fun {_ _ _} => eqv_trans⟩

/-- Equal computations are semantically equivalent. -/
theorem eqv_of_eq {α : Type u} {x y : m α} (h : x = y) : Eqv x y :=
  h ▸ eqv_refl x

/-- Semantic equivalence is a congruence for `Functor.map`. -/
theorem map_eqv {α β : Type u} (f : α → β) {x y : m α} (hxy : Eqv x y) :
    Eqv (f <$> x) (f <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact bind_eqv hxy fun _ => eqv_refl _

end LawfulMonadIter

export LawfulMonadIter
  (Eqv bind_eqv iter_eqv iter_unfold iter_natural iter_dinatural iter_codiagonal
    iter_uniform)

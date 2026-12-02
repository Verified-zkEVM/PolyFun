/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Basic

/-! # Standard interaction-tree combinators

This file defines the standard combinators on interaction trees: a tree that never returns,
mapping over the results, Kleisli composition, discarding the result, repeating a tree forever
and stripping a bounded number of silent steps. They depend only on `ITree.bind`, `ITree.iter`,
the constructors and `ITree.corec`, from `PolyFun/ITree/Basic.lean`. They are the Lean analogues
of `spin`, `forever` and `burn` in Rocq's `Core/ITreeDefinition.v` and of the helpers `map`, `cat`
and `ignore` in `Core/KTree.v`.

## Main definitions

* `ITree.diverge`: the tree of infinitely many silent steps, which never returns (Rocq `spin`).
* `ITree.map`: applies a function to every leaf value (Rocq `ITree.map`).
* `ITree.cat`: Kleisli composition, `cat f g a = f a >>= g` (Rocq `ITree.cat`).
* `ITree.ignore`: runs a tree and discards its leaf value (Rocq `ITree.ignore`).
* `ITree.forever`: runs a tree forever and discards each leaf value (Rocq `forever`).
* `ITree.take`: strips up to `n` silent steps from the head of a tree (Rocq `burn`).

## Main statements

* `ITree.map_eq_functor_map`: `f <$> t = ITree.map f t`, as a `simp` lemma.

## Implementation notes

The named `ITree.map`, `ITree.cat` and `ITree.forever` allow their source and target types to
live in different universes. The `Functor` and `Applicative` instances on `ITree F` come from the
`Monad` instance in `PolyFun.ITree.Basic` and therefore use one value universe at a time. On that
homogeneous fragment, the `simp` lemma `ITree.map_eq_functor_map` normalizes `(· <$> ·)` to
`ITree.map`.
-/

@[expose] public section

universe u uA uB uα uβ uγ uUnit

namespace ITree

variable {F : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-! ### Diverging tree -/

/-- The diverging interaction tree, an infinite sequence of silent (`step`)
nodes. (Rocq `spin`.) -/
def diverge : ITree F α :=
  ITree.corec (F := F) (α := α)
    (fun (_ : PUnit.{uB + 1}) => .mk .step (fun _ => PUnit.unit))
    PUnit.unit

@[simp] theorem shape'_diverge :
    shape' (diverge (F := F) (α := α)) = .mk .step (fun _ => diverge) := by
  unfold diverge
  rw [shape'_corec_eq _ _ rfl]

@[simp] theorem shape_diverge :
    shape (diverge (F := F) (α := α)) = .step := by
  rw [shape, shape'_diverge, PFunctor.Obj.fst_mk]

/-! ### Functor map -/

/-- Map a function over the leaves of an interaction tree. (Rocq
`ITree.map`.) -/
def map (f : α → β) (t : ITree F α) : ITree F β :=
  bind t (fun a => pure (f a))

/-! ### Kleisli composition -/

/-- Kleisli composition for ITree-valued functions: `cat f g a = f a >>= g`.
(Rocq `ITree.cat`.) -/
def cat (f : α → ITree F β) (g : β → ITree F γ) : α → ITree F γ :=
  fun a => bind (f a) g

/-! ### Ignoring the result -/

/-- Run `t`, discarding its leaf value. The unit result may live in any
universe. (Rocq `ITree.ignore`.) -/
def ignore (t : ITree F α) : ITree F PUnit.{uUnit + 1} :=
  map (fun _ => PUnit.unit) t

/-! ### Forever -/

/-- Run `t` forever, discarding each leaf value. The result type `β` is
arbitrary because `forever t` never produces a leaf. (Rocq `forever`.) -/
def forever (t : ITree F α) : ITree F β :=
  iter (fun _ : PUnit.{uB + 1} => bind t (fun _ => pure (Sum.inl PUnit.unit))) PUnit.unit

/-! ### Bounded execution -/

/-- Strip up to `n` silent steps from the head of an interaction tree.
Stops early at the first `pure` or `query` node. (Rocq `burn`.) -/
def take : Nat → ITree F α → ITree F α
  | 0, t => t
  | n + 1, t =>
      match shape' t with
      | .mk .step c => take n (c PUnit.unit)
      | .mk (.pure _) _ => t
      | .mk (.query _) _ => t

@[simp] theorem take_zero (t : ITree F α) : take 0 t = t := rfl

@[simp] theorem take_step (n : Nat) (t : ITree F α) :
    take (n + 1) (step t) = take n t := by
  rw [take, shape'_step]

@[simp] theorem take_pure (n : Nat) (r : α) :
    take (n + 1) (pure (F := F) r) = pure r := by
  rw [take, shape'_pure]

@[simp] theorem take_query (n : Nat) (a : F.A) (k : F.B a → ITree F α) :
    take (n + 1) (query a k) = query a k := by
  rw [take, shape'_query]

/-! ### `Functor.map` agrees with `ITree.map`

The `Functor (ITree F)` instance is derived from `Monad (ITree F)` (defined
in `PolyFun.ITree.Basic`) and computes `Functor.map f t` as
`t >>= (pure ∘ f)`, which is definitionally `ITree.map f t`. We expose this as
a `simp` lemma so that ordinary `(· <$> ·)` notation is normalized to
`ITree.map`. -/

@[simp] theorem map_eq_functor_map {α β : Type u} (f : α → β) (t : ITree F α) :
    f <$> t = ITree.map f t := rfl

end ITree

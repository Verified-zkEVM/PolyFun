/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Hom.IsMonadHom
public import PolyFun.Control.Monad.ExactWP
public import Std.WP

/-!
# Transport of weakest preconditions along monad morphisms

A monad morphism `F : ∀ {α}, m α → n α` pulls a `WPMonad` interpretation of `n` back to `m`: the
weakest precondition of a program `x : m α` is the weakest precondition of its image `F x`.
Because `F` preserves `pure` and `bind`, the soundness inequalities of `WPMonad` transfer
unchanged. For example, `PFunctor.FreeM.liftM` is a monad morphism. A free program therefore gets
the weakest preconditions of the monad that its handler runs in. In the same way, a monad that maps
into a stack with a `WPMonad` can use that stack's weakest-precondition interpretation with
`vcgen`. Transport preserves exactness (`ExactWPMonad`), because the pulled-back interpretation
is the composite of two monad morphisms.

## Main definitions

- `MonadHom.transportWPOf`: the `WP` interpretation of `n α` pulled back along a family of maps
  `m α → n α`.
- `MonadHom.transportWP`: the same along a bundled morphism `m →ᵐ n`.
- `MonadHom.transportWPMonadOf`: the `WPMonad` of `n` pulled back along a family that satisfies
  cslib's `IsMonadHom`.
- `MonadHom.transportWPMonad`: the same along a bundled morphism, through
  `MonadHom.isMonadHom`.

## Main statements

- `MonadHom.transportWPOf_wp`, `MonadHom.transportWP_wp`: the transported `wp` of `x` is the
  target's `wp` of `F x`.
- `MonadHom.instExactWPMonadTransportWPMonadOf`, `MonadHom.instExactWPMonadTransportWPMonad`: an
  exact interpretation stays exact after transport.

## Implementation notes

The transported structures are definitions, not instances: register one as a scoped or local
instance for the monad where it is used. The value lemmas `MonadHom.transportWPOf_wp` and
`MonadHom.transportWP_wp` are not `@[simp]`: core's `wp` stays the normal form.
-/

public section

universe u v w w' z

open Std.WP Lean.Order

namespace MonadHom

section Pullback

variable {m : Type u → Type v} {n : Type u → Type w}
  {Pred : Type w'} {EPred : Type z} [Assertion Pred] [Assertion EPred]

/-- Pull back the interpretation of `n α` along any family of maps `m α → n α`. -/
@[expose, instance_reducible]
def transportWPOf (F : ∀ {α : Type u}, m α → n α) (α : Type u) [WP (n α) α Pred EPred] :
    WP (m α) α Pred EPred where
  trans x := WP.trans (F x)
  trans_monotone x := WP.trans_monotone (F x)

/-- The transported `wp` is the target's `wp` of the image. Not `@[simp]`: core's `wp` is the
normal form. -/
theorem transportWPOf_wp (F : ∀ {α : Type u}, m α → n α) {α : Type u} [WP (n α) α Pred EPred]
    (x : m α) (post : α → Pred) (epost : EPred) :
    (transportWPOf F α).wp x post epost = wp (F x) post epost :=
  rfl

end Pullback

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n]
  {Pred : Type w'} {EPred : Type z} [Assertion Pred] [Assertion EPred]

/-- Pull back the interpretation of `n α` along a bundled monad morphism. -/
@[expose, instance_reducible]
def transportWP (F : m →ᵐ n) (α : Type u) [WP (n α) α Pred EPred] : WP (m α) α Pred EPred :=
  transportWPOf (fun x => F x) α

/-- The bundled form of `transportWPOf_wp`. Not `@[simp]`. -/
theorem transportWP_wp (F : m →ᵐ n) {α : Type u} [WP (n α) α Pred EPred] (x : m α)
    (post : α → Pred) (epost : EPred) :
    (F.transportWP α).wp x post epost = wp (F x) post epost :=
  rfl

/-- The interpretation transported along a monad morphism is a weakest-precondition monad
whenever the target is and the source is lawful. -/
@[expose, instance_reducible]
def transportWPMonadOf {F : ∀ {α : Type u}, m α → n α} (hf : Cslib.IsMonadHom m n F)
    [LawfulMonad m] [WPMonad n Pred EPred] : WPMonad m Pred EPred where
  toLawfulMonad := inferInstance
  toWP α := transportWPOf F α
  pure_le_wp_pure a post epost := by
    change post a ⊑ wp (F (pure a)) post epost
    rw [hf.map_pure]
    exact WPMonad.pure_le_wp_pure a post epost
  bind_le_wp_bind x f post epost := by
    change wp (F x) (fun a => wp (F (f a)) post epost) epost ⊑ wp (F (x >>= f)) post epost
    rw [hf.map_bind]
    exact WPMonad.bind_le_wp_bind (F x) (fun a => F (f a)) post epost

/-- The bundled form of `transportWPMonadOf`. -/
@[expose, instance_reducible]
def transportWPMonad (F : m →ᵐ n) [LawfulMonad m] [WPMonad n Pred EPred] :
    WPMonad m Pred EPred :=
  transportWPMonadOf F.isMonadHom

/-- An exact interpretation pulled back along a monad morphism is exact. -/
instance instExactWPMonadTransportWPMonadOf {F : ∀ {α : Type u}, m α → n α}
    {hf : Cslib.IsMonadHom m n F} [LawfulMonad m] [WPMonad n Pred EPred]
    [ExactWPMonad n Pred EPred] :
    @ExactWPMonad m Pred EPred _ _ _ (transportWPMonadOf (Pred := Pred) (EPred := EPred) hf) :=
  let _ := transportWPMonadOf (Pred := Pred) (EPred := EPred) hf
  ExactWPMonad.of_eq
    (fun a post epost => by
      change wp (F (pure a)) post epost = post a
      rw [hf.map_pure, ExactWPMonad.wp_pure])
    (fun x f post epost => by
      change wp (F (x >>= f)) post epost = wp (F x) (fun a => wp (F (f a)) post epost) epost
      rw [hf.map_bind, ExactWPMonad.wp_bind])

/-- An exact interpretation pulled back along a bundled monad morphism is exact. -/
instance instExactWPMonadTransportWPMonad (F : m →ᵐ n) [LawfulMonad m] [WPMonad n Pred EPred]
    [ExactWPMonad n Pred EPred] :
    @ExactWPMonad m Pred EPred _ _ _ (F.transportWPMonad (Pred := Pred) (EPred := EPred)) :=
  instExactWPMonadTransportWPMonadOf

end MonadHom

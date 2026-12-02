/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

/-!
# Bundled monads

`BundledMonad` packages a `Type u → Type v` constructor with a `Monad` instance. A bundled monad
can be stored inside inductive types (for example per-node monad decorations) where typeclass
inference is not available. This module is independent of `Interaction.TypeTree`.

## Main definitions

* `BundledMonad`: a monad constructor together with its `Monad` instance.
-/

public section

universe u v

set_option linter.checkUnivs false in
/-- Bundled monad: a monad constructor packaged as a structure for use inside `TypeTree` data. -/
-- `BundledMonad`'s two universes are the independent domain (`u`) and codomain (`v`) universes
-- of the packaged constructor `M : Type u → Type v`; kept separate for generality.
structure BundledMonad where
  /-- The underlying monad family. -/
  M : Type u → Type v
  /-- Witness that `M` has a `Monad` instance. -/
  inst : Monad M

instance BundledMonad.instMonad (bm : BundledMonad) : Monad bm.M := bm.inst

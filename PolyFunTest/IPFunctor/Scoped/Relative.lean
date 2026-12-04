/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.Relative

/-!
# Scoped terms as a relative monad

The first test states the relative monad of a binding signature whose sorts, constructors and
arguments live in three different universes. It fails if `ScopedContext.vars` stops lifting
variables to the universe of the terms. Through an ordinary import, `simp` computes the
unit at a variable and the extension at a substitution. The extension test fails if
`ScopedSignature.relativeMonad` is not reducible, and the unit test fails if
`ScopedContext.vars` is.
-/

@[expose] public section

namespace PolyFunTest.Scoped.Relative

open CategoryTheory IPFunctor IPFunctor.ScopedSignature

example {S : Type} (σ : ScopedSignature.{0, 1, 2} S) :
    RelativeMonad (ScopedContext S) (S → Type 2) ScopedContext.vars.{0, 2} :=
  σ.relativeMonad

variable {S : Type} {σ : ScopedSignature.{0, 1, 2} S} {Γ Δ : ScopedContext S} {a : S}

example (x : ScopedVar Γ a) : σ.relativeMonad.η a (ULift.up x) = Term.var x := by
  simp

example (θ : σ.Substitution Γ Δ) (t : σ.Term Γ a) :
    σ.relativeMonad.μ (substEquiv θ) a t = t.subst θ := by
  simp

end PolyFunTest.Scoped.Relative

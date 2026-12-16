/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.Interaction.Open.OpenTheory.Context

/-!
# Contexts of open systems through ordinary imports

The bodies of `Interaction.Open.OpenTheory.Frame.fill`,
`Interaction.Open.OpenTheory.Frame.residual`, `Interaction.Open.OpenTheory.Context.fill` and
`Interaction.Open.OpenTheory.Context.residual` are public, and the first examples evaluate them
by `rfl`.

The last examples are the uses of a consumer: closing a filled context is closing the system in
the hole against the residual environment, and emulation is preserved by a context of one frame,
which is the congruence of emulation under parallel composition.
-/

universe u

namespace PolyFunTest.ModuleAPI.OpenTheoryContext

open Interaction Interaction.Open

variable {T : OpenTheory.{u}}

/-! ## Public bodies -/

example {Δ₁ Δ₂ : PortBoundary} (W₂ : T.Obj Δ₂) (W : T.Obj Δ₁) :
    (OpenTheory.Frame.parLeft (T := T) W₂).fill W = T.par W W₂ :=
  rfl

example {Δ₁ Δ₂ : PortBoundary} (W₂ : T.Obj Δ₂) (K : T.Plug (PortBoundary.tensor Δ₁ Δ₂)) :
    (OpenTheory.Frame.parLeft (T := T) W₂).residual K = T.parContextLeft W₂ K :=
  rfl

example {a b c : OpenTheory.Hole T} (C : OpenTheory.Context a b) (fr : b ⟶ c)
    (W : T.Obj a.boundary) :
    OpenTheory.Context.fill (C.cons fr) W = OpenTheory.Frame.fill (T := T) fr (C.fill W) :=
  rfl

example {a b c : OpenTheory.Hole T} (C : OpenTheory.Context a b) (fr : b ⟶ c)
    (K : T.Plug c.boundary) :
    OpenTheory.Context.residual (C.cons fr) K =
      C.residual (OpenTheory.Frame.residual (T := T) fr K) :=
  rfl

/-! ## Closing and emulation -/

example [OpenTheory.HasPlugFactorization T] {a b : OpenTheory.Hole T}
    (C : OpenTheory.Context a b) (W : T.Obj a.boundary) (K : T.Plug b.boundary) :
    T.close (C.fill W) K = T.close W (C.residual K) :=
  C.close_fill W K

/-- The congruence of emulation under parallel composition is filling a context of one frame. -/
example [OpenTheory.IsLawfulPlug T] {Obs : Observation T} [Obs.RespectsFactorization]
    {Δ₁ Δ₂ : PortBoundary} {real ideal : T.Obj Δ₁} (h : Emulates real ideal Obs)
    (W₂ : T.Obj Δ₂) :
    Emulates (T.par real W₂) (T.par ideal W₂) Obs :=
  Emulates.fill (a := ⟨Δ₁⟩) (b := ⟨PortBoundary.tensor Δ₁ Δ₂⟩)
    (Quiver.Path.nil.cons (OpenTheory.Frame.parLeft W₂)) h

end PolyFunTest.ModuleAPI.OpenTheoryContext

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Emulates
public import Mathlib.Combinatorics.Quiver.Path

/-!
# Contexts of open systems

A frame of an open theory `T` is one composition step around a hole: adapting the boundary of
the hole, placing a fixed system beside it, or wiring a fixed system to it. A context is a path of
frames from the boundary of the hole to the boundary of the whole, as a `Quiver.Path` in the
quiver whose vertices are the boundaries of `T` (`OpenTheory.Hole`) and whose arrows are the
frames. Filling the hole with a system gives a system of the outer boundary.

Each frame turns an environment of the whole into an environment of the hole: the residual
context formers `OpenTheory.parContextLeft`, `OpenTheory.wireContextLeft` and their right forms,
and the swapped adaptation for a boundary morphism. Closing a filled context against an
environment is closing the system in the hole against the residual environment, and contextual
emulation is preserved by filling any context.

## Main definitions

* `Interaction.Open.OpenTheory.Frame`: one composition step around a hole.
* `Interaction.Open.OpenTheory.Context`: a path of frames.
* `Interaction.Open.OpenTheory.Context.fill`: fill the hole of a context.
* `Interaction.Open.OpenTheory.Context.residual`: the environment of the hole, from an
  environment of the whole.

## Main statements

* `Interaction.Open.OpenTheory.Context.close_fill`: in a theory with plug factorization, closing
  a filled context is closing the system in the hole against the residual environment.
* `Interaction.Open.OpenTheory.Context.rel_close_fill`: the same up to an observation that
  respects factorization, in a theory with lawful plugging.
* `Interaction.Open.Emulates.fill`: contextual emulation is preserved by filling any context.
-/

public section

universe u

namespace Interaction
namespace Open
namespace OpenTheory

variable (T : OpenTheory.{u})

/-! ## Frames -/

/-- One composition step of `T` around a hole of boundary `Δ`, inside a system of boundary
`Δ'`. -/
inductive Frame : PortBoundary → PortBoundary → Type (max u 1)
  /-- Adapt the boundary of the hole along a boundary morphism. -/
  | map {Δ₁ Δ₂ : PortBoundary} (f : PortBoundary.Hom Δ₁ Δ₂) : Frame Δ₁ Δ₂
  /-- The hole on the left of a parallel composition. -/
  | parLeft {Δ₁ Δ₂ : PortBoundary} (W₂ : T.Obj Δ₂) : Frame Δ₁ (PortBoundary.tensor Δ₁ Δ₂)
  /-- The hole on the right of a parallel composition. -/
  | parRight {Δ₁ Δ₂ : PortBoundary} (W₁ : T.Obj Δ₁) : Frame Δ₂ (PortBoundary.tensor Δ₁ Δ₂)
  /-- The hole on the left of a wiring. -/
  | wireLeft {Δ₁ Γ Δ₂ : PortBoundary}
      (W₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)) :
      Frame (PortBoundary.tensor Δ₁ Γ) (PortBoundary.tensor Δ₁ Δ₂)
  /-- The hole on the right of a wiring. -/
  | wireRight {Δ₁ Γ Δ₂ : PortBoundary} (W₁ : T.Obj (PortBoundary.tensor Δ₁ Γ)) :
      Frame (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂) (PortBoundary.tensor Δ₁ Δ₂)

variable {T}

namespace Frame

/-- Fill the hole of a frame. -/
@[expose]
def fill : {Δ Δ' : PortBoundary} → Frame T Δ Δ' → T.Obj Δ → T.Obj Δ'
  | _, _, .map f, W => T.map f W
  | _, _, .parLeft W₂, W => T.par W W₂
  | _, _, .parRight W₁, W => T.par W₁ W
  | _, _, .wireLeft W₂, W => T.wire W W₂
  | _, _, .wireRight W₁, W => T.wire W₁ W

/-- The environment of the hole of a frame, from an environment of the whole. -/
@[expose]
def residual : {Δ Δ' : PortBoundary} → Frame T Δ Δ' → T.Plug Δ' → T.Plug Δ
  | _, _, .map f, K => T.map (PortBoundary.Hom.swap f) K
  | _, _, .parLeft W₂, K => T.parContextLeft W₂ K
  | _, _, .parRight W₁, K => T.parContextRight W₁ K
  | _, _, .wireLeft W₂, K => T.wireContextLeft W₂ K
  | _, _, .wireRight W₁, K => T.wireContextRight W₁ K

/-- Closing a filled frame is closing the system in the hole against the residual
environment. -/
theorem close_fill [HasPlugFactorization T] {Δ Δ' : PortBoundary} :
    (fr : Frame T Δ Δ') → (W : T.Obj Δ) → (K : T.Plug Δ') →
    T.close (fr.fill W) K = T.close W (fr.residual K)
  | .map f, W, K => map_plug f W K
  | .parLeft W₂, W, K => close_par_left W W₂ K
  | .parRight W₁, W, K => close_par_right W₁ W K
  | .wireLeft W₂, W, K => close_wire_left W W₂ K
  | .wireRight W₁, W, K => close_wire_right W₁ W K

/-- The observational form of `Frame.close_fill`. -/
theorem rel_close_fill [IsLawfulPlug T] {Obs : Observation T} [Obs.RespectsFactorization]
    {Δ Δ' : PortBoundary} :
    (fr : Frame T Δ Δ') → (W : T.Obj Δ) → (K : T.Plug Δ') →
    Obs.rel (T.close (fr.fill W) K) (T.close W (fr.residual K))
  | .map f, W, K => by
    change Obs.rel (T.plug (T.map f W) K) (T.plug W (T.map (PortBoundary.Hom.swap f) K))
    rw [map_plug]
    exact Obs.equiv.refl _
  | .parLeft W₂, W, K => Observation.RespectsFactorization.close_par_left W W₂ K
  | .parRight W₁, W, K => Observation.RespectsFactorization.close_par_right W₁ W K
  | .wireLeft W₂, W, K => Observation.RespectsFactorization.close_wire_left W W₂ K
  | .wireRight W₁, W, K => Observation.RespectsFactorization.close_wire_right W₁ W K

end Frame

/-! ## Contexts -/

/-- A boundary of `T`, as a vertex of the quiver whose arrows are the frames of `T`. -/
structure Hole (T : OpenTheory.{u}) where
  /-- The boundary. -/
  boundary : PortBoundary

instance : Quiver (Hole T) := ⟨fun Δ Δ' => Frame T Δ.boundary Δ'.boundary⟩

/-- A context of `T` with a hole at `a` inside a whole at `b`: a path of frames from the hole
outwards. -/
abbrev Context (a b : Hole T) : Type (max u 1) := Quiver.Path a b

namespace Context

/-- Fill the hole of a context, innermost frame first. -/
@[expose]
def fill {a : Hole T} : {b : Hole T} → Context a b → T.Obj a.boundary → T.Obj b.boundary
  | _, .nil, W => W
  | _, .cons C fr, W => Frame.fill (T := T) fr (fill C W)

/-- The environment of the hole of a context, from an environment of the whole, outermost frame
first. -/
@[expose]
def residual {a : Hole T} : {b : Hole T} → Context a b → T.Plug b.boundary → T.Plug a.boundary
  | _, .nil, K => K
  | _, .cons C fr, K => residual C (Frame.residual (T := T) fr K)

@[simp]
theorem fill_nil {a : Hole T} (W : T.Obj a.boundary) :
    fill (Quiver.Path.nil : Context a a) W = W := rfl

@[simp]
theorem fill_cons {a b c : Hole T} (C : Context a b) (fr : b ⟶ c) (W : T.Obj a.boundary) :
    fill (C.cons fr) W = Frame.fill (T := T) fr (C.fill W) := rfl

/-- Filling a composite context fills the inner one first. -/
theorem fill_comp {a b : Hole T} (C : Context a b) :
    {c : Hole T} → (D : Context b c) → (W : T.Obj a.boundary) →
    fill (C.comp D) W = D.fill (C.fill W)
  | _, .nil, _ => rfl
  | _, .cons D fr, W => congrArg (Frame.fill (T := T) fr) (fill_comp C D W)

/-- The residual of a composite context takes the outer residual first. -/
theorem residual_comp {a b : Hole T} (C : Context a b) :
    {c : Hole T} → (D : Context b c) → (K : T.Plug c.boundary) →
    residual (C.comp D) K = C.residual (D.residual K)
  | _, .nil, _ => rfl
  | _, .cons D fr, K => residual_comp C D (Frame.residual (T := T) fr K)

/-- In a theory with plug factorization, closing a filled context is closing the system in the
hole against the residual environment. -/
theorem close_fill [HasPlugFactorization T] {a : Hole T} :
    {b : Hole T} → (C : Context a b) → (W : T.Obj a.boundary) → (K : T.Plug b.boundary) →
    T.close (C.fill W) K = T.close W (C.residual K)
  | _, .nil, _, _ => rfl
  | _, .cons C fr, W, K =>
    (Frame.close_fill (T := T) fr (fill C W) K).trans (close_fill C W _)

/-- Up to an observation that respects factorization, in a theory with lawful plugging, closing a
filled context is closing the system in the hole against the residual environment. -/
theorem rel_close_fill [IsLawfulPlug T] {Obs : Observation T} [Obs.RespectsFactorization]
    {a : Hole T} :
    {b : Hole T} → (C : Context a b) → (W : T.Obj a.boundary) → (K : T.Plug b.boundary) →
    Obs.rel (T.close (C.fill W) K) (T.close W (C.residual K))
  | _, .nil, _, _ => Obs.equiv.refl _
  | _, .cons C fr, W, K =>
    Obs.equiv.trans (Frame.rel_close_fill (T := T) fr (fill C W) K) (rel_close_fill C W _)

end Context

end OpenTheory

/-! ## Emulation in a context -/

variable {T : OpenTheory.{u}}

/-- Contextual emulation is preserved by filling any context. -/
theorem Emulates.fill [OpenTheory.IsLawfulPlug T] {Obs : Observation T}
    [Obs.RespectsFactorization] {a b : OpenTheory.Hole T} (C : OpenTheory.Context a b)
    {real ideal : T.Obj a.boundary} (h : Emulates real ideal Obs) :
    Emulates (C.fill real) (C.fill ideal) Obs :=
  ⟨fun K => Obs.equiv.trans (C.rel_close_fill real K)
    (Obs.equiv.trans (h.compare _) (Obs.equiv.symm (C.rel_close_fill ideal K)))⟩

end Open
end Interaction

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Emulates

/-!
# Graded indistinguishability of open systems

`Indist T M` is a family of relations `I.Rel ε` on the open systems of `T`, one at each
boundary, indexed by a grade `ε : M`. The grade bounds how far apart two related systems
may be. Grade `0` relates every system to itself, each relation is symmetric, grades add
along a chain, and raising the grade keeps two systems related. A perfect or asymptotic
equivalence ignores the grade. A bound `ε` on a distinguishing advantage is the graded
case: closing a chain of two steps costs `ε₁ + ε₂`.

The closure properties are three `Prop` classes, each keeping the grade unchanged:

* `Indist.IsMapClosed`: adapting both systems along one boundary morphism;
* `Indist.IsParClosed`: placing the same system beside both;
* `Indist.IsWireClosed`: wiring the same system onto both.

Together they are the boundary-indexed form of Definition III.3 of *UC, Categorically*
(FKKKW26 in `REFERENCES.md`), an equivalence on states that respects sequential and
parallel composition: `wire` and `map` give the sequential condition and `par` the
parallel one. `Indist.par_compose` and `Indist.wire_compose` derive the paper's two-sided
form, where both components change and the grades add. Read as a distance, the classes
say that composing with a fixed system does not increase it.

The closure properties are classes rather than structure fields because the theorems
built on `Indist` use different subsets of them. The converter theorems in
`PolyFun.Interaction.Open.Converter` use wire closure for the dummy-adversary step,
transitivity and composition, map closure for invariance under boundary maps, and no
`par` closure at all. Each theorem takes only the classes its proof uses. The structure
itself asks only for `0`, `+` and `≤` on the grades.

`Indist.ofObservation Obs` is contextual emulation `Emulates · · Obs` at every grade. It
is map-closed when `plug` is natural (`OpenTheory.IsLawfulPlug`), and par- and wire-closed
when `Obs` respects factorization. A graded relation, such as a bound on distinguishing
advantage, comes with its own closure proofs. `Indist.ofEmulatesObs`, in
`PolyFun/Interaction/Open/EmulatesObsIndist.lean`, is such an instance: it reads test-boundary
emulation as an `Indist T ℝ≥0∞`.

## Main definitions

* `Interaction.Open.Indist`: a graded indistinguishability relation on open systems.
* `Interaction.Open.Indist.IsMapClosed`, `Interaction.Open.Indist.IsParClosed` and
  `Interaction.Open.Indist.IsWireClosed`: closure under `map`, `par` and `wire` at the same
  grade.
* `Interaction.Open.Indist.ofObservation`: contextual emulation at every grade.

## Main statements

* `Interaction.Open.Indist.par_compose`: if `I` is closed under parallel composition,
  replacing both components adds their grades.
* `Interaction.Open.Indist.wire_compose`: if `I` is closed under wiring, replacing both
  factors adds their grades.

## References

Farshim, Karvonen, Knispel, Kohlweiss and Wadler [FKKKW26]; see `REFERENCES.md`.
-/

public section

universe u v

namespace Interaction
namespace Open

/--
`Indist T M` is a grade-indexed indistinguishability relation on the open systems of `T`.
`I.Rel ε W₁ W₂` says that `W₁` and `W₂`, which expose the same boundary, are
indistinguishable up to grade `ε`.

The fields make `I.Rel` a graded pseudometric relation at each boundary: reflexive at
grade `0`, symmetric, transitive with grades adding, and monotone in the grade. Closure
under the operations of `T` is stated by the classes `Indist.IsMapClosed`,
`Indist.IsParClosed` and `Indist.IsWireClosed`.
-/
structure Indist (T : OpenTheory.{u}) (M : Type v) [Zero M] [Add M] [LE M] where
  /-- `Rel ε W₁ W₂`: `W₁` and `W₂` are indistinguishable up to grade `ε`. -/
  Rel : ∀ {Δ : PortBoundary}, M → T.Obj Δ → T.Obj Δ → Prop
  /-- Every system is indistinguishable from itself at grade `0`. -/
  refl : ∀ {Δ : PortBoundary} (W : T.Obj Δ), Rel 0 W W
  /-- Indistinguishability at each grade is symmetric. -/
  symm : ∀ {Δ : PortBoundary} {ε : M} {W₁ W₂ : T.Obj Δ}, Rel ε W₁ W₂ → Rel ε W₂ W₁
  /-- Grades add along a chain. -/
  trans : ∀ {Δ : PortBoundary} {ε₁ ε₂ : M} {W₁ W₂ W₃ : T.Obj Δ},
    Rel ε₁ W₁ W₂ → Rel ε₂ W₂ W₃ → Rel (ε₁ + ε₂) W₁ W₃
  /-- Raising the grade keeps two systems related. -/
  mono : ∀ {Δ : PortBoundary} {ε ε' : M} {W₁ W₂ : T.Obj Δ},
    ε ≤ ε' → Rel ε W₁ W₂ → Rel ε' W₁ W₂

namespace Indist

variable {T : OpenTheory.{u}} {M : Type v} [Zero M] [Add M] [LE M]

/-! ## Closure under composition -/

/-- `I.IsMapClosed`: adapting two related systems along the same boundary morphism keeps
them related at the same grade. -/
class IsMapClosed (I : Indist T M) : Prop where
  /-- Boundary adaptation keeps the grade. -/
  map : ∀ {Δ₁ Δ₂ : PortBoundary} (f : PortBoundary.Hom Δ₁ Δ₂) {ε : M} {W₁ W₂ : T.Obj Δ₁},
    I.Rel ε W₁ W₂ → I.Rel ε (T.map f W₁) (T.map f W₂)

/-- `I.IsParClosed`: placing the same system beside two related systems keeps them related
at the same grade. -/
class IsParClosed (I : Indist T M) : Prop where
  /-- Replacing the left component of a `par` keeps the grade. -/
  par_left : ∀ {Δ₁ Δ₂ : PortBoundary} {ε : M} {W₁ W₁' : T.Obj Δ₁},
    I.Rel ε W₁ W₁' → ∀ W₂ : T.Obj Δ₂, I.Rel ε (T.par W₁ W₂) (T.par W₁' W₂)
  /-- Replacing the right component of a `par` keeps the grade. -/
  par_right : ∀ {Δ₁ Δ₂ : PortBoundary} (W₁ : T.Obj Δ₁) {ε : M} {W₂ W₂' : T.Obj Δ₂},
    I.Rel ε W₂ W₂' → I.Rel ε (T.par W₁ W₂) (T.par W₁ W₂')

/-- `I.IsWireClosed`: wiring the same system onto two related systems keeps them related at
the same grade. -/
class IsWireClosed (I : Indist T M) : Prop where
  /-- Replacing the left factor of a `wire` keeps the grade. -/
  wire_left : ∀ {Δ₁ Γ Δ₂ : PortBoundary} {ε : M}
    {W₁ W₁' : T.Obj (PortBoundary.tensor Δ₁ Γ)},
    I.Rel ε W₁ W₁' → ∀ W₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂),
      I.Rel ε (T.wire W₁ W₂) (T.wire W₁' W₂)
  /-- Replacing the right factor of a `wire` keeps the grade. -/
  wire_right : ∀ {Δ₁ Γ Δ₂ : PortBoundary} (W₁ : T.Obj (PortBoundary.tensor Δ₁ Γ)) {ε : M}
    {W₂ W₂' : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)},
    I.Rel ε W₂ W₂' → I.Rel ε (T.wire W₁ W₂) (T.wire W₁ W₂')

/-- Replacing both components of a `par` adds their grades: the two-sided parallel
condition of Definition III.3. -/
theorem par_compose {I : Indist T M} [I.IsParClosed] {Δ₁ Δ₂ : PortBoundary} {ε₁ ε₂ : M}
    {W₁ W₁' : T.Obj Δ₁} {W₂ W₂' : T.Obj Δ₂} (h₁ : I.Rel ε₁ W₁ W₁') (h₂ : I.Rel ε₂ W₂ W₂') :
    I.Rel (ε₁ + ε₂) (T.par W₁ W₂) (T.par W₁' W₂') :=
  I.trans (IsParClosed.par_left h₁ W₂) (IsParClosed.par_right W₁' h₂)

/-- Replacing both factors of a `wire` adds their grades. -/
theorem wire_compose {I : Indist T M} [I.IsWireClosed] {Δ₁ Γ Δ₂ : PortBoundary} {ε₁ ε₂ : M}
    {W₁ W₁' : T.Obj (PortBoundary.tensor Δ₁ Γ)}
    {W₂ W₂' : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)}
    (h₁ : I.Rel ε₁ W₁ W₁') (h₂ : I.Rel ε₂ W₂ W₂') :
    I.Rel (ε₁ + ε₂) (T.wire W₁ W₂) (T.wire W₁' W₂') :=
  I.trans (IsWireClosed.wire_left h₁ W₂) (IsWireClosed.wire_right W₁' h₂)

/-! ## Contextual emulation as indistinguishability -/

/-- Contextual emulation under `Obs` at every grade: `W₁` and `W₂` are related at any grade
when every context closes them to `Obs`-related systems. -/
def ofObservation (Obs : Observation T) : Indist T M where
  Rel _ W₁ W₂ := Emulates W₁ W₂ Obs
  refl W := Emulates.refl Obs W
  symm h := Emulates.symm h
  trans h₁ h₂ := Emulates.trans h₁ h₂
  mono _ h := h

@[simp]
theorem ofObservation_rel {Obs : Observation T} {Δ : PortBoundary} {ε : M}
    {W₁ W₂ : T.Obj Δ} :
    (ofObservation (M := M) Obs).Rel ε W₁ W₂ ↔ Emulates W₁ W₂ Obs :=
  ⟨id, id⟩

/-- Contextual emulation is map-closed when `plug` is natural in the boundary. -/
instance isMapClosed_ofObservation [OpenTheory.IsLawfulPlug T] (Obs : Observation T) :
    (ofObservation (M := M) Obs).IsMapClosed where
  map f _ _ _ h := Emulates.map_invariance f h

/-- Contextual emulation is par-closed at an observation that respects factorization. -/
instance isParClosed_ofObservation (Obs : Observation T) [Obs.RespectsFactorization] :
    (ofObservation (M := M) Obs).IsParClosed where
  par_left h W₂ := Emulates.par_left h W₂
  par_right W₁ _ _ _ h := Emulates.par_right W₁ h

/-- Contextual emulation is wire-closed at an observation that respects factorization. -/
instance isWireClosed_ofObservation (Obs : Observation T) [Obs.RespectsFactorization] :
    (ofObservation (M := M) Obs).IsWireClosed where
  wire_left h W₂ := Emulates.wire_left h W₂
  wire_right W₁ _ _ _ h := Emulates.wire_right W₁ h

end Indist

end Open
end Interaction

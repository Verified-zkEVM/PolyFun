/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.EmulatesObs
public import PolyFun.Interaction.Open.Indist

/-!
# Test-boundary emulation as graded indistinguishability

`Indist.ofEmulatesObs D obs` reads `EmulatesObs D obs` (emulation at a test boundary `Ω`, with
grades in `ℝ≥0∞`) as an `Indist T ℝ≥0∞`. Its closure classes come from the composition
theorems of `EmulatesObs`:

* `IsMapClosed` under `OpenTheory.HasUnit T` and `OpenTheory.TestFactorization T Ω`;
* `IsParClosed` in a monoidal theory under `TestFactorization`;
* `IsWireClosed` in a traced theory under `TestFactorization`.

Every theorem stated over `Indist` then applies to test-boundary emulation. In particular the
converter theorems of `PolyFun.Interaction.Open.Converter` (the dummy-adversary step,
transitivity with grades adding, and composition along the honest boundary) hold for it at a
grade `ε : ℝ≥0∞`.

## Main definitions

* `Interaction.Open.Indist.ofEmulatesObs`: test-boundary emulation as an `Indist T ℝ≥0∞`.
* `Interaction.Open.Indist.isMapClosed_ofEmulatesObs`,
  `Interaction.Open.Indist.isParClosed_ofEmulatesObs` and
  `Interaction.Open.Indist.isWireClosed_ofEmulatesObs`: its three closure instances.
-/

public section

open scoped ENNReal

universe u

namespace Interaction
namespace Open
namespace Indist

variable {T : OpenTheory.{u}} {Ω : PortBoundary} {X : Type*}

/-- Emulation at the test boundary `Ω`, read through `obs` and measured by `D`, as an
indistinguishability graded in `ℝ≥0∞`. -/
def ofEmulatesObs [OpenTheory.HasUnit T] (D : ObsDist X) (obs : T.Obj Ω → X) :
    Indist T ℝ≥0∞ where
  Rel ε W₁ W₂ := EmulatesObs D obs ε W₁ W₂
  refl W := EmulatesObs.refl W
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  mono hε h := h.mono hε

@[simp]
theorem ofEmulatesObs_rel [OpenTheory.HasUnit T] {D : ObsDist X} {obs : T.Obj Ω → X}
    {Δ : PortBoundary} {ε : ℝ≥0∞} {W₁ W₂ : T.Obj Δ} :
    (ofEmulatesObs D obs).Rel ε W₁ W₂ ↔ EmulatesObs D obs ε W₁ W₂ :=
  Iff.rfl

/-- Test-boundary emulation is map-closed when tests of `map` composites factor. -/
instance isMapClosed_ofEmulatesObs [OpenTheory.HasUnit T] [OpenTheory.TestFactorization T Ω]
    (D : ObsDist X) (obs : T.Obj Ω → X) : (ofEmulatesObs D obs).IsMapClosed where
  map f _ _ _ h := EmulatesObs.map f h

/-- Test-boundary emulation is par-closed in a monoidal theory when tests factor. -/
instance isParClosed_ofEmulatesObs [OpenTheory.IsMonoidal T] [OpenTheory.TestFactorization T Ω]
    (D : ObsDist X) (obs : T.Obj Ω → X) : (ofEmulatesObs D obs).IsParClosed where
  par_left h W₂ := EmulatesObs.par_left h W₂
  par_right W₁ _ _ _ h := EmulatesObs.par_right W₁ h

/-- Test-boundary emulation is wire-closed in a traced theory when tests factor. -/
instance isWireClosed_ofEmulatesObs [OpenTheory.IsTraced T] [OpenTheory.TestFactorization T Ω]
    (D : ObsDist X) (obs : T.Obj Ω → X) : (ofEmulatesObs D obs).IsWireClosed where
  wire_left h W₂ := EmulatesObs.wire_left h W₂
  wire_right W₁ _ _ _ h := EmulatesObs.wire_right W₁ h

end Indist
end Open
end Interaction

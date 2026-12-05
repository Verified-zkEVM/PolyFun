/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.SecureEmulation

/-!
# Emulation in the presence of a global subroutine

A *global* resource is one that both a protocol and the surrounding world may
use: a shared clock, a common reference string, a global PKI. Following
Farshim–Karvonen–Knispel–Kohlweiss–Wadler, *UC, Categorically* ([FKKKW26],
Definition III.13), define secure emulation with a global resource
by first composing both resources with the same global resource. This module
provides that construction for PolyFun's context-transformer judgment as
`SecurelyEmulatesWithGlobal`. It also provides the stronger, symmetric
`EmulatesWithGlobal` judgment obtained by using unconditional `Emulates`.

`OpenTheory.withGlobal` forms that composite: the protocol exposes an honest
face `Δ` and a subroutine face `Γ`; the global resource consumes `Γ` and
exposes its remaining world-facing boundary `E`. The paper's
`(id ⊗ r) ∘ γ` composite is stated here in the wire-composed form native to
`OpenTheory`; the strict compact-closed reassociation between the two
presentations is not asserted.

Relativized variants restrict the closing contexts to a `SubTheory` and
additionally require the wired-in systems to be allowed, mirroring
`EmulatesWithin`.

## Main definitions

* `Interaction.Open.OpenTheory.withGlobal`: wires a global resource onto the subroutine face of
  an open system.
* `Interaction.Open.EmulatesWithGlobal`: unconditional emulation of the two composites with the
  same global resource.
* `Interaction.Open.SecurelyEmulatesWithGlobal`: secure emulation of the two composites, the
  context-transformer counterpart of Definition III.13.
* `Interaction.Open.EmulatesWithGlobalWithin`: `EmulatesWithGlobal` against the contexts allowed
  by a sub-theory.

## Main statements

* `Interaction.Open.Emulates.toEmulatesWithGlobal`: for an observation that respects
  factorization, emulation without a global resource still holds after both sides share any
  global resource.
* `Interaction.Open.EmulatesWithGlobal.congr_global`: replacing the global resource by one that
  emulates it preserves the judgment.
* `Interaction.Open.EmulatesWithGlobal.wire_outer`: an outer protocol wired onto the honest face
  preserves emulation with a global resource.
* `Interaction.Open.EmulatesWithGlobalWithin.wire_outer`: the relativized form, for an allowed
  outer protocol.

## Implementation notes

The wire composition suite of `Emulates` proves outer composition for the stronger
`EmulatesWithGlobal` premise (`EmulatesWithGlobal.wire_outer`). This has the shape of the
paper's universal composition theorem with global subroutines for static systems, but it is
not Theorem III.14: moving an arbitrary context-transformer simulator across `wire` requires a
structural simulator representation. `ConvEmulatesWithGlobal.wire_outer` in
`PolyFun.Interaction.Open.Converter` proves the shape of Theorem III.14 for
converter emulation, where the simulator is an open system on the backdoor.

## References

Farshim, Karvonen, Knispel, Kohlweiss and Wadler [FKKKW26]; see `REFERENCES.md`.
-/

public section

universe u

namespace Interaction
namespace Open

variable {T : OpenTheory.{u}}

/-! ## The global-resource composite -/

/-- Wire a global resource `G` onto the subroutine face `Γ` of an open system.
The result exposes the system's honest face `Δ` together with the global
resource's world-facing boundary `E`. -/
def OpenTheory.withGlobal {Δ Γ E : PortBoundary}
    (W : T.Obj (PortBoundary.tensor Δ Γ))
    (G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)) :
    T.Obj (PortBoundary.tensor Δ E) :=
  T.wire W G

/-- `EmulatesWithGlobal G real ideal Obs` says `real` emulates `ideal` in the
presence of the shared global resource `G`: the two `G`-composites are
contextually indistinguishable under `Obs`.

This is the unconditional-equivalence analogue of the paper's Definition
III.13. For its directional context-transformer counterpart, use
`SecurelyEmulatesWithGlobal`. -/
def EmulatesWithGlobal {Δ Γ E : PortBoundary}
    (G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E))
    (real ideal : T.Obj (PortBoundary.tensor Δ Γ)) (Obs : Observation T) : Prop :=
  Emulates (T.withGlobal real G) (T.withGlobal ideal G) Obs

/-- Directional secure emulation after composing both sides with the same
global resource. This is PolyFun's context-transformer counterpart of
Definition III.13 of *UC, Categorically*; no claim is made that the
`OpenTheory` objects are the paper's resource category. -/
def SecurelyEmulatesWithGlobal {Δ Γ E : PortBoundary}
    (G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E))
    (real ideal : T.Obj (PortBoundary.tensor Δ Γ)) (Obs : Observation T) : Prop :=
  SecurelyEmulates (T.withGlobal real G) (T.withGlobal ideal G) Obs

namespace EmulatesWithGlobal

variable {Δ Γ E : PortBoundary} {Obs : Observation T}
  {G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)}

/-- Every open system emulates itself in the presence of any global resource. -/
theorem refl (G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E))
    (Obs : Observation T) (W : T.Obj (PortBoundary.tensor Δ Γ)) :
    EmulatesWithGlobal G W W Obs :=
  Emulates.refl Obs (T.withGlobal W G)

/-- Emulation with a global resource is symmetric. -/
theorem symm {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    (h : EmulatesWithGlobal G real ideal Obs) : EmulatesWithGlobal G ideal real Obs :=
  Emulates.symm h

/-- Emulation with a global resource composes transitively. -/
theorem trans {W₁ W₂ W₃ : T.Obj (PortBoundary.tensor Δ Γ)}
    (h₁₂ : EmulatesWithGlobal G W₁ W₂ Obs) (h₂₃ : EmulatesWithGlobal G W₂ W₃ Obs) :
    EmulatesWithGlobal G W₁ W₃ Obs :=
  Emulates.trans h₁₂ h₂₃

end EmulatesWithGlobal

/-- Unconditional emulation survives sharing any global resource: wiring the
same `G` onto both sides preserves emulation. -/
theorem Emulates.toEmulatesWithGlobal {Δ Γ E : PortBoundary} {Obs : Observation T}
    [Obs.RespectsFactorization] {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    (h : Emulates real ideal Obs)
    (G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)) :
    EmulatesWithGlobal G real ideal Obs :=
  h.wire_left G

/-- Unconditional equivalence with a global resource supplies directional
secure emulation through the identity simulator. -/
theorem EmulatesWithGlobal.toSecurelyEmulatesWithGlobal
    {Δ Γ E : PortBoundary} {Obs : Observation T}
    {G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)}
    {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    (h : EmulatesWithGlobal G real ideal Obs) :
    SecurelyEmulatesWithGlobal G real ideal Obs :=
  h.toSecurelyEmulates

namespace EmulatesWithGlobal

variable {Δ Γ E : PortBoundary} {Obs : Observation T}
  {G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)}

/-- Replacing the global resource by one that emulates it preserves emulation
with a global resource. -/
theorem congr_global [Obs.RespectsFactorization]
    {G' : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)}
    {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    (hG : Emulates G G' Obs) (h : EmulatesWithGlobal G real ideal Obs) :
    EmulatesWithGlobal G' real ideal Obs :=
  Emulates.trans (Emulates.wire_right real hG.symm)
    (Emulates.trans h (Emulates.wire_right ideal hG))

/-- Outer composition for unconditional equivalence with a global resource.
This has the shape of the paper's universal composition theorem with global
subroutines for static systems, but assumes the stronger
`EmulatesWithGlobal` relation; it does not establish Theorem III.14 for
`SecurelyEmulatesWithGlobal`. -/
theorem wire_outer [Obs.RespectsFactorization] {Δ' : PortBoundary}
    {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    (ρ : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ)))
    (h : EmulatesWithGlobal G real ideal Obs) :
    Emulates
      (T.wire (Γ := PortBoundary.swap Δ) ρ (T.withGlobal real G))
      (T.wire (Γ := PortBoundary.swap Δ) ρ (T.withGlobal ideal G)) Obs :=
  Emulates.wire_right (Γ := PortBoundary.swap Δ) ρ h

/-- Simultaneously replace the outer protocol and the `G`-hybrid: the combined
form of `wire_outer` and outer-protocol emulation. -/
theorem wire_compose_outer [Obs.RespectsFactorization] {Δ' : PortBoundary}
    {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    {ρ ρ' : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ))}
    (houter : Emulates ρ ρ' Obs) (h : EmulatesWithGlobal G real ideal Obs) :
    Emulates
      (T.wire (Γ := PortBoundary.swap Δ) ρ (T.withGlobal real G))
      (T.wire (Γ := PortBoundary.swap Δ) ρ' (T.withGlobal ideal G)) Obs :=
  Emulates.wire_compose (Γ := PortBoundary.swap Δ) houter h

end EmulatesWithGlobal

/-! ## Relativized variants -/

/-- Emulation with a global resource against the contexts allowed by a
sub-theory `D`: the relativization of `EmulatesWithGlobal`, mirroring
`EmulatesWithin`. -/
def EmulatesWithGlobalWithin (D : SubTheory T) {Δ Γ E : PortBoundary}
    (G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E))
    (real ideal : T.Obj (PortBoundary.tensor Δ Γ)) (Obs : Observation T) : Prop :=
  EmulatesWithin D (T.withGlobal real G) (T.withGlobal ideal G) Obs

/-- Relativized emulation survives sharing an *allowed* global resource. -/
theorem EmulatesWithin.toEmulatesWithGlobalWithin {D : SubTheory T}
    {Δ Γ E : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    (h : EmulatesWithin D real ideal Obs)
    {G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)} (hG : D.mem G) :
    EmulatesWithGlobalWithin D G real ideal Obs :=
  h.wire_left hG

/-- Relativized universal composition with global subroutines: an *allowed*
outer protocol wired onto the honest face of the `G`-composite preserves
relativized emulation. -/
theorem EmulatesWithGlobalWithin.wire_outer {D : SubTheory T}
    {Δ Γ E Δ' : PortBoundary} {Obs : Observation T} [Obs.RespectsFactorization]
    {G : T.Obj (PortBoundary.tensor (PortBoundary.swap Γ) E)}
    {real ideal : T.Obj (PortBoundary.tensor Δ Γ)}
    {ρ : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ))} (hρ : D.mem ρ)
    (h : EmulatesWithGlobalWithin D G real ideal Obs) :
    EmulatesWithin D
      (T.wire (Γ := PortBoundary.swap Δ) ρ (T.withGlobal real G))
      (T.wire (Γ := PortBoundary.swap Δ) ρ (T.withGlobal ideal G)) Obs :=
  EmulatesWithin.wire_right (Γ := PortBoundary.swap Δ) hρ h

end Open
end Interaction

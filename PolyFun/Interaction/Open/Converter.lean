/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Indist
public import PolyFun.Interaction.Open.SecureEmulation
-- import all: unfolds `UCSecure`
import all PolyFun.Interaction.Open.Emulates

/-!
# Converter emulation

A system `real : T.Obj (tensor Δ B)` exposes an honest boundary `Δ`, used by the
environment and by protocols built on it, and a backdoor `B`, used by the adversary. An
ideal system `ideal : T.Obj (tensor Δ B')` may expose a different backdoor `B'`. A
*converter* from `B'` to `B` is an open system `S : T.Obj (tensor (swap B') B)`. Wiring it
onto the backdoor of the ideal system gives `T.wire ideal S : T.Obj (tensor Δ B)`, which has
the boundary of the real system. The converter is the simulator: it translates the ideal
backdoor into the real one and never touches the honest boundary. An adversary is an open
system `A : T.Obj (tensor (swap B) E)` attached to the real backdoor by `T.wire real A`.

For a graded indistinguishability `I : Indist T M`:

* `ConvEmulatesVia I ε real ideal S`: `real` and `T.wire ideal S` are `I`-related at grade `ε`.
* `ConvEmulates I ε real ideal`: some converter `S` does this.
* `SecureEmulation I ε real ideal`: for every adversary `A`, the system `T.wire real A`
  converter-emulates `ideal`, so some simulator `S'` relates `T.wire real A` to
  `T.wire ideal S'`. This is the quantifier order, for every adversary some simulator, of
  Definition III.4 of *UC, Categorically* (FKKKW26 in `REFERENCES.md`), stated for two
  resources rather than for a protocol between them.

This is also the shape of a construction in the constructive cryptography of Maurer and
Renner (MR11): a converter attached to the ideal resource's adversary interface makes it
indistinguishable from the real resource.

## Main definitions

* `Interaction.Open.ConvEmulatesVia`: converter emulation through a named converter.
* `Interaction.Open.ConvEmulates`: converter emulation through some converter.
* `Interaction.Open.SecureEmulation`: for every adversary, some simulator on the ideal
  backdoor.
* `Interaction.Open.ConvEmulatesWithGlobal`: converter emulation after both systems share a
  global resource.

## Main statements

* `Interaction.Open.ConvEmulatesVia.wire_adversary`, the dummy-adversary step (Theorem III.7):
  a converter `S` for `real` gives the simulator `T.wire S A` for the adversary `A`. It needs
  `OpenTheory.IsTraced` for `wire_assoc` and wire closure of `I`.
* `Interaction.Open.ConvEmulatesVia.of_dummy`: in a compact closed theory the simulator for the
  dummy adversary `idWire B` is a converter. With wire closure,
  `Interaction.Open.convEmulates_iff_secureEmulation` follows.
* `Interaction.Open.ConvEmulatesVia.refl` (converter `idWire B`, grade `0`) and
  `Interaction.Open.ConvEmulatesVia.trans` (converter `T.wire S₂ S₁`, grades adding).
* `Interaction.Open.ConvEmulatesVia.map_left` and `Interaction.Open.ConvEmulates.map_left_iff`:
  invariance under boundary morphisms and equivalences of the honest boundary, with the
  converter unchanged. `Interaction.Open.ConvEmulatesVia.map_right`: an adaptation of the real
  backdoor is absorbed into the converter.
* `Interaction.Open.ConvEmulatesVia.wire_context`: a context wired onto the honest boundary
  keeps converter emulation at the same grade with the same converter. This is the universal
  composition theorem (Theorem III.12) for a protocol whose own backdoor, if any, stays on its
  honest side. `Interaction.Open.ConvEmulatesWithGlobal.wire_outer` is the same statement for a
  context that shares a global resource (Theorem III.14).
* `Interaction.Open.convEmulates_ofObservation_iff_ucSecure`: with equal backdoors, at an
  observation that respects factorization, converter emulation is `UCSecure` over the
  simulator space of converters.

## Implementation notes

Two results of the paper use an equation that the `OpenTheory` law ladder does not state.
No derivation of either from the laws of the ladder is given here.

* Parallel composition of converter emulations (Theorem III.11, parallel case). From
  `real₁ ≈ T.wire ideal₁ S₁` and `real₂ ≈ T.wire ideal₂ S₂`, par closure gives
  `T.par real₁ real₂ ≈ T.par (T.wire ideal₁ S₁) (T.wire ideal₂ S₂)` at grade `ε₁ + ε₂`.
  Reading the right side as a converter applied to `T.par ideal₁ ideal₂` uses the
  interchange law
  `m (T.par (T.wire W₁ V₁) (T.wire W₂ V₂)) = T.wire (m (T.par W₁ W₂)) (m (T.par V₁ V₂))`,
  where `m` is `T.map` along the middle-four equivalence
  `tensor (tensor A₁ B₁) (tensor A₂ B₂) ≃ tensor (tensor A₁ A₂) (tensor B₁ B₂)`.
  `map_wire` moves only maps of the form `Hom.tensor f₁ f₂` into a `wire`, while `m` mixes
  the two outer sides. In a traced monoidal category (JSV96) the counterpart of this law
  follows from the naturality, superposing and vanishing axioms; the ladder states
  superposing only for a `par`-shaped factor (`wire_par_superpose`).
* Composition with a protocol that has its own backdoor `Bρ`, regrouped into the
  adversary boundary `tensor Bρ B` (the general case of Theorem III.12, with simulator
  `id ⊗ S`). `ConvEmulatesVia.wire_context` keeps `Bρ` on the honest side. Moving it to
  the backdoor uses an equation that moves the associator of `tensor (tensor Δ' Bρ) B`,
  which also mixes the two outer sides of a `wire`, inside the `wire`.

`convEmulatesVia_ofObservation_iff` shows that at an observation that respects
factorization, the converter `S` acts on closing contexts as the transformer
`T.wireContextLeft S`. Thus, with equal backdoors, converter emulation is `UCSecure` over
the simulator space of converters (`convEmulates_ofObservation_iff_ucSecure`) and implies
`SecurelyEmulates`. The converse fails, because `SecurelyEmulates` lets the simulator
depend on the whole closing context. By `SecurelyEmulates.of_forall_exists_rel` it holds
for every real system as soon as contexts can reproduce every closed system against the
ideal. The test `PolyFunTest/Interaction/Open/ConverterExamples.lean` exhibits a lawful
compact closed theory and an observation where `SecurelyEmulates real ideal` holds and
`ConvEmulates real ideal` fails.

## References

Farshim, Karvonen, Knispel, Kohlweiss and Wadler [FKKKW26], Maurer and Renner [MR11], and
Joyal, Street and Verity [JSV96]; see `REFERENCES.md`.
-/

public section

universe u v

namespace Interaction
namespace Open

variable {T : OpenTheory.{u}} {M : Type v} [Zero M] [Add M] [LE M]

/-! ## The judgments -/

/-- `ConvEmulatesVia I ε real ideal S`: attaching the converter `S` to the backdoor of
`ideal` gives a system indistinguishable from `real` up to grade `ε`. -/
@[expose]
def ConvEmulatesVia (I : Indist T M) (ε : M) {Δ B B' : PortBoundary}
    (real : T.Obj (PortBoundary.tensor Δ B)) (ideal : T.Obj (PortBoundary.tensor Δ B'))
    (S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)) : Prop :=
  I.Rel ε real (T.wire ideal S)

/-- `ConvEmulates I ε real ideal`: some converter from the backdoor of `ideal` to the
backdoor of `real` makes `ideal` indistinguishable from `real` up to grade `ε`. -/
@[expose]
def ConvEmulates (I : Indist T M) (ε : M) {Δ B B' : PortBoundary}
    (real : T.Obj (PortBoundary.tensor Δ B)) (ideal : T.Obj (PortBoundary.tensor Δ B')) :
    Prop :=
  ∃ S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B), ConvEmulatesVia I ε real ideal S

/-- `SecureEmulation I ε real ideal`: for every adversary `A` on the backdoor of `real` there
is a simulator `S'` on the backdoor of `ideal` with `T.wire real A` and `T.wire ideal S'`
indistinguishable up to grade `ε`.

This differs from `SecurelyEmulates`, whose simulator transforms the whole closing context:
here the simulator is an open system attached to the ideal backdoor only. -/
@[expose]
def SecureEmulation (I : Indist T M) (ε : M) {Δ B B' : PortBoundary}
    (real : T.Obj (PortBoundary.tensor Δ B)) (ideal : T.Obj (PortBoundary.tensor Δ B')) :
    Prop :=
  ∀ {E : PortBoundary} (A : T.Obj (PortBoundary.tensor (PortBoundary.swap B) E)),
    ConvEmulates I ε (T.wire real A) ideal

/-- A converter witnesses converter emulation. -/
theorem ConvEmulatesVia.convEmulates {I : Indist T M} {ε : M} {Δ B B' : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)}
    (h : ConvEmulatesVia I ε real ideal S) : ConvEmulates I ε real ideal :=
  ⟨S, h⟩

namespace ConvEmulatesVia

variable {I : Indist T M} {ε : M}

/-! ## The dummy adversary -/

/-- **Dummy-adversary step** (Theorem III.7 of FKKKW26): if the converter `S` makes `ideal`
indistinguishable from `real`, then the simulator `T.wire S A` handles the adversary `A`.

Wire closure attaches `A` to both sides; `wire_assoc` regroups
`T.wire (T.wire ideal S) A` as `T.wire ideal (T.wire S A)`. -/
theorem wire_adversary [OpenTheory.IsTraced T] [I.IsWireClosed] {Δ B B' E : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)}
    (h : ConvEmulatesVia I ε real ideal S)
    (A : T.Obj (PortBoundary.tensor (PortBoundary.swap B) E)) :
    ConvEmulatesVia I ε (T.wire real A) ideal (T.wire S A) := by
  have h' := Indist.IsWireClosed.wire_left h A
  rwa [OpenTheory.wire_assoc] at h'

/-- In a compact closed theory, the simulator `S` for the dummy adversary `idWire B`, which
relays the real backdoor unchanged, is a converter for `real`. -/
theorem of_dummy [OpenTheory.IsCompactClosed T] {Δ B B' : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)}
    (h : I.Rel ε (T.wire real (OpenTheory.HasIdWire.idWire B)) (T.wire ideal S)) :
    ConvEmulatesVia I ε real ideal S := by
  rwa [OpenTheory.wire_idWire_right] at h

/-! ## Reflexivity and transitivity -/

/-- Every system converter-emulates itself at grade `0` through the identity wire. -/
theorem refl [OpenTheory.IsCompactClosed T] (I : Indist T M) {Δ B : PortBoundary}
    (W : T.Obj (PortBoundary.tensor Δ B)) :
    ConvEmulatesVia I 0 W W (OpenTheory.HasIdWire.idWire B) := by
  unfold ConvEmulatesVia
  rw [OpenTheory.wire_idWire_right]
  exact I.refl W

/-- Converter emulations compose with grades adding; the composite converter applies `S₂`
and then `S₁`. This is the dummy-adversary step for the second emulation, with `S₁` as
the adversary. -/
theorem trans [OpenTheory.IsTraced T] [I.IsWireClosed] {Δ B₁ B₂ B₃ : PortBoundary}
    {ε₁ ε₂ : M} {W₁ : T.Obj (PortBoundary.tensor Δ B₁)} {W₂ : T.Obj (PortBoundary.tensor Δ B₂)}
    {W₃ : T.Obj (PortBoundary.tensor Δ B₃)}
    {S₁ : T.Obj (PortBoundary.tensor (PortBoundary.swap B₂) B₁)}
    {S₂ : T.Obj (PortBoundary.tensor (PortBoundary.swap B₃) B₂)}
    (h₁₂ : ConvEmulatesVia I ε₁ W₁ W₂ S₁) (h₂₃ : ConvEmulatesVia I ε₂ W₂ W₃ S₂) :
    ConvEmulatesVia I (ε₁ + ε₂) W₁ W₃ (T.wire S₂ S₁) :=
  I.trans h₁₂ (h₂₃.wire_adversary S₁)

/-! ## Boundary invariance -/

/-- Adapting the honest boundary of both systems along the same morphism keeps converter
emulation with the same converter. For a boundary equivalence `e`, take `f := e.toHom`. -/
theorem map_left [OpenTheory.IsLawfulWire T] [I.IsMapClosed] {Δ Δ' B B' : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)}
    (f : PortBoundary.Hom Δ Δ') (h : ConvEmulatesVia I ε real ideal S) :
    ConvEmulatesVia I ε (T.map (PortBoundary.Hom.tensor f (PortBoundary.Hom.id B)) real)
      (T.map (PortBoundary.Hom.tensor f (PortBoundary.Hom.id B')) ideal) S := by
  have h' := Indist.IsMapClosed.map (PortBoundary.Hom.tensor f (PortBoundary.Hom.id B)) h
  rwa [OpenTheory.map_wire, PortBoundary.Hom.tensor_id, OpenTheory.map_id] at h'

/-- Adapting the real backdoor along `g` is absorbed into the converter, which becomes `S`
followed by `g`. -/
theorem map_right [OpenTheory.IsLawfulWire T] [I.IsMapClosed] {Δ B B' B₂ : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)}
    (g : PortBoundary.Hom B B₂) (h : ConvEmulatesVia I ε real ideal S) :
    ConvEmulatesVia I ε (T.map (PortBoundary.Hom.tensor (PortBoundary.Hom.id Δ) g) real) ideal
      (T.map (PortBoundary.Hom.tensor (PortBoundary.Hom.id (PortBoundary.swap B')) g) S) := by
  have h' := Indist.IsMapClosed.map (PortBoundary.Hom.tensor (PortBoundary.Hom.id Δ) g) h
  rwa [OpenTheory.map_wire, PortBoundary.Hom.tensor_id, OpenTheory.map_id] at h'

/-! ## Composition along the honest boundary -/

/-- **Universal composition along the honest boundary** (Theorem III.12 of FKKKW26, for a
protocol whose own backdoor stays on its honest side): wiring a context `ρ` onto the
honest boundary of both systems keeps converter emulation at the same grade with the same
converter.

Wire closure attaches `ρ` to both sides; `wire_assoc` regroups
`T.wire ρ (T.wire ideal S)` as `T.wire (T.wire ρ ideal) S`. -/
theorem wire_context [OpenTheory.IsTraced T] [I.IsWireClosed] {Δ Δ' B B' : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)}
    (ρ : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ)))
    (h : ConvEmulatesVia I ε real ideal S) :
    ConvEmulatesVia I ε (T.wire (Γ := PortBoundary.swap Δ) ρ real)
      (T.wire (Γ := PortBoundary.swap Δ) ρ ideal) S := by
  have h' := Indist.IsWireClosed.wire_right (Γ := PortBoundary.swap Δ) ρ h
  unfold ConvEmulatesVia
  rw [OpenTheory.wire_assoc]
  exact h'

end ConvEmulatesVia

/-! ## Converter emulation and secure emulation -/

section Secure

variable {I : Indist T M} {ε : M} {Δ B B' : PortBoundary}
  {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}

/-- Converter emulation implies secure emulation: the converter `S` gives the simulator
`T.wire S A` for each adversary `A` (`ConvEmulatesVia.wire_adversary`). -/
theorem ConvEmulates.secureEmulation [OpenTheory.IsTraced T] [I.IsWireClosed]
    (h : ConvEmulates I ε real ideal) : SecureEmulation I ε real ideal :=
  fun A => let ⟨S, hS⟩ := h; ⟨T.wire S A, hS.wire_adversary A⟩

/-- In a compact closed theory, secure emulation implies converter emulation: the converter
is the simulator for the dummy adversary `idWire B` (`ConvEmulatesVia.of_dummy`). -/
theorem SecureEmulation.convEmulates [OpenTheory.IsCompactClosed T]
    (h : SecureEmulation I ε real ideal) : ConvEmulates I ε real ideal :=
  let ⟨S, hS⟩ := h (OpenTheory.HasIdWire.idWire B); ⟨S, ConvEmulatesVia.of_dummy hS⟩

/-- **Completeness of the dummy adversary**: in a compact closed theory with wire closure
of `I`, converter emulation and secure emulation coincide. -/
theorem convEmulates_iff_secureEmulation [OpenTheory.IsCompactClosed T] [I.IsWireClosed] :
    ConvEmulates I ε real ideal ↔ SecureEmulation I ε real ideal :=
  ⟨ConvEmulates.secureEmulation, SecureEmulation.convEmulates⟩

end Secure

/-! ## Reflexivity, transitivity and invariance for the existential form -/

namespace ConvEmulates

variable {I : Indist T M} {ε : M}

/-- Every system converter-emulates itself at grade `0`. -/
theorem refl [OpenTheory.IsCompactClosed T] (I : Indist T M) {Δ B : PortBoundary}
    (W : T.Obj (PortBoundary.tensor Δ B)) : ConvEmulates I 0 W W :=
  (ConvEmulatesVia.refl I W).convEmulates

/-- Converter emulations compose with grades adding. -/
theorem trans [OpenTheory.IsTraced T] [I.IsWireClosed] {Δ B₁ B₂ B₃ : PortBoundary}
    {ε₁ ε₂ : M} {W₁ : T.Obj (PortBoundary.tensor Δ B₁)} {W₂ : T.Obj (PortBoundary.tensor Δ B₂)}
    {W₃ : T.Obj (PortBoundary.tensor Δ B₃)} (h₁₂ : ConvEmulates I ε₁ W₁ W₂)
    (h₂₃ : ConvEmulates I ε₂ W₂ W₃) : ConvEmulates I (ε₁ + ε₂) W₁ W₃ :=
  let ⟨_, h₁⟩ := h₁₂; let ⟨_, h₂⟩ := h₂₃; (h₁.trans h₂).convEmulates

/-- Transporting along an equivalence and back is the identity on the transported tensor
factor. -/
private theorem map_tensor_symm_cancel [OpenTheory.IsLawfulMap T] {Δ Δ' B : PortBoundary}
    (e : PortBoundary.Equiv Δ Δ') (W : T.Obj (PortBoundary.tensor Δ B)) :
    T.map (PortBoundary.Hom.tensor e.symm.toHom (PortBoundary.Hom.id B))
      (T.map (PortBoundary.Hom.tensor e.toHom (PortBoundary.Hom.id B)) W) = W := by
  rw [← OpenTheory.map_comp, ← PortBoundary.Hom.tensor_comp,
    PortBoundary.Equiv.symm_toHom_comp_toHom, PortBoundary.Hom.id_comp,
    PortBoundary.Hom.tensor_id, OpenTheory.map_id]

/-- Converter emulation is invariant under an equivalence of the honest boundary. -/
theorem map_left_iff [OpenTheory.IsLawfulWire T] [I.IsMapClosed] {Δ Δ' B B' : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    (e : PortBoundary.Equiv Δ Δ') :
    ConvEmulates I ε (T.map (PortBoundary.Hom.tensor e.toHom (PortBoundary.Hom.id B)) real)
        (T.map (PortBoundary.Hom.tensor e.toHom (PortBoundary.Hom.id B')) ideal) ↔
      ConvEmulates I ε real ideal := by
  constructor
  · rintro ⟨S, h⟩
    have h' := h.map_left e.symm.toHom
    rw [map_tensor_symm_cancel, map_tensor_symm_cancel] at h'
    exact h'.convEmulates
  · rintro ⟨S, h⟩
    exact (h.map_left e.toHom).convEmulates

end ConvEmulates

/-! ## Global subroutines -/

/-- Converter emulation in the presence of a global resource (the shape of Definition III.13
of FKKKW26): the two systems converter-emulate each other after the same context `G` is
wired onto their honest boundary.

`G` is the global resource together with the routing that keeps the protocol's own honest
face exposed. In a compact closed theory it can be built from the resource and an identity
wire. It sits on the honest side, so the converter acts only on the protocol's backdoor and
never on the world-facing boundary `Δ'` of `G`. -/
@[expose]
def ConvEmulatesWithGlobal (I : Indist T M) (ε : M) {Δ Δ' B B' : PortBoundary}
    (G : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ)))
    (real : T.Obj (PortBoundary.tensor Δ B)) (ideal : T.Obj (PortBoundary.tensor Δ B')) :
    Prop :=
  ConvEmulates I ε (T.wire (Γ := PortBoundary.swap Δ) G real)
    (T.wire (Γ := PortBoundary.swap Δ) G ideal)

/-- Converter emulation survives sharing any global resource, with the same converter. -/
theorem ConvEmulates.convEmulatesWithGlobal [OpenTheory.IsTraced T] {I : Indist T M}
    [I.IsWireClosed] {ε : M} {Δ Δ' B B' : PortBoundary}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    (h : ConvEmulates I ε real ideal) (G : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ))) :
    ConvEmulatesWithGlobal I ε G real ideal :=
  let ⟨_, hS⟩ := h; (hS.wire_context G).convEmulates

/-- **Universal composition with a global subroutine** (the shape of Theorem III.14 of
FKKKW26): an outer protocol `ρ` wired onto the world-facing boundary of the `G`-composites
keeps converter emulation at the same grade. The converter is unchanged
(`ConvEmulatesVia.wire_context`). -/
theorem ConvEmulatesWithGlobal.wire_outer [OpenTheory.IsTraced T] {I : Indist T M}
    [I.IsWireClosed] {ε : M} {Δ Δ' Δ'' B B' : PortBoundary}
    {G : T.Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ))}
    {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}
    (ρ : T.Obj (PortBoundary.tensor Δ'' (PortBoundary.swap Δ')))
    (h : ConvEmulatesWithGlobal I ε G real ideal) :
    ConvEmulates I ε
      (T.wire (Γ := PortBoundary.swap Δ') ρ (T.wire (Γ := PortBoundary.swap Δ) G real))
      (T.wire (Γ := PortBoundary.swap Δ') ρ (T.wire (Γ := PortBoundary.swap Δ) G ideal)) :=
  let ⟨_, hS⟩ := h; (hS.wire_context ρ).convEmulates

/-! ## Relation to the context-transformer judgment -/

section Observation

variable {Obs : Observation T} [Obs.RespectsFactorization] {ε : M} {Δ B B' : PortBoundary}
  {real : T.Obj (PortBoundary.tensor Δ B)} {ideal : T.Obj (PortBoundary.tensor Δ B')}

/-- At an observation that respects factorization, the converter `S` acts on closing
contexts as the transformer `T.wireContextLeft S`. Converter emulation through `S` says
exactly that this transformer makes the ideal world explain every closed real execution. -/
theorem convEmulatesVia_ofObservation_iff
    {S : T.Obj (PortBoundary.tensor (PortBoundary.swap B') B)} :
    ConvEmulatesVia (Indist.ofObservation (M := M) Obs) ε real ideal S ↔
      ∀ K : T.Plug (PortBoundary.tensor Δ B),
        Obs.rel (T.close real K) (T.close ideal (T.wireContextLeft S K)) := by
  simp only [ConvEmulatesVia, Indist.ofObservation_rel]
  constructor
  · intro h K
    exact Obs.equiv.trans (h.compare K)
      (Observation.RespectsFactorization.close_wire_left ideal S K)
  · intro h
    exact ⟨fun K => Obs.equiv.trans (h K)
      (Obs.equiv.symm (Observation.RespectsFactorization.close_wire_left ideal S K))⟩

/-- With equal backdoors, converter emulation at an observation that respects factorization
is `UCSecure` over the simulator space of converters, each acting on contexts by
`T.wireContextLeft`. -/
theorem convEmulates_ofObservation_iff_ucSecure {real ideal : T.Obj (PortBoundary.tensor Δ B)} :
    ConvEmulates (Indist.ofObservation (M := M) Obs) ε real ideal ↔
      UCSecure real ideal Obs (T.Obj (PortBoundary.tensor (PortBoundary.swap B) B))
        (fun S => T.wireContextLeft S) := by
  unfold ConvEmulates UCSecure
  simp only [convEmulatesVia_ofObservation_iff]

/-- With equal backdoors, converter emulation at an observation that respects factorization
implies the context-transformer judgment `SecurelyEmulates`, with simulator
`T.wireContextLeft S` for the converter `S`. -/
theorem ConvEmulates.securelyEmulates {real ideal : T.Obj (PortBoundary.tensor Δ B)}
    (h : ConvEmulates (Indist.ofObservation (M := M) Obs) ε real ideal) :
    SecurelyEmulates real ideal Obs :=
  (convEmulates_ofObservation_iff_ucSecure.mp h).toSecurelyEmulates

end Observation

end Open
end Interaction

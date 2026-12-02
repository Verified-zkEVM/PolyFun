/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

-- import all: unfolds `UCSecure`
import all PolyFun.Interaction.Open.Emulates
-- import all: unfolds `UCSecureWithin`
import all PolyFun.Interaction.Open.EmulatesWithin
public import PolyFun.Interaction.Open.EmulatesWithin

/-!
# Secure emulation as a preorder

`Emulates` is symmetric: it demands that every context sees the two systems as
equivalent, with no simulator. The simulation paradigm of UC is asymmetric:
`real` securely emulates `ideal` when some context transformer (the simulator)
makes the ideal world explain every real-world observation. `UCSecure`
carries that simulator over an explicitly pinned parameter space;
`SecurelyEmulates` is its fully existential form, quantifying over arbitrary
context transformers.

This existential form gives a local preorder on open systems. Appendix A of
Farshim–Karvonen–Knispel–Kohlweiss–Wadler, *UC, Categorically* ([FKKKW26])
constructs a related preorder from structural secure-emulation
morphisms between categorical resources. `securelyEmulatesPreorder` proves
the preorder law for PolyFun's context-transformer judgment, but is not a
formalization of the paper's Definition A.1: PolyFun has no translation from
`OpenTheory` objects to that resource category and no structural simulator
morphism in this layer.

## Main definitions

* `Interaction.Open.SecurelyEmulates`: some context transformer makes the ideal world explain
  every closed real-world execution.
* `Interaction.Open.securelyEmulatesPreorder`: secure emulation as a preorder on the open
  systems at a fixed boundary.
* `Interaction.Open.SecurelyEmulatesWithin`: secure emulation against the contexts allowed by a
  sub-theory, with a simulator that preserves allowedness.

## Main statements

* `Interaction.Open.SecurelyEmulates.refl` and `Interaction.Open.SecurelyEmulates.trans`: the
  preorder laws.
* `Interaction.Open.Emulates.toSecurelyEmulates`: unconditional emulation is secure emulation
  via the identity simulator.
* `Interaction.Open.SecurelyEmulates.toUCSecure` and
  `Interaction.Open.UCSecure.toSecurelyEmulates`: secure emulation is UC security over the
  full transformer space, and UC security over any simulator space implies it.
* `Interaction.Open.SecurelyEmulates.of_forall_exists_rel`: every system securely emulates
  `ideal` once contexts can reproduce every closed system against `ideal`.
* `Interaction.Open.securelyEmulatesWithin_top_iff`: relativizing to the class that allows
  everything gives `SecurelyEmulates`.

## Implementation notes

This file does not prove monotonicity of `SecurelyEmulates` under `par` and `wire`
in this context-transformer form: moving a simulator across a parallel
composition requires representing it as an open system and bending its wires
through compact-closed structure, which the concrete process model does not
strictly possess.

`PolyFun.Interaction.Open.Converter` gives the structural-simulator variant,
converter emulation, in which the simulator is a `T.Obj` wired onto the ideal
system's backdoor. With equal real and ideal backdoors, at an observation that
respects factorization, it implies `SecurelyEmulates` with simulator
`T.wireContextLeft S` (`ConvEmulates.securelyEmulates`). The converse fails, because the simulator
of `SecurelyEmulates` may depend on the whole closing context:
`SecurelyEmulates.of_forall_exists_rel` shows that every system securely
emulates `ideal` once contexts can reproduce every closed system against
`ideal`. `PolyFunTest/Interaction/Open/ConverterExamples.lean`
gives a compact closed theory where `SecurelyEmulates` holds and converter
emulation fails.

Naming: `SecurelyEmulates` follows the paper's "secure emulation". The word
"realizes" is deliberately avoided: in PolyFun, realizability refers to the
machine-realizability layer in `PolyFun/Realizability/`.

## References

Farshim, Karvonen, Knispel, Kohlweiss and Wadler [FKKKW26]; see `REFERENCES.md`.
-/

public section

universe u

namespace Interaction
namespace Open

variable {T : OpenTheory.{u}}

/-! ## The existential-simulator judgment -/

/-- `SecurelyEmulates real ideal Obs` says some context transformer (the
simulator) makes the ideal world explain every closed real-world execution:
the fully existential form of `UCSecure`.

Unlike `Emulates` this judgment is directional; it is reflexive and
transitive but not symmetric. -/
def SecurelyEmulates {Δ : PortBoundary} (real ideal : T.Obj Δ)
    (Obs : Observation T) : Prop :=
  ∃ simulate : T.Plug Δ → T.Plug Δ,
    ∀ K : T.Plug Δ, Obs.rel (T.close real K) (T.close ideal (simulate K))

namespace SecurelyEmulates

variable {Δ : PortBoundary} {Obs : Observation T}

/-- Every open system securely emulates itself via the identity simulator. -/
theorem refl (Obs : Observation T) (W : T.Obj Δ) : SecurelyEmulates W W Obs :=
  ⟨id, fun _ => Obs.equiv.refl _⟩

/-- Secure emulations compose: the composite simulator applies the first
simulator and then the second. -/
theorem trans {W₁ W₂ W₃ : T.Obj Δ} (h₁₂ : SecurelyEmulates W₁ W₂ Obs)
    (h₂₃ : SecurelyEmulates W₂ W₃ Obs) : SecurelyEmulates W₁ W₃ Obs := by
  obtain ⟨f₁, hf₁⟩ := h₁₂
  obtain ⟨f₂, hf₂⟩ := h₂₃
  exact ⟨f₂ ∘ f₁, fun K => Obs.equiv.trans (hf₁ K) (hf₂ (f₁ K))⟩

/-- Replacing the real system by one that unconditionally emulates it
preserves secure emulation. -/
theorem congr_left {real' real ideal : T.Obj Δ} (h : Emulates real' real Obs)
    (hsec : SecurelyEmulates real ideal Obs) :
    SecurelyEmulates real' ideal Obs := by
  obtain ⟨f, hf⟩ := hsec
  exact ⟨f, fun K => Obs.equiv.trans (h.compare K) (hf K)⟩

/-- Replacing the ideal system by one that unconditionally emulates it
preserves secure emulation. -/
theorem congr_right {real ideal ideal' : T.Obj Δ} (h : Emulates ideal ideal' Obs)
    (hsec : SecurelyEmulates real ideal Obs) :
    SecurelyEmulates real ideal' Obs := by
  obtain ⟨f, hf⟩ := hsec
  exact ⟨f, fun K => Obs.equiv.trans (hf K) (h.compare (f K))⟩

/-- If every closed system is `Obs`-related to some closure of `ideal`, then every open
system securely emulates `ideal`. The simulator replaces each context `K` by a context whose
closure against `ideal` reproduces `T.close real K`. In such a theory the judgment says
nothing about `real`. -/
theorem of_forall_exists_rel {ideal : T.Obj Δ}
    (h : ∀ c : T.Closed, ∃ K : T.Plug Δ, Obs.rel c (T.close ideal K)) (real : T.Obj Δ) :
    SecurelyEmulates real ideal Obs :=
  ⟨fun K => (h (T.close real K)).choose, fun K => (h (T.close real K)).choose_spec⟩

end SecurelyEmulates

/-- Unconditional emulation is secure emulation via the identity simulator. -/
theorem Emulates.toSecurelyEmulates {Δ : PortBoundary} {Obs : Observation T}
    {real ideal : T.Obj Δ} (h : Emulates real ideal Obs) :
    SecurelyEmulates real ideal Obs :=
  ⟨id, h.compare⟩

/-- UC security at any pinned simulator space yields secure emulation. -/
theorem UCSecure.toSecurelyEmulates {Δ : PortBoundary} {Obs : Observation T}
    {protocol ideal : T.Obj Δ} {SimSpace : Type*}
    {simulate : SimSpace → T.Plug Δ → T.Plug Δ}
    (h : UCSecure protocol ideal Obs SimSpace simulate) :
    SecurelyEmulates protocol ideal Obs := by
  obtain ⟨s, hs⟩ := h
  exact ⟨simulate s, hs⟩

/-- Secure emulation is UC security over the full transformer space. -/
theorem SecurelyEmulates.toUCSecure {Δ : PortBoundary} {Obs : Observation T}
    {protocol ideal : T.Obj Δ} (h : SecurelyEmulates protocol ideal Obs) :
    UCSecure protocol ideal Obs (T.Plug Δ → T.Plug Δ) (fun f => f) :=
  h

/-! ## The emulation preorder -/

/-- Secure emulation orders the open systems at a fixed boundary: `W₁ ≤ W₂`
when `W₁` securely emulates `W₂` under `Obs`.

This is the preorder induced by PolyFun's context-transformer judgment, not
the resource preorder of Definition A.1 of *UC, Categorically*. A definition
rather than an instance: the order depends on the chosen observation, so no
single instance on `T.Obj Δ` is canonical. Instance-reducible so that a local
`letI := securelyEmulatesPreorder Δ Obs` resolves `≤` through it. -/
@[instance_reducible]
def securelyEmulatesPreorder (Δ : PortBoundary) (Obs : Observation T) :
    Preorder (T.Obj Δ) where
  le W₁ W₂ := SecurelyEmulates W₁ W₂ Obs
  le_refl W := SecurelyEmulates.refl Obs W
  le_trans _ _ _ := SecurelyEmulates.trans

@[simp]
theorem securelyEmulatesPreorder_le_iff {Δ : PortBoundary} {Obs : Observation T}
    {W₁ W₂ : T.Obj Δ} :
    (securelyEmulatesPreorder Δ Obs).le W₁ W₂ ↔ SecurelyEmulates W₁ W₂ Obs :=
  Iff.rfl

/-! ## Relativized secure emulation -/

/-- Secure emulation against the contexts allowed by a sub-theory `D`.  The
simulator must map allowed contexts to allowed contexts, exactly as in
`UCSecureWithin`; without that condition transitivity would feed the second
simulator a context outside `D`. -/
def SecurelyEmulatesWithin (D : SubTheory T) {Δ : PortBoundary}
    (real ideal : T.Obj Δ) (Obs : Observation T) : Prop :=
  ∃ simulate : T.Plug Δ → T.Plug Δ,
    D.PreservesAllowedness simulate ∧
      ∀ K : T.Plug Δ, D.mem K →
        Obs.rel (T.close real K) (T.close ideal (simulate K))

namespace SecurelyEmulatesWithin

variable {D : SubTheory T} {Δ : PortBoundary} {Obs : Observation T}

/-- Every open system securely emulates itself relative to any allowed
class. -/
theorem refl (D : SubTheory T) (Obs : Observation T) (W : T.Obj Δ) :
    SecurelyEmulatesWithin D W W Obs :=
  ⟨id, fun _ hK => hK, fun _ _ => Obs.equiv.refl _⟩

/-- Relativized secure emulations compose; allowedness preservation is what
lets the second simulator receive the first simulator's output. -/
theorem trans {W₁ W₂ W₃ : T.Obj Δ} (h₁₂ : SecurelyEmulatesWithin D W₁ W₂ Obs)
    (h₂₃ : SecurelyEmulatesWithin D W₂ W₃ Obs) :
    SecurelyEmulatesWithin D W₁ W₃ Obs := by
  obtain ⟨f₁, hf₁mem, hf₁⟩ := h₁₂
  obtain ⟨f₂, hf₂mem, hf₂⟩ := h₂₃
  exact ⟨f₂ ∘ f₁, fun K hK => hf₂mem _ (hf₁mem K hK),
    fun K hK => Obs.equiv.trans (hf₁ K hK) (hf₂ (f₁ K) (hf₁mem K hK))⟩

end SecurelyEmulatesWithin

/-- Relativized emulation is relativized secure emulation via the identity
simulator. -/
theorem EmulatesWithin.toSecurelyEmulatesWithin {D : SubTheory T}
    {Δ : PortBoundary} {Obs : Observation T} {real ideal : T.Obj Δ}
    (h : EmulatesWithin D real ideal Obs) :
    SecurelyEmulatesWithin D real ideal Obs :=
  ⟨id, fun _ hK => hK, h.compare⟩

/-- Relativizing secure emulation to the class that allows everything is a
no-op. -/
theorem securelyEmulatesWithin_top_iff {Δ : PortBoundary} {Obs : Observation T}
    {real ideal : T.Obj Δ} :
    SecurelyEmulatesWithin (SubTheory.top T) real ideal Obs ↔
      SecurelyEmulates real ideal Obs :=
  ⟨fun ⟨f, _, hf⟩ => ⟨f, fun K => hf K trivial⟩,
    fun ⟨f, hf⟩ => ⟨f, fun _ _ => trivial, fun K _ => hf K⟩⟩

end Open
end Interaction

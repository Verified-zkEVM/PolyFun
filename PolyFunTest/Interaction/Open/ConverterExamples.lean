/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Converter
public import PolyFunTest.Interaction.Open.IndistExamples

/-!
# Converter-emulation examples

Regression checks for converter emulation.

* On the free syntax model at equality, the ideal system with a converter attached
  converter-emulates the ideal at grade `0`, and the dummy-adversary step turns an atomic
  adversary into the simulator `wire S A`. The examples fix the converter's type
  `tensor (swap B') B`, which mentions no honest boundary.
* On the counting theory of `IndistExamples` at equality, converter emulation says that the
  real count is at least the ideal count, so the converter attaches to the ideal side.
  Under the graded `distIndist`, a converter can only add atoms, the grade pays for the
  rest, and chains add grades with no slack.
* `pairIndist` relates `0` and `2` and is not wire-closed. Converter emulation holds there
  and secure emulation fails, so the dummy-adversary step needs wire closure.
* The separation: at the observation `atMostOne`, every count securely emulates `1` in the
  context-transformer sense, while `0` does not converter-emulate `1` at any grade, in a
  theory that satisfies the whole strict law ladder.
-/

@[expose] public section

universe u

namespace Interaction.Open.ConverterExamples

open OpenSyntax IndistExamples

/-! ## The free syntax model -/

section FreeModel

variable {Atom : PortBoundary → Type u} {Δ Δ' B B' E : PortBoundary}

/-- Contextual emulation at equality on free terms. -/
abbrev freeIndist : Indist (Expr.theory Atom) ℕ :=
  Indist.ofObservation (Observation.eq _)

/-- Satisfiability: attaching a converter to the ideal system gives a system that
converter-emulates the ideal at grade `0` through that converter. -/
example (ideal : (Expr.theory Atom).Obj (PortBoundary.tensor Δ B'))
    (S : (Expr.theory Atom).Obj (PortBoundary.tensor (PortBoundary.swap B') B)) :
    ConvEmulatesVia freeIndist 0 ((Expr.theory Atom).wire ideal S) ideal S :=
  Indist.refl _ _

/-- The dummy-adversary step on that instance, for an atomic adversary `A`: the simulator is
`wire S A`. -/
example (ideal : (Expr.theory Atom).Obj (PortBoundary.tensor Δ B'))
    (S : (Expr.theory Atom).Obj (PortBoundary.tensor (PortBoundary.swap B') B))
    (a : Atom (PortBoundary.tensor (PortBoundary.swap B) E)) :
    ConvEmulatesVia freeIndist 0
      ((Expr.theory Atom).wire ((Expr.theory Atom).wire ideal S) (Expr.atom a)) ideal
      ((Expr.theory Atom).wire S (Expr.atom a)) :=
  have h : ConvEmulatesVia freeIndist 0 ((Expr.theory Atom).wire ideal S) ideal S :=
    Indist.refl _ _
  h.wire_adversary (Expr.atom a)

variable {real : (Expr.theory Atom).Obj (PortBoundary.tensor Δ B)}
  {ideal : (Expr.theory Atom).Obj (PortBoundary.tensor Δ B')}
  {S : (Expr.theory Atom).Obj (PortBoundary.tensor (PortBoundary.swap B') B)}

/-- Boundary case: for the dummy adversary `idWire B` the simulator of the dummy-adversary
step is the converter itself. -/
example (h : ConvEmulatesVia freeIndist 0 real ideal S) :
    ConvEmulatesVia freeIndist 0 real ideal S := by
  have h' := h.wire_adversary (OpenTheory.HasIdWire.idWire B)
  rwa [OpenTheory.wire_idWire_right, OpenTheory.wire_idWire_right] at h'

example : ConvEmulates (freeIndist (Atom := Atom)) 0 real ideal ↔
    SecureEmulation freeIndist 0 real ideal :=
  convEmulates_iff_secureEmulation

/-- Composition along the honest boundary keeps the converter. -/
example (ρ : (Expr.theory Atom).Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ)))
    (h : ConvEmulatesVia freeIndist 0 real ideal S) :
    ConvEmulatesVia freeIndist 0 ((Expr.theory Atom).wire (Γ := PortBoundary.swap Δ) ρ real)
      ((Expr.theory Atom).wire (Γ := PortBoundary.swap Δ) ρ ideal) S :=
  h.wire_context ρ

/-- An outer protocol on a shared global resource. -/
example (G : (Expr.theory Atom).Obj (PortBoundary.tensor Δ' (PortBoundary.swap Δ)))
    (ρ : (Expr.theory Atom).Obj (PortBoundary.tensor E (PortBoundary.swap Δ')))
    (h : ConvEmulates freeIndist 0 real ideal) :
    ConvEmulates freeIndist 0
      ((Expr.theory Atom).wire (Γ := PortBoundary.swap Δ') ρ
        ((Expr.theory Atom).wire (Γ := PortBoundary.swap Δ) G real))
      ((Expr.theory Atom).wire (Γ := PortBoundary.swap Δ') ρ
        ((Expr.theory Atom).wire (Γ := PortBoundary.swap Δ) G ideal)) :=
  (h.convEmulatesWithGlobal G).wire_outer ρ

example (e : PortBoundary.Equiv Δ Δ') :
    ConvEmulates freeIndist 0
        ((Expr.theory Atom).map (PortBoundary.Hom.tensor e.toHom (PortBoundary.Hom.id B)) real)
        ((Expr.theory Atom).map (PortBoundary.Hom.tensor e.toHom (PortBoundary.Hom.id B')) ideal) ↔
      ConvEmulates freeIndist 0 real ideal :=
  ConvEmulates.map_left_iff e

/-- An adaptation of the real backdoor moves into the converter. -/
example (g : PortBoundary.Hom B E) (h : ConvEmulatesVia freeIndist 0 real ideal S) :
    ConvEmulatesVia freeIndist 0
      ((Expr.theory Atom).map (PortBoundary.Hom.tensor (PortBoundary.Hom.id Δ) g) real) ideal
      ((Expr.theory Atom).map
        (PortBoundary.Hom.tensor (PortBoundary.Hom.id (PortBoundary.swap B')) g) S) :=
  h.map_right g

end FreeModel

/-! ## The counting theory at equality -/

/-- Contextual emulation at equality on counts. -/
abbrev eqIndist : Indist countTheory ℕ := Indist.ofObservation (Observation.eq _)

/-- The converter `2` supplies the atoms that the ideal count `1` lacks. -/
theorem convEmulates_eq_three_one :
    ConvEmulates eqIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
      (B' := PortBoundary.empty) (3 : ℕ) (1 : ℕ) :=
  ⟨(2 : ℕ), Indist.ofObservation_rel.mpr
    ⟨fun (K : ℕ) => Observation.eq_rel.mpr (by change 3 + K = 1 + 2 + K; omega)⟩⟩

/-- Boundary case: the converter attaches to the ideal side, so a smaller real count does
not converter-emulate a larger ideal count. -/
example : ¬ ConvEmulates eqIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) (0 : ℕ) (1 : ℕ) := by
  rintro ⟨(S : ℕ), h⟩
  have h' := Observation.eq_rel.mp ((Indist.ofObservation_rel.mp h).compare (0 : ℕ))
  change 0 + 0 = 1 + S + 0 at h'
  omega

/-- Secure emulation through the dummy-adversary step. -/
example : SecureEmulation eqIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) (3 : ℕ) (1 : ℕ) :=
  convEmulates_eq_three_one.secureEmulation

/-- The same judgment from the definition. The simulator for the adversary `A` must be the
count `2 + A`, so it has to change with the adversary. -/
example : SecureEmulation eqIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) (3 : ℕ) (1 : ℕ) := fun {_} (A : ℕ) =>
  ⟨(2 : ℕ) + A, Indist.ofObservation_rel.mpr
    ⟨fun (K : ℕ) => Observation.eq_rel.mpr (by change 3 + A + K = 1 + (2 + A) + K; omega)⟩⟩

example : SecurelyEmulates (T := countTheory) (Δ := PortBoundary.tensor PortBoundary.empty
    PortBoundary.empty) (3 : ℕ) (1 : ℕ) (Observation.eq _) :=
  convEmulates_eq_three_one.securelyEmulates

/-- Grade `0` through the identity wire. -/
example (W : countTheory.Obj (PortBoundary.tensor PortBoundary.empty PortBoundary.empty)) :
    ConvEmulates eqIndist 0 W W :=
  ConvEmulates.refl _ W

/-! ## Graded converter emulation -/

theorem convEmulates_dist_zero_one :
    ConvEmulates distIndist 1 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
      (B' := PortBoundary.empty) (0 : ℕ) (1 : ℕ) :=
  ⟨(0 : ℕ), distIndist_rel.mpr ⟨by decide, by decide⟩⟩

theorem convEmulates_dist_one_two :
    ConvEmulates distIndist 1 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
      (B' := PortBoundary.empty) (1 : ℕ) (2 : ℕ) :=
  ⟨(0 : ℕ), distIndist_rel.mpr ⟨by decide, by decide⟩⟩

/-- Boundary case: a converter only adds atoms, so grade `0` cannot make up a missing one. -/
example : ¬ ConvEmulates distIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) (0 : ℕ) (1 : ℕ) := by
  rintro ⟨(S : ℕ), h⟩
  have h' := (distIndist_rel.mp h).2
  change 1 + S ≤ 0 + 0 at h'
  omega

/-- Chains add grades, with the composite converter. -/
example : ConvEmulates distIndist 2 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) (0 : ℕ) (2 : ℕ) :=
  convEmulates_dist_zero_one.trans convEmulates_dist_one_two

/-- Boundary case: grade `1` does not suffice for the composite, so the sum is tight. -/
example : ¬ ConvEmulates distIndist 1 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) (0 : ℕ) (2 : ℕ) := by
  rintro ⟨(S : ℕ), h⟩
  have h' := (distIndist_rel.mp h).2
  change 2 + S ≤ 0 + 1 at h'
  omega

/-! ## The dummy-adversary step needs wire closure -/

/-- Relates `0` and `2`, and otherwise only equal counts. It is an equivalence at every
grade but not wire-closed: `0 + 1` and `2 + 1` are unrelated. -/
def pairIndist : Indist countTheory ℕ where
  Rel _ (a b : ℕ) := a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
  refl _ := Or.inl rfl
  symm h := by omega
  trans h₁ h₂ := by omega
  mono _ h := h

/-- Without wire closure, converter emulation does not give secure emulation: the
adversary `1` has no simulator. -/
example :
    ConvEmulates pairIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
        (B' := PortBoundary.empty) (0 : ℕ) (2 : ℕ) ∧
      ¬ SecureEmulation pairIndist 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
        (B' := PortBoundary.empty) (0 : ℕ) (2 : ℕ) := by
  refine ⟨⟨(0 : ℕ), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun h => ?_⟩
  obtain ⟨(S : ℕ), hS⟩ := h (E := PortBoundary.empty) (1 : ℕ)
  change 0 + 1 = 2 + S ∨ (0 + 1 = 0 ∧ 2 + S = 2) ∨ (0 + 1 = 2 ∧ 2 + S = 0) at hS
  omega

/-! ## Separation from the context-transformer judgment -/

/-- Counts observed only through whether they are at most one. This observation is not a
congruence for addition: it identifies `0` and `1` but not `0 + 1` and `1 + 1`. -/
def atMostOne : Observation countTheory where
  rel (a b : ℕ) := a ≤ 1 ↔ b ≤ 1
  equiv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

theorem atMostOne_rel {a b : countTheory.Closed} :
    atMostOne.rel a b ↔ ((a : ℕ) ≤ 1 ↔ (b : ℕ) ≤ 1) :=
  Iff.rfl

/-- The strict law ladder makes the observation respect factorization, so the converter
theorems apply to it. -/
example : atMostOne.RespectsFactorization := inferInstance

/-- Every closed count is observed like a closure of `1`: below the threshold close `1`
against `0`, above it against the count itself. -/
theorem exists_rel_close_one {Δ : PortBoundary} (c : ℕ) :
    ∃ K : countTheory.Plug Δ, atMostOne.rel c (countTheory.close (1 : ℕ) K) := by
  by_cases hc : c ≤ 1
  · exact ⟨(0 : ℕ), atMostOne_rel.mpr (by change c ≤ 1 ↔ (1 : ℕ) + 0 ≤ 1; omega)⟩
  · exact ⟨c, atMostOne_rel.mpr (by change c ≤ 1 ↔ (1 : ℕ) + c ≤ 1; omega)⟩

/-- **Separation.** At `atMostOne`, the count `0` securely emulates `1` in the
context-transformer sense, since contexts reproduce every closed count against `1`, but `0`
does not converter-emulate `1` at any grade, at any honest and backdoor boundaries. The
context `1` closes `0` to a count at most one and closes `1` with any converter to a count
above one. -/
theorem securelyEmulates_and_not_convEmulates (Δ B : PortBoundary) (ε : ℕ) :
    SecurelyEmulates (T := countTheory) (Δ := PortBoundary.tensor Δ B) (0 : ℕ) (1 : ℕ)
        atMostOne ∧
      ¬ ConvEmulates (Indist.ofObservation atMostOne) ε (Δ := Δ) (B := B) (B' := B)
        (0 : ℕ) (1 : ℕ) := by
  refine ⟨SecurelyEmulates.of_forall_exists_rel exists_rel_close_one _, ?_⟩
  rintro ⟨(S : ℕ), h⟩
  have h' := atMostOne_rel.mp ((Indist.ofObservation_rel.mp h).compare (1 : ℕ))
  change (0 : ℕ) + 1 ≤ 1 ↔ (1 : ℕ) + S + 1 ≤ 1 at h'
  omega

/-- The separation also holds against the adversary form: by dummy-adversary completeness,
secure emulation fails as well. -/
example (Δ B : PortBoundary) (ε : ℕ) :
    ¬ SecureEmulation (Indist.ofObservation atMostOne) ε (Δ := Δ) (B := B) (B' := B)
      (0 : ℕ) (1 : ℕ) := fun h =>
  (securelyEmulates_and_not_convEmulates Δ B ε).2 h.convEmulates

end Interaction.Open.ConverterExamples

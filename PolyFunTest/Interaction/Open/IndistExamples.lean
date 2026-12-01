/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Indist
public import PolyFun.Interaction.Open.OpenSyntax.Expr

/-!
# Graded indistinguishability examples

Regression checks for `Indist`. Contextual emulation on the free syntax model is an
instance with all three closure classes. In the counting theory every system is a count of
atoms and every operation adds counts; it satisfies the whole strict law ladder. It carries
a genuinely graded instance, `distIndist`: two counts are related at grade `ε` when they
differ by at most `ε`. Its closure keeps the grade and its chains add grades, and the
boundary cases show that a smaller grade does not suffice. `ConverterExamples` reuses the
counting theory.
-/

@[expose] public section

universe u

namespace Interaction.Open.IndistExamples

open OpenSyntax

/-! ## Contextual emulation on the free syntax model -/

section FreeModel

variable {Atom : PortBoundary → Type u}

example :
    (Indist.ofObservation (M := ℕ) (Observation.eq (Expr.theory Atom))).IsMapClosed :=
  inferInstance

example :
    (Indist.ofObservation (M := ℕ) (Observation.eq (Expr.theory Atom))).IsParClosed :=
  inferInstance

example :
    (Indist.ofObservation (M := ℕ) (Observation.eq (Expr.theory Atom))).IsWireClosed :=
  inferInstance

/-- Wire closure of contextual emulation, read through `ofObservation_rel`. -/
example {Δ₁ Γ Δ₂ : PortBoundary}
    {W W' : (Expr.theory Atom).Obj (PortBoundary.tensor Δ₁ Γ)}
    (V : (Expr.theory Atom).Obj (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂))
    (h : Emulates W W' (Observation.eq _)) :
    Emulates ((Expr.theory Atom).wire W V) ((Expr.theory Atom).wire W' V)
      (Observation.eq _) :=
  Indist.ofObservation_rel.mp
    (Indist.IsWireClosed.wire_left (I := Indist.ofObservation (M := ℕ) (Observation.eq _))
      ((Indist.ofObservation_rel (ε := 0)).mpr h) V)

end FreeModel

/-! ## A counting theory -/

/-- Every system is a count of atoms, boundary maps keep it, and every composition adds the
counts. -/
abbrev countTheory : OpenTheory where
  Obj _ := ℕ
  map _ n := n
  par := (· + ·)
  wire := (· + ·)
  plug := (· + ·)

/-- The counting theory satisfies the whole strict law ladder, with the empty count as unit
and identity wire. -/
instance countTheory.hasPlugWireFactor : OpenTheory.HasPlugWireFactor countTheory where
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_par _ _ _ _ := rfl
  map_wire _ _ _ _ := rfl
  map_plug _ _ _ := rfl
  unit := 0
  par_assoc (a b c : ℕ) := Nat.add_assoc a b c
  par_comm (a b : ℕ) := Nat.add_comm a b
  par_leftUnit (a : ℕ) := Nat.zero_add a
  par_rightUnit _ := rfl
  wire_assoc (a b c : ℕ) := Nat.add_assoc a b c
  wire_par_superpose (a b c : ℕ) := Nat.add_assoc a b c
  wire_comm (a b : ℕ) := Nat.add_comm a b
  idWire _ := 0
  wire_idWire _ := fun (a : ℕ) => Nat.zero_add a
  wire_idWire_right _ := fun _ => rfl
  unit_eq := rfl
  plug_eq_wire _ _ := rfl
  plug_par_left (a b c : ℕ) := by
    change a + b + c = a + (c + b)
    omega
  plug_wire_left (a b c : ℕ) := by
    change a + b + c = a + (c + b)
    omega

/-! ## A graded instance -/

/-- Two counts are related at grade `ε` when they differ by at most `ε`. -/
def distIndist : Indist countTheory ℕ where
  Rel ε (a b : ℕ) := a ≤ b + ε ∧ b ≤ a + ε
  refl (a : ℕ) := ⟨Nat.le_add_right a 0, Nat.le_add_right a 0⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨by have := h₁.1; have := h₂.1; omega, by have := h₁.2; have := h₂.2; omega⟩
  mono hε h := ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem distIndist_rel {Δ : PortBoundary} {ε : ℕ} {a b : countTheory.Obj Δ} :
    distIndist.Rel ε a b ↔ (a : ℕ) ≤ b + ε ∧ (b : ℕ) ≤ a + ε :=
  Iff.rfl

instance distIndist.isMapClosed : distIndist.IsMapClosed where
  map _ _ _ _ h := h

instance distIndist.isParClosed : distIndist.IsParClosed where
  par_left := fun {_ _ ε} {a a' : ℕ} h (b : ℕ) => by
    obtain ⟨h₁, h₂⟩ := h
    change a + b ≤ a' + b + ε ∧ a' + b ≤ a + b + ε
    omega
  par_right := fun {_ _} (b : ℕ) {ε} {a a' : ℕ} h => by
    obtain ⟨h₁, h₂⟩ := h
    change b + a ≤ b + a' + ε ∧ b + a' ≤ b + a + ε
    omega

instance distIndist.isWireClosed : distIndist.IsWireClosed where
  wire_left := fun {_ _ _ ε} {a a' : ℕ} h (b : ℕ) => by
    obtain ⟨h₁, h₂⟩ := h
    change a + b ≤ a' + b + ε ∧ a' + b ≤ a + b + ε
    omega
  wire_right := fun {_ _ _} (b : ℕ) {ε} {a a' : ℕ} h => by
    obtain ⟨h₁, h₂⟩ := h
    change b + a ≤ b + a' + ε ∧ b + a' ≤ b + a + ε
    omega

/-- Grade `1` relates counts one apart. -/
example : distIndist.Rel (Δ := PortBoundary.empty) 1 (3 : ℕ) (4 : ℕ) :=
  distIndist_rel.mpr ⟨by decide, by decide⟩

/-- Boundary case: grade `0` does not relate distinct counts. -/
example : ¬ distIndist.Rel (Δ := PortBoundary.empty) 0 (3 : ℕ) (4 : ℕ) := fun h => by
  have h' : (4 : ℕ) ≤ 3 + 0 := (distIndist_rel.mp h).2
  omega

/-- Closure keeps the grade: placing the same system beside both sides. -/
example : distIndist.Rel (Δ := PortBoundary.tensor PortBoundary.empty PortBoundary.empty) 1
    (countTheory.par (Δ₁ := PortBoundary.empty) (Δ₂ := PortBoundary.empty) (3 : ℕ) (5 : ℕ))
    (countTheory.par (Δ₁ := PortBoundary.empty) (Δ₂ := PortBoundary.empty) (4 : ℕ) (5 : ℕ)) :=
  Indist.IsParClosed.par_left (distIndist_rel.mpr ⟨by decide, by decide⟩) _

/-- Grades add along a chain. -/
example : distIndist.Rel (Δ := PortBoundary.empty) 2 (0 : ℕ) (2 : ℕ) :=
  distIndist.trans (ε₁ := 1) (ε₂ := 1) (W₂ := (1 : ℕ)) (distIndist_rel.mpr ⟨by decide, by decide⟩)
    (distIndist_rel.mpr ⟨by decide, by decide⟩)

/-- Boundary case: the sum of the grades is needed, since grade `1` does not relate the ends
of that chain. -/
example : ¬ distIndist.Rel (Δ := PortBoundary.empty) 1 (0 : ℕ) (2 : ℕ) := fun h => by
  have h' : (2 : ℕ) ≤ 0 + 1 := (distIndist_rel.mp h).2
  omega

/-- Boundary case: contextual emulation ignores the grade, so no grade relates distinct
counts at equality. -/
example : ¬ (Indist.ofObservation (M := ℕ) (Observation.eq countTheory)).Rel
    (Δ := PortBoundary.empty) 5 (0 : ℕ) (1 : ℕ) := fun h => by
  have h' := Observation.eq_rel.mp ((Indist.ofObservation_rel.mp h).compare (0 : ℕ))
  change (0 : ℕ) + 0 = 1 + 0 at h'
  omega

end Interaction.Open.IndistExamples

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.EmulatesObs
public import PolyFun.Interaction.Open.Emulates
public import PolyFun.Interaction.Open.EmulatesObsIndist
public import PolyFun.Interaction.Open.Converter

/-!
# Quantitative emulation at a test boundary: regressions

`andTheory` reads every open system as one Boolean verdict and composes by conjunction. It
satisfies the whole law ladder and `TestFactorization` at every boundary, so the hypotheses of
the composition theorems are satisfiable. At grade `0` with the discrete distance, emulation
separates `true` from `false` and identifies composites with the same verdict.

`blindTheory` is the same theory, except that closing a system discards it. Every closed-system
observation then identifies all systems, so `Emulates` at `Observation.eq` holds for every pair,
while a test at a boundary still separates `true` from `false`.

Read through `Indist.ofEmulatesObs`, test-boundary emulation is a graded indistinguishability,
so the converter theorems apply to it: the dummy-adversary step transports a converter
emulation to every adversary, and a converter cannot make `false` emulate `true`.
-/

@[expose] public section

namespace Interaction.Open.EmulatesObsExamples

open scoped ENNReal

/-- Every open system is one Boolean verdict; composition is conjunction. -/
abbrev andTheory : OpenTheory.{0} where
  Obj _ := Bool
  map _ := id
  par := (· && ·)
  wire := (· && ·)
  plug := (· && ·)

instance : OpenTheory.HasPlugWireFactor andTheory where
  map_id := by intro _ _; rfl
  map_comp := by intro _ _ _ _ _ _; rfl
  map_par := by intro _ _ _ _ _ _ _ _; rfl
  map_wire := by intro _ _ _ _ _ _ _ _ _; rfl
  map_plug := by intro _ _ _ _ _; rfl
  unit := true
  par_assoc := by intro _ _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
  par_comm := by intro _ _ a b; cases a <;> cases b <;> rfl
  par_leftUnit := by intro _ a; cases a <;> rfl
  par_rightUnit := by intro _ a; cases a <;> rfl
  wire_assoc := by intro _ _ _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
  wire_par_superpose := by intro _ _ _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
  wire_comm := by intro _ _ _ a b; cases a <;> cases b <;> rfl
  idWire _ := true
  wire_idWire := by intro _ _ a; cases a <;> rfl
  wire_idWire_right := by intro _ _ a; cases a <;> rfl
  unit_eq := rfl
  plug_eq_wire := by intro _ _ _; rfl
  plug_par_left := by intro _ _ a b k; cases a <;> cases b <;> cases k <;> rfl
  plug_wire_left := by intro _ _ _ a b k; cases a <;> cases b <;> cases k <;> rfl

/-- Running a system against a test conjoins the verdicts. -/
theorem andTheory_seq {Δ Δ' : PortBoundary} (W : andTheory.Obj Δ)
    (K : andTheory.Obj (Δ.swap.tensor Δ')) : andTheory.seq W K = (W && K) := rfl

instance (Ω : PortBoundary) : OpenTheory.TestFactorization andTheory Ω where
  map _ K := ⟨K, fun _ => rfl⟩
  par_left C K := ⟨C && K, fun W => by simp only [andTheory_seq, Bool.and_assoc]⟩
  wire_left C K := ⟨C && K, fun W => by simp only [andTheory_seq, Bool.and_assoc]⟩

/-- Observe the verdict exactly. -/
noncomputable abbrev D : ObsDist Bool := ObsDist.discrete Bool

/-- At grade `0`, `true` does not emulate `false`: the test `true` separates them. -/
example : ¬ EmulatesObs (T := andTheory) (Ω := PortBoundary.empty) D id 0
    (Δ := PortBoundary.empty) true false := fun h =>
  absurd (ObsDist.discrete_le_zero.mp (h true)) (by decide)

/-- At grade `⊤` every pair emulates. -/
example : EmulatesObs (T := andTheory) (Ω := PortBoundary.empty) D id ⊤
    (Δ := PortBoundary.empty) true false := fun _ => le_top

/-- Composites with the same verdict emulate each other at grade `0`, although they differ as
pairs of components. -/
example : EmulatesObs (T := andTheory) (Ω := PortBoundary.empty) D id 0
    (Δ := PortBoundary.tensor PortBoundary.empty PortBoundary.empty)
    (andTheory.par true false) (andTheory.par false true) := fun K =>
  ObsDist.discrete_le_zero.mpr (by cases K <;> rfl)

/-- The composition theorems apply: `false ⊗ W` emulates `false ⊗ W'` for any `W, W'` whose
emulation holds, with the bounds added. -/
example (W W' : andTheory.Obj PortBoundary.empty)
    (h : EmulatesObs (T := andTheory) (Ω := PortBoundary.empty) D id 0 W W') :
    EmulatesObs (T := andTheory) (Ω := PortBoundary.empty) D id (0 + 0)
      (andTheory.par (Δ₁ := PortBoundary.empty) false W)
      (andTheory.par (Δ₁ := PortBoundary.empty) false W') :=
  (EmulatesObs.refl (Δ := PortBoundary.empty) false).par_compose h

/-- Closing a system discards it; open composition is still conjunction. -/
abbrev blindTheory : OpenTheory.{0} where
  Obj _ := Bool
  map _ := id
  par := (· && ·)
  wire := (· && ·)
  plug _ _ := true

instance : OpenTheory.HasUnit blindTheory := ⟨true⟩

/-- Running a system against a test conjoins the verdicts, as in `andTheory`. -/
theorem blindTheory_seq {Δ Δ' : PortBoundary} (W : blindTheory.Obj Δ)
    (K : blindTheory.Obj (Δ.swap.tensor Δ')) : blindTheory.seq W K = (W && K) := rfl

instance (Ω : PortBoundary) : OpenTheory.TestFactorization blindTheory Ω where
  map _ K := ⟨K, fun _ => rfl⟩
  par_left C K := ⟨C && K, fun W => by simp only [blindTheory_seq, Bool.and_assoc]⟩
  wire_left C K := ⟨C && K, fun W => by simp only [blindTheory_seq, Bool.and_assoc]⟩

/-- Every closed-system observation identifies `true` and `false`. -/
example : Emulates (T := blindTheory) (Δ := PortBoundary.empty) true false
    (Observation.eq blindTheory) :=
  ⟨fun _ => Observation.eq_rel.mpr rfl⟩

/-- A test at a boundary still separates them. -/
example : ¬ EmulatesObs (T := blindTheory) (Ω := PortBoundary.empty) D id 0
    (Δ := PortBoundary.empty) true false := fun h =>
  absurd (ObsDist.discrete_le_zero.mp (h true)) (by decide)

/-! ### Converter emulation at a test boundary -/

/-- Test-boundary emulation in `andTheory`, as a graded indistinguishability. -/
noncomputable abbrev I : Indist andTheory ℝ≥0∞ :=
  Indist.ofEmulatesObs (Ω := PortBoundary.empty) D id

/-- The dummy-adversary step at a test boundary: a converter emulation gives, for every
adversary `A`, the simulator `andTheory.wire S A`. -/
example (ideal S A : Bool) :
    ConvEmulatesVia I 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
      (B' := PortBoundary.empty) (andTheory.wire (Δ₁ := PortBoundary.empty)
        (Γ := PortBoundary.empty) (Δ₂ := PortBoundary.empty)
        (andTheory.wire (Δ₁ := PortBoundary.empty) (Γ := PortBoundary.empty)
          (Δ₂ := PortBoundary.empty) ideal S) A)
      ideal (andTheory.wire (Δ₁ := PortBoundary.swap PortBoundary.empty)
        (Γ := PortBoundary.empty) (Δ₂ := PortBoundary.empty) S A) :=
  ConvEmulatesVia.wire_adversary (I := I) (Indist.refl _ _) A

/-- No converter makes the ideal verdict `false` emulate the real verdict `true`: attaching a
converter can only conjoin, and the test `true` separates the runs. -/
example : ¬ ConvEmulates I 0 (Δ := PortBoundary.empty) (B := PortBoundary.empty)
    (B' := PortBoundary.empty) true false := by
  rintro ⟨S, h⟩
  cases S <;>
    exact absurd (ObsDist.discrete_le_zero.mp (Indist.ofEmulatesObs_rel.mp h true)) (by decide)

end Interaction.Open.EmulatesObsExamples

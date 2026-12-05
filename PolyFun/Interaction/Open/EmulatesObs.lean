/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import PolyFun.Interaction.Open.OpenTheory
public import Mathlib.Topology.EMetricSpace.Defs

/-!
# Quantitative emulation at a test boundary

`EmulatesObs D obs ε real ideal` compares two open systems of an `OpenTheory` `T` through an
observation boundary `Ω`. A test of an open system on `Δ` is an open system `K` on
`Δ.swap ⊗ Ω`. The run of `W` against `K` is the sequential composite `T.seq W K`: the system `W`,
seen on `empty ⊗ Δ`, wired with `K` along `Δ`. An observation map `obs : T.Obj Ω → X` reads off
what a run shows, and an extended pseudometric `D : ObsDist X` measures how far two observations
are apart. `real` emulates `ideal` up to `ε` when, for every test, the observations of the two
runs are at distance at most `ε`. At `ε = 0` with the discrete distance this is testing
equivalence.

Emulation up to `ε` is reflexive at `0`, symmetric, and satisfies the triangle inequality with
the bounds added. It is closed under sequential composition in every traced open theory
(`OpenTheory.seq_seq`, from wire associativity). Closure under `map`, parallel composition and
wiring uses `OpenTheory.TestFactorization T Ω`: a test of a composite is a test of the component,
uniformly in the component. The right-hand forms follow from the commutativity laws of `par` and
`wire`.

Unlike `Emulates`, which compares closed systems, this judgment observes at an arbitrary boundary
`Ω`. The difference matters in theories whose closed systems carry no information: in an open
theory built from the Int construction on a traced category, `𝟙 ⟶ 𝟙` can have a single element,
so every observation of closed systems identifies all systems, while a one-bit test boundary
still separates them.

This module is ported from CatCrypt-core, `CatCryptCore/Crypto/OpenTheoryObs.lean` at commit
`841d82d`, Copyright (c) 2026 CatCrypt Contributors, released under the MIT license; the notice
is reproduced in `LICENSES/CatCrypt-MIT.txt`.

## Main definitions

* `Interaction.Open.ObsDist`: an extended pseudometric on `X`, with
  `Interaction.Open.ObsDist.ofEMetric` and `Interaction.Open.ObsDist.discrete`.
* `Interaction.Open.OpenTheory.seq`: sequential composition of an open system with a context.
* `Interaction.Open.OpenTheory.TestFactorization`: tests of `map`, `par` and `wire` composites
  factor through tests of the component.
* `Interaction.Open.EmulatesObs`: quantitative emulation `EmulatesObs D obs ε real ideal`.

## Main statements

* `Interaction.Open.OpenTheory.seq_seq`: sequential composition is associative in a traced open
  theory.
* `Interaction.Open.EmulatesObs.refl`, `symm`, `trans`, `mono`: reflexivity at `0`, symmetry,
  the triangle inequality and monotonicity in `ε`.
* `Interaction.Open.EmulatesObs.seq_left`, `seq_right`, `map`, `par_left`, `par_right`,
  `wire_left`, `wire_right`: closure at the same `ε`.
* `Interaction.Open.EmulatesObs.par_compose`, `wire_compose`, `seq_compose`: the composition
  theorems, with the bounds added.
-/

public section

open scoped ENNReal

universe u

namespace Interaction
namespace Open

/-- An extended pseudometric on `X`, given as data: a distance that vanishes on the diagonal,
is symmetric, and satisfies the triangle inequality. -/
structure ObsDist (X : Type*) where
  /-- The distance of two observations. -/
  dist : X → X → ℝ≥0∞
  /-- The distance of an observation to itself is `0`. -/
  dist_self : ∀ x, dist x x = 0
  /-- The distance is symmetric. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- The triangle inequality. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

namespace ObsDist

/-- The extended distance of a pseudo extended metric space. -/
@[expose] def ofEMetric (X : Type*) [PseudoEMetricSpace X] : ObsDist X where
  dist := edist
  dist_self := edist_self
  dist_comm := edist_comm
  dist_triangle := edist_triangle

open Classical in
/-- The discrete distance: `0` on equal observations, `⊤` otherwise. -/
@[expose] noncomputable def discrete (X : Type*) : ObsDist X where
  dist x y := if x = y then 0 else ⊤
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]

/-- Two observations are at discrete distance at most `0` exactly when they are equal. -/
theorem discrete_le_zero {X : Type*} {x y : X} : (discrete X).dist x y ≤ 0 ↔ x = y := by
  classical
  by_cases h : x = y
  · simp [discrete, h]
  · simp [discrete, h]

end ObsDist

namespace OpenTheory

variable {T : OpenTheory.{u}}

/-- Sequential composition: the open system `W` on `Δ`, seen on `empty ⊗ Δ`, wired with the
context `C` along `Δ`, on the boundary `Δ'`. The run of `W` against a test on `Δ.swap ⊗ Ω` is
`T.seq W K`. -/
@[expose] def seq (T : OpenTheory.{u}) [HasUnit T] {Δ Δ' : PortBoundary} (W : T.Obj Δ)
    (C : T.Obj (Δ.swap.tensor Δ')) : T.Obj Δ' :=
  T.map (PortBoundary.Equiv.tensorEmptyLeft Δ').toHom (T.wire (T.par (HasUnit.unit (T := T)) W) C)

/-- Putting the unit beside an object of `empty ⊗ Δ`, read on `Δ`, gives the object back. -/
theorem par_unit_map_tensorEmptyLeft [IsMonoidal T] {Δ : PortBoundary}
    (Y : T.Obj (PortBoundary.empty.tensor Δ)) :
    T.par (HasUnit.unit (T := T)) (T.map (PortBoundary.Equiv.tensorEmptyLeft Δ).toHom Y) = Y := by
  have h := par_leftUnit (T := T) (T.map (PortBoundary.Equiv.tensorEmptyLeft Δ).toHom Y)
  calc _ = T.mapEquiv (PortBoundary.Equiv.tensorEmptyLeft Δ).symm
        (T.mapEquiv (PortBoundary.Equiv.tensorEmptyLeft Δ)
          (T.par (HasUnit.unit (T := T)) (T.map (PortBoundary.Equiv.tensorEmptyLeft Δ).toHom Y))) :=
        (mapEquiv_symm_cancel _ _).symm
    _ = Y := by rw [h]; exact mapEquiv_symm_cancel _ _

/-- Sequential composition is associative: running `T.seq W C` against `K` is running `W`
against the wiring of `C` with `K`. -/
theorem seq_seq [IsTraced T] {Δ Δ' Δ'' : PortBoundary} (W : T.Obj Δ)
    (C : T.Obj (Δ.swap.tensor Δ')) (K : T.Obj (Δ'.swap.tensor Δ'')) :
    T.seq (T.seq W C) K = T.seq W (T.wire C K) := by
  simp only [seq]
  rw [par_unit_map_tensorEmptyLeft, wire_assoc]

/-- Tests of a `map`, `par` or `wire` composite factor through tests of the component: for a
fixed context and test there is a test of the component with the same run, whatever the
component. -/
class TestFactorization (T : OpenTheory.{u}) [HasUnit T] (Ω : PortBoundary) : Prop where
  /-- Tests of `map f W` factor through tests of `W`. -/
  map : ∀ {Δ Δ' : PortBoundary} (f : PortBoundary.Hom Δ Δ')
    (K : T.Obj (Δ'.swap.tensor Ω)), ∃ K' : T.Obj (Δ.swap.tensor Ω),
      ∀ W : T.Obj Δ, T.seq (T.map f W) K = T.seq W K'
  /-- Tests of `par W C` factor through tests of `W`. -/
  par_left : ∀ {Δ₁ Δ₂ : PortBoundary} (C : T.Obj Δ₂)
    (K : T.Obj ((Δ₁.tensor Δ₂).swap.tensor Ω)), ∃ K' : T.Obj (Δ₁.swap.tensor Ω),
      ∀ W : T.Obj Δ₁, T.seq (T.par W C) K = T.seq W K'
  /-- Tests of `wire W C` factor through tests of `W`. -/
  wire_left : ∀ {Δ₁ Γ Δ₂ : PortBoundary} (C : T.Obj (Γ.swap.tensor Δ₂))
    (K : T.Obj ((Δ₁.tensor Δ₂).swap.tensor Ω)),
      ∃ K' : T.Obj ((Δ₁.tensor Γ).swap.tensor Ω),
      ∀ W : T.Obj (Δ₁.tensor Γ), T.seq (T.wire W C) K = T.seq W K'

end OpenTheory

variable {T : OpenTheory.{u}}

/-- Quantitative emulation: `real` emulates `ideal` up to `ε` when, for every test `K`, the
observations of the runs of `real` and `ideal` against `K` are at distance at most `ε`. -/
@[expose] def EmulatesObs [OpenTheory.HasUnit T] {Ω : PortBoundary} {X : Type*} (D : ObsDist X)
    (obs : T.Obj Ω → X) (ε : ℝ≥0∞) {Δ : PortBoundary} (real ideal : T.Obj Δ) : Prop :=
  ∀ K : T.Obj (Δ.swap.tensor Ω), D.dist (obs (T.seq real K)) (obs (T.seq ideal K)) ≤ ε

namespace EmulatesObs

variable {Ω : PortBoundary} {X : Type*} {D : ObsDist X} {Δ : PortBoundary}

section Unit

variable [OpenTheory.HasUnit T] {obs : T.Obj Ω → X}

/-- Every open system emulates itself up to `0`. -/
theorem refl (W : T.Obj Δ) : EmulatesObs D obs 0 W W := fun K => by
  rw [D.dist_self]

/-- Emulation up to `ε` is symmetric. -/
theorem symm {ε : ℝ≥0∞} {W₁ W₂ : T.Obj Δ} (h : EmulatesObs D obs ε W₁ W₂) :
    EmulatesObs D obs ε W₂ W₁ := fun K => by
  rw [D.dist_comm]
  exact h K

/-- Emulation up to `ε` is monotone in `ε`. -/
theorem mono {ε ε' : ℝ≥0∞} {W₁ W₂ : T.Obj Δ} (h : EmulatesObs D obs ε W₁ W₂) (hε : ε ≤ ε') :
    EmulatesObs D obs ε' W₁ W₂ := fun K => (h K).trans hε

/-- The triangle inequality: the bounds add. -/
theorem trans {ε₁ ε₂ : ℝ≥0∞} {W₁ W₂ W₃ : T.Obj Δ} (h₁₂ : EmulatesObs D obs ε₁ W₁ W₂)
    (h₂₃ : EmulatesObs D obs ε₂ W₂ W₃) : EmulatesObs D obs (ε₁ + ε₂) W₁ W₃ := fun K =>
  (D.dist_triangle _ _ _).trans (add_le_add (h₁₂ K) (h₂₃ K))

variable [OpenTheory.TestFactorization T Ω]

/-- Emulation up to `ε` is invariant under `map`. -/
theorem map {Δ' : PortBoundary} {ε : ℝ≥0∞} (f : PortBoundary.Hom Δ Δ')
    {real ideal : T.Obj Δ} (h : EmulatesObs D obs ε real ideal) :
    EmulatesObs D obs ε (T.map f real) (T.map f ideal) := fun K => by
  obtain ⟨K', hK'⟩ := OpenTheory.TestFactorization.map f K
  rw [hK', hK']
  exact h K'

/-- Putting a context `C` in parallel on the right preserves emulation up to `ε`. -/
theorem par_left {Δ₂ : PortBoundary} {ε : ℝ≥0∞} {real ideal : T.Obj Δ}
    (h : EmulatesObs D obs ε real ideal) (C : T.Obj Δ₂) :
    EmulatesObs D obs ε (T.par real C) (T.par ideal C) := fun K => by
  obtain ⟨K', hK'⟩ := OpenTheory.TestFactorization.par_left C K
  rw [hK', hK']
  exact h K'

/-- Wiring a context `C` on the right preserves emulation up to `ε`. -/
theorem wire_left {Δ₁ Γ Δ₂ : PortBoundary} {ε : ℝ≥0∞} {real ideal : T.Obj (Δ₁.tensor Γ)}
    (h : EmulatesObs D obs ε real ideal) (C : T.Obj (Γ.swap.tensor Δ₂)) :
    EmulatesObs D obs ε (T.wire real C) (T.wire ideal C) := fun K => by
  obtain ⟨K', hK'⟩ := OpenTheory.TestFactorization.wire_left C K
  rw [hK', hK']
  exact h K'

end Unit

section Monoidal

variable [OpenTheory.IsMonoidal T] {obs : T.Obj Ω → X} [OpenTheory.TestFactorization T Ω]

/-- Putting a context `C` in parallel on the left preserves emulation up to `ε`. -/
theorem par_right {Δ₁ : PortBoundary} {ε : ℝ≥0∞} (C : T.Obj Δ₁)
    {real ideal : T.Obj Δ} (h : EmulatesObs D obs ε real ideal) :
    EmulatesObs D obs ε (T.par C real) (T.par C ideal) := by
  rw [← OpenTheory.par_comm real C, ← OpenTheory.par_comm ideal C]
  exact (h.par_left C).map _

/-- The composition theorem for `par`: the bounds add. -/
theorem par_compose {Δ₂ : PortBoundary} {ε₁ ε₂ : ℝ≥0∞}
    {real₁ ideal₁ : T.Obj Δ} {real₂ ideal₂ : T.Obj Δ₂} (h₁ : EmulatesObs D obs ε₁ real₁ ideal₁)
    (h₂ : EmulatesObs D obs ε₂ real₂ ideal₂) :
    EmulatesObs D obs (ε₁ + ε₂) (T.par real₁ real₂) (T.par ideal₁ ideal₂) :=
  (h₁.par_left real₂).trans (par_right ideal₁ h₂)

end Monoidal

section Traced

variable [OpenTheory.IsTraced T] {obs : T.Obj Ω → X}

/-- Sequential composition with a context on the right preserves emulation up to `ε`. -/
theorem seq_left {Δ' : PortBoundary} {ε : ℝ≥0∞}
    {real ideal : T.Obj Δ} (h : EmulatesObs D obs ε real ideal)
    (C : T.Obj (Δ.swap.tensor Δ')) : EmulatesObs D obs ε (T.seq real C) (T.seq ideal C) :=
  fun K => by
    rw [OpenTheory.seq_seq, OpenTheory.seq_seq]
    exact h _

variable [OpenTheory.TestFactorization T Ω]

/-- Wiring a context `C` on the left preserves emulation up to `ε`. -/
theorem wire_right {Δ₁ Γ Δ₂ : PortBoundary} {ε : ℝ≥0∞}
    (C : T.Obj (Δ₁.tensor Γ)) {real ideal : T.Obj (Γ.swap.tensor Δ₂)}
    (h : EmulatesObs D obs ε real ideal) :
    EmulatesObs D obs ε (T.wire C real) (T.wire C ideal) := by
  rw [OpenTheory.wire_comm C real, OpenTheory.wire_comm C ideal]
  exact ((h.map _).wire_left _).map _

/-- Sequential composition with a context on the left preserves emulation up to `ε`. -/
theorem seq_right {Δ₀ : PortBoundary} {ε : ℝ≥0∞} (W : T.Obj Δ₀)
    {real ideal : T.Obj (Δ₀.swap.tensor Δ)} (h : EmulatesObs D obs ε real ideal) :
    EmulatesObs D obs ε (T.seq W real) (T.seq W ideal) :=
  (h.wire_right _).map _

/-- The composition theorem for `wire`: the bounds add. -/
theorem wire_compose {Δ₁ Γ Δ₂ : PortBoundary} {ε₁ ε₂ : ℝ≥0∞}
    {real₁ ideal₁ : T.Obj (Δ₁.tensor Γ)} {real₂ ideal₂ : T.Obj (Γ.swap.tensor Δ₂)}
    (h₁ : EmulatesObs D obs ε₁ real₁ ideal₁) (h₂ : EmulatesObs D obs ε₂ real₂ ideal₂) :
    EmulatesObs D obs (ε₁ + ε₂) (T.wire real₁ real₂) (T.wire ideal₁ ideal₂) :=
  (h₁.wire_left real₂).trans (wire_right ideal₁ h₂)

/-- The composition theorem for sequential composition: the bounds add. -/
theorem seq_compose {Δ' : PortBoundary} {ε₁ ε₂ : ℝ≥0∞}
    {real₁ ideal₁ : T.Obj Δ} {real₂ ideal₂ : T.Obj (Δ.swap.tensor Δ')}
    (h₁ : EmulatesObs D obs ε₁ real₁ ideal₁) (h₂ : EmulatesObs D obs ε₂ real₂ ideal₂) :
    EmulatesObs D obs (ε₁ + ε₂) (T.seq real₁ real₂) (T.seq ideal₁ ideal₂) :=
  (h₁.seq_left real₂).trans (seq_right ideal₁ h₂)

end Traced

end EmulatesObs

end Open
end Interaction

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import PolyFun.Control.Monad.Measure.EvalDistEq
public import ToCslib.MeasureTheory.Measure.Coupling
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Measure-theoretic relational program logic

`ExpectationWP.RelWP mx my R` asks for a coupling of the successful-output measures of two
computations, possibly in different monads. The relation `R` must hold almost everywhere under
the joint measure (`ExpectationWP.CouplingPost`). This also expresses relations between
continuous outputs, where each individual pair can have mass zero.

Both marginals have the total mass of the joint measure. Thus even the postcondition `True`
requires equal successful-output masses, and for `True` this condition suffices
(`ExpectationWP.relWP_true_iff`). The quantitative judgment `ExpectationWP.eRelWP` takes the
supremum of the lower integrals of a reward over all couplings. When the masses differ there
are no couplings, so this supremum is zero for every reward.

An almost-sure equality under a coupling makes its marginals equal in the chosen measurable
space (`ExpectationWP.CouplingPost.eq`). For lawful semantics, proving this in the discrete
structure gives equality in distribution (`EvalDistEq.of_coupling`, `EvalDistEq.of_relWP_eq`).
Conversely, for computations equal in distribution, the diagonal coupling witnesses `RelWP`
when the diagonal is measurable (`EvalDistEq.relWP_eq`), or when singletons are measurable and
the common law concentrates on a countable set (`EvalDistEq.relWP_eq_of_ae_mem_countable`).

The sequential rules are in `PolyFun.Control.Monad.Measure.Relational.Bind`.
`ExpectationWP.couplingAlgebra`, in `PolyFun.Control.Monad.Measure.Relational.Algebra`, gives the
abstract `MAlgRelOrdered.RelWP` the coupling interpretation for monads with lawful, countably
concentrated semantics.

A coupling also bounds events. Take measurable sets `s` and `u` on the left and `t` on the
right. If every related pair `(a, b)` with `a ∈ s` has `b ∈ t` or `a ∈ u`, then the left mass of
`s` is at most the right mass of `t` plus the left mass of `u`. If instead every related pair
with `b ∈ t` has `a ∈ s` or `a ∈ u`, then the right mass of `t` is at most the left mass of `s`
plus the left mass of `u`. In both bounds the error term `u` is on the left.

Three constructors build couplings. `ExpectationWP.CouplingPost.and_of_ae_left` adds to a
postcondition a left predicate that holds almost everywhere. `ExpectationWP.relWP_of_joint`
reads a computation of pairs whose marginal laws are the two given laws as a coupling.
`ExpectationWP.couplingPost_of_map_restrict_le` builds a coupling from domination: given a
measurable event `G` and a measurable map `g` with `(μ.restrict G).map g ≤ ν` and equal finite
masses, the coupling relates every `a ∈ G` to `g a` almost surely.

## Main definitions

* `ExpectationWP.CouplingPost`: some coupling of two measures satisfies a relation almost
  everywhere.
* `ExpectationWP.RelWP`: `CouplingPost` for the successful-output measures of two computations.
* `ExpectationWP.eRelWP`: the supremum, over couplings of the two output measures, of the lower
  integral of a reward.

## Main statements

* `ExpectationWP.relWP_true_iff`: the always-true relation has a coupling exactly when the
  two successful-output measures have the same total mass.
* `ExpectationWP.CouplingPost.eq`: a coupling concentrated on the diagonal has equal marginals.
* `EvalDistEq.of_relWP_eq`: under lawful semantics, an equality coupling in the discrete
  structure gives equality in distribution.
* `EvalDistEq.relWP_eq`: under lawful semantics, equality in distribution gives an equality
  coupling when the diagonal is measurable.
* `ExpectationWP.CouplingPost.apply_le_add`: the event bound `μ s ≤ ν t + μ u`.
* `ExpectationWP.CouplingPost.apply_right_le_add`: the event bound `ν t ≤ μ s + μ u`.
* `ExpectationWP.RelWP.prEvent_le_add` and `ExpectationWP.RelWP.prEvent_right_le_add`: the same
  two bounds for the event probabilities (`prEvent`) of related computations.
* `ExpectationWP.couplingPost_dirac_right_iff`: for a predicate `p` on the left that defines a
  measurable set, a measure is coupled with a Dirac measure under `p` exactly when it has mass
  one and satisfies `p` almost everywhere.
* `ExpectationWP.couplingPost_of_map_restrict_le`: a coupling from domination of the restricted
  pushforward.
* `ExpectationWP.relWP_of_joint`: a computation of pairs with the given marginal laws gives a
  coupling.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

universe u v w x w₁ w₂

namespace ExpectationWP

variable {α : Type u} {β : Type v}
variable [MeasurableSpace α] [MeasurableSpace β]

/-- A relation holds under some coupling of `μ` and `ν`, almost everywhere. -/
def CouplingPost (μ : Measure α) (ν : Measure β) (R : α → β → Prop) : Prop :=
  ∃ c : Measure.Coupling μ ν, ∀ᵐ z ∂c.joint, R z.1 z.2

/-- Some coupling of the two successful-output measures satisfies `R` almost everywhere. -/
def RelWP {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    (mx : m₁ α) (my : m₂ β) (R : α → β → Prop) : Prop :=
  CouplingPost (evalDist mx) (evalDist my) R

/-- The supremum of the lower integral of `g` over couplings of the two successful-output
measures. An empty family of couplings gives zero. -/
noncomputable def eRelWP {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ c : Measure.Coupling (evalDist mx) (evalDist my), ∫⁻ z, g z.1 z.2 ∂c.joint

/-- Postcondition monotonicity for measure couplings. -/
theorem CouplingPost.mono {μ : Measure α} {ν : Measure β} {R S : α → β → Prop}
    (h : CouplingPost μ ν R) (hRS : ∀ a b, R a b → S a b) :
    CouplingPost μ ν S := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun z hz => hRS z.1 z.2 hz⟩

/-- Implication of relations preserves a measure-theoretic relational judgment. -/
theorem relWP_mono {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    {mx : m₁ α} {my : m₂ β} {R S : α → β → Prop}
    (h : RelWP mx my R) (hRS : ∀ a b, R a b → S a b) : RelWP mx my S :=
  h.mono hRS

/-- Quantitative post-expectation monotonicity. -/
@[gcongr low]
theorem eRelWP_mono {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    (mx : m₁ α) (my : m₂ β) {g h : α → β → ℝ≥0∞}
    (hgh : ∀ a b, g a b ≤ h a b) :
    eRelWP mx my g ≤ eRelWP mx my h := by
  refine iSup_mono fun c => ?_
  exact lintegral_mono fun z => hgh z.1 z.2

/-- Integrating the reward under any one coupling gives a lower bound on `eRelWP`. -/
theorem le_eRelWP_of_isCoupling {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞)
    (c : Measure.Coupling (evalDist mx) (evalDist my)) :
    (∫⁻ z, g z.1 z.2 ∂c.joint) ≤ eRelWP mx my g :=
  le_iSup (fun c' : Measure.Coupling (evalDist mx) (evalDist my) ↦
    ∫⁻ z, g z.1 z.2 ∂c'.joint) c

/-- The Dirac coupling gives the expected lower bound for two pure computations. -/
theorem le_eRelWP_pure_pure
    {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulPureEvalDistSemantics m₁] [LawfulPureEvalDistSemantics m₂]
    (a : α) (b : β) (g : α → β → ℝ≥0∞)
    (hg : Measurable fun z : α × β => g z.1 z.2) :
    g a b ≤ eRelWP (pure a : m₁ α) (pure b : m₂ β) g := by
  rw [eRelWP, evalDist_pure, evalDist_pure]
  have h := le_iSup
    (fun c : Measure.Coupling (Measure.dirac a) (Measure.dirac b) ↦
      ∫⁻ z, g z.1 z.2 ∂c.joint)
    (Measure.Coupling.dirac a b)
  rw [Measure.Coupling.dirac_joint] at h
  rw [lintegral_dirac' (a, b) hg] at h
  exact h

/-- Pure computations satisfy a measurable relation that holds at their returned pair. -/
theorem relWP_pure_pure
    {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulPureEvalDistSemantics m₁] [LawfulPureEvalDistSemantics m₂]
    (a : α) (b : β) {R : α → β → Prop}
    (hMeasurable : MeasurableSet {z : α × β | R z.1 z.2}) (hR : R a b) :
    RelWP (pure a : m₁ α) (pure b : m₂ β) R := by
  simp only [RelWP, evalDist_pure]
  refine ⟨Measure.Coupling.dirac a b, ?_⟩
  exact (ae_dirac_iff hMeasurable).2 hR

/-- When the diagonal is measurable, the diagonal coupling witnesses almost-sure equality. -/
theorem couplingPost_refl [MeasurableEq α] (μ : Measure α) : CouplingPost μ μ (· = ·) := by
  refine ⟨Measure.Coupling.refl μ, ?_⟩
  exact (ae_map_iff (μ := μ) (measurable_id.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_snd)).2
    (Filter.Eventually.of_forall fun _ => rfl)

/-- Countable concentration suffices for reflexivity even when equality is not globally
measurable in the product space. -/
theorem couplingPost_refl_of_ae_mem_countable [MeasurableSingletonClass α]
    (μ : Measure α) {s : Set α} (hs : s.Countable) (hμ : ∀ᵐ a ∂μ, a ∈ s) :
    CouplingPost μ μ (· = ·) := by
  have hevent : MeasurableSet {z : α × α | (z.1 ∈ s ∧ z.2 ∈ s) ∧ z.1 = z.2} :=
    Set.Countable.measurableSet ((hs.prod hs).mono fun _ hz ↦ hz.1)
  refine ⟨Measure.Coupling.refl μ, ?_⟩
  rw [Measure.Coupling.refl_joint]
  exact ((ae_map_iff (μ := μ) (measurable_id.prodMk measurable_id).aemeasurable
    hevent).2 (hμ.mono fun _ ha ↦ ⟨⟨ha, ha⟩, rfl⟩)).mono fun _ h ↦ h.2

/-- With a measurable diagonal, a computation is related to itself by equality. -/
theorem relWP_refl {m : Type u → Type w₁} [EvalDistSemantics m] [MeasurableEq α] (mx : m α) :
    RelWP mx mx (· = ·) :=
  couplingPost_refl (evalDist mx)

/-- A countably concentrated output law admits a reflexive relational witness. -/
theorem relWP_refl_of_ae_mem_countable {m : Type u → Type w₁}
    [EvalDistSemantics m] [MeasurableSingletonClass α]
    (mx : m α) {s : Set α} (hs : s.Countable) (h : ∀ᵐ a ∂evalDist mx, a ∈ s) :
    RelWP mx mx (· = ·) := couplingPost_refl_of_ae_mem_countable (evalDist mx) hs h

/-- A zero post-expectation has zero coupled expectation, including when no coupling exists. -/
@[simp]
theorem eRelWP_zero {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] (mx : m₁ α) (my : m₂ β) :
    eRelWP mx my (fun _ _ ↦ 0) = 0 := by
  simp [eRelWP]

/-- Coupling semantics cannot relate unequal successful-output masses. -/
theorem not_relWP_of_mass_ne {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] (mx : m₁ α) (my : m₂ β)
    (h : evalDist mx Set.univ ≠ evalDist my Set.univ) (R : α → β → Prop) : ¬RelWP mx my R := by
  rintro ⟨c, _⟩
  exact h c.isCoupling.apply_univ_eq

/-- The quantitative supremum is zero when unequal masses leave no coupling witnesses. -/
theorem eRelWP_eq_zero_of_mass_ne {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] (mx : m₁ α) (my : m₂ β)
    (h : evalDist mx Set.univ ≠ evalDist my Set.univ) (g : α → β → ℝ≥0∞) :
    eRelWP mx my g = 0 := by
  let : IsEmpty (Measure.Coupling (evalDist mx) (evalDist my)) :=
    ⟨fun c ↦ h c.isCoupling.apply_univ_eq⟩
  simp [eRelWP]

/-- Coupled expectations respect any pointwise constant upper bound. -/
theorem eRelWP_le {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞) (bound : ℝ≥0∞)
    (h : ∀ a b, g a b ≤ bound) : eRelWP mx my g ≤ bound := by
  refine iSup_le fun c ↦ ?_
  calc
    (∫⁻ z, g z.1 z.2 ∂c.joint) ≤ ∫⁻ _ : α × β, bound ∂c.joint :=
      lintegral_mono fun z ↦ h z.1 z.2
    _ = bound * evalDist mx Set.univ := by
      rw [lintegral_const, c.isCoupling.joint_apply_univ_eq_left]
    _ ≤ bound := mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx)

/-- Pure computations have their exact coupled post-expectation. -/
@[simp]
theorem eRelWP_pure_pure [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulPureEvalDistSemantics m₁] [LawfulPureEvalDistSemantics m₂]
    (a : α) (b : β) (g : α → β → ℝ≥0∞) :
    eRelWP (pure a : m₁ α) (pure b : m₂ β) g = g a b := by
  rw [eRelWP, evalDist_pure, evalDist_pure]
  apply le_antisymm
  · refine iSup_le fun c ↦ ?_
    apply le_of_eq
    calc
      (∫⁻ z, g z.1 z.2 ∂c.joint) = ∫⁻ _ : α × β, g a b ∂c.joint :=
        lintegral_congr_ae ((c.isCoupling.ae_eq_pair_of_dirac a b).mono fun z hz ↦ by rw [hz])
      _ = g a b := by
        rw [lintegral_const, c.isCoupling.joint_apply_univ_eq_left, measure_univ, mul_one]
  · simpa only [Measure.Coupling.dirac_joint, lintegral_dirac] using le_iSup
      (fun c : Measure.Coupling (Measure.dirac a) (Measure.dirac b) ↦
        ∫⁻ z, g z.1 z.2 ∂c.joint) (Measure.Coupling.dirac a b)

/-- With measurable singletons, two pure computations satisfy `R` exactly when their
returned values do. -/
@[simp]
theorem relWP_pure_pure_iff [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulPureEvalDistSemantics m₁] [LawfulPureEvalDistSemantics m₂]
    (a : α) (b : β) (R : α → β → Prop) :
    RelWP (pure a : m₁ α) (pure b : m₂ β) R ↔ R a b := by
  rw [RelWP, evalDist_pure, evalDist_pure, CouplingPost]
  constructor
  · rintro ⟨c, hc⟩
    have hpair := c.isCoupling.ae_eq_pair_of_dirac a b
    obtain ⟨z, hz, hR⟩ := (hpair.and hc).exists
    simpa [hz] using hR
  · intro hR
    exact ⟨Measure.Coupling.dirac a b, by simp [hR]⟩

/-! ## Total mass, pushforwards and functional composition -/

/-- Two finite measures are related by the trivial relation exactly when they have the same total
mass; the normalized product is the witness. -/
theorem couplingPost_true_iff {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : CouplingPost μ ν (fun _ _ ↦ True) ↔ μ Set.univ = ν Set.univ :=
  ⟨fun ⟨c, _⟩ ↦ c.isCoupling.apply_univ_eq,
    fun h ↦ ⟨⟨_, Measure.IsCoupling.smul_prod μ ν h⟩, Filter.Eventually.of_forall fun _ ↦ trivial⟩⟩

/-- Two computations are related by the trivial relation exactly when they have the same
successful-output mass. -/
theorem relWP_true_iff {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] (mx : m₁ α) (my : m₂ β) :
    RelWP mx my (fun _ _ ↦ True) ↔ evalDist mx Set.univ = evalDist my Set.univ :=
  couplingPost_true_iff

/-! ## Coupling constructors -/

/-- A coupling postcondition can be strengthened by a predicate that holds almost everywhere on
the left side. The predicate need not be measurable. -/
theorem CouplingPost.and_of_ae_left {μ : Measure α} {ν : Measure β} {R : α → β → Prop}
    {p : α → Prop} (h : CouplingPost μ ν R) (hp : ∀ᵐ a ∂μ, p a) :
    CouplingPost μ ν (fun a b => p a ∧ R a b) := by
  obtain ⟨c, hc⟩ := h
  have hfst : ∀ᵐ z ∂c.joint, p z.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [show c.joint.map Prod.fst = μ from c.isCoupling.fst_eq]
    exact hp
  exact ⟨c, hfst.and hc⟩

/-- **Coupling from domination.** Let `G` be a measurable event of the left side and `g` a
measurable map. Suppose that the image of `μ` restricted to `G` under `g` is at most `ν`. Suppose
also that `μ` and `ν` have the same finite total mass. Then some coupling relates every `a ∈ G` to
`g a` almost surely. -/
theorem couplingPost_of_map_restrict_le [MeasurableEq β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure ν] {G : Set α} (hG : MeasurableSet G) {g : α → β} (hg : Measurable g)
    (hle : (μ.restrict G).map g ≤ ν) (hmass : μ Set.univ = ν Set.univ) :
    CouplingPost μ ν (fun a b => a ∈ G → b = g a) := by
  have : IsFiniteMeasure μ := ⟨by rw [hmass]; exact measure_lt_top ν _⟩
  have : IsFiniteMeasure ((μ.restrict G).map g) := isFiniteMeasure_of_le ν hle
  have : IsFiniteMeasure (ν - (μ.restrict G).map g) := isFiniteMeasure_of_le ν Measure.sub_le
  have hmass' : (μ.restrict Gᶜ) Set.univ = (ν - (μ.restrict G).map g) Set.univ := by
    rw [Measure.restrict_apply_univ, Measure.sub_apply MeasurableSet.univ hle,
      measure_compl hG (measure_ne_top μ G), hmass, Measure.map_apply hg MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ]
  have h₁ := Measure.IsCoupling.graph (μ.restrict G) hg
  have h₂ := Measure.IsCoupling.smul_prod (μ.restrict Gᶜ) (ν - (μ.restrict G).map g) hmass'
  have hS : MeasurableSet {z : α × β | z.1 ∈ G → z.2 = g z.1} :=
    (hG.preimage measurable_fst).compl.union
      (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)) |>.congr
      (by ext z; simp [imp_iff_not_or])
  refine ⟨⟨(μ.restrict G).map (fun a => (a, g a)) + ((μ.restrict Gᶜ) Set.univ)⁻¹ •
    (μ.restrict Gᶜ).prod (ν - (μ.restrict G).map g), ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Measure.fst_add, h₁.fst_eq, h₂.fst_eq, Measure.restrict_add_restrict_compl hG]
  · rw [Measure.snd_add, h₁.snd_eq, h₂.snd_eq, add_comm, Measure.sub_add_cancel_of_le hle]
  · refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · exact (ae_map_iff (measurable_id.prodMk hg).aemeasurable hS).2
        (Filter.Eventually.of_forall fun _ _ => rfl)
    · filter_upwards [h₂.ae_mem_prod hG.compl MeasurableSet.univ (ae_restrict_mem hG.compl)
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _)] with z hz hzG
      exact absurd hzG hz.1

/-- **Coupling from a joint computation.** Suppose that a computation of pairs has the law of `mx`
in its first component and the law of `my` in its second. Suppose also that its pairs satisfy
`R` almost surely. Then `mx` and `my` are related by `R`. The map `<$>` puts both output types in
one universe. -/
theorem relWP_of_joint {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    {m₁ : Type u → Type w₁} {m₂ : Type u → Type w₂} {m₃ : Type u → Type w}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] [Monad m₃] [LawfulMonad m₃]
    [EvalDistSemantics m₃] [LawfulEvalDistSemantics m₃] {mx : m₁ α} {my : m₂ β}
    {R : α → β → Prop} (mj : m₃ (α × β)) (h₁ : evalDist (Prod.fst <$> mj) = evalDist mx)
    (h₂ : evalDist (Prod.snd <$> mj) = evalDist my) (hR : ∀ᵐ z ∂evalDist mj, R z.1 z.2) :
    RelWP mx my R := by
  refine ⟨⟨evalDist mj, ⟨?_, ?_⟩⟩, hR⟩
  · rw [Measure.fst, ← evalDist_map mj measurable_fst, h₁]
  · rw [Measure.snd, ← evalDist_map mj measurable_snd, h₂]

variable {γ : Type w} {δ : Type x} [MeasurableSpace γ] [MeasurableSpace δ]

/-- Measurable maps of both sides transport a coupling, provided the target relation is
measurable and implied on the image of the source relation. -/
theorem CouplingPost.map {μ : Measure α} {ν : Measure β} {R : α → β → Prop}
    (h : CouplingPost μ ν R) {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g)
    {S : γ → δ → Prop} (hS : MeasurableSet {z : γ × δ | S z.1 z.2})
    (hRS : ∀ a b, R a b → S (f a) (g b)) : CouplingPost (μ.map f) (ν.map g) S := by
  obtain ⟨c, hc⟩ := h
  have hpair : Measurable fun z : α × β ↦ (f z.1, g z.2) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  exact ⟨c.map f g hf hg, (ae_map_iff hpair.aemeasurable hS).2
    (hc.mono fun z hz ↦ hRS z.1 z.2 hz)⟩

/-- A coupling of `μ` and `ν` composes with a coupling of `ν` and `ρ` concentrated on the graph of
a measurable map `g`. The composite relation is any measurable relation implied by `R a b` at
`(a, g b)`. -/
theorem CouplingPost.trans_graph {μ : Measure α} {ν : Measure β} {ρ : Measure δ}
    {R : α → β → Prop} (h : CouplingPost μ ν R) {g : β → δ} (hg : Measurable g)
    (h' : CouplingPost ν ρ fun b d ↦ d = g b) {S : α → δ → Prop}
    (hS : MeasurableSet {z : α × δ | S z.1 z.2}) (hRS : ∀ a b, R a b → S a (g b)) :
    CouplingPost μ ρ S := by
  obtain ⟨c', hc'⟩ := h'
  rw [c'.isCoupling.eq_map_of_ae_eq hg hc', ← Measure.map_id (μ := μ)]
  exact h.map measurable_id hg hS hRS

/-- A coupling concentrated on the diagonal has equal marginals. The diagonal need not be a
measurable set. -/
theorem CouplingPost.eq {μ ν : Measure α} (h : CouplingPost μ ν (· = ·)) : μ = ν :=
  let ⟨c, hc⟩ := h
  c.isCoupling.eq_of_ae_eq hc

/-- With a measurable diagonal, two measures are related by equality exactly when they are
equal. -/
theorem couplingPost_eq_iff [MeasurableEq α] {μ ν : Measure α} :
    CouplingPost μ ν (· = ·) ↔ μ = ν :=
  ⟨CouplingPost.eq, fun h ↦ h ▸ couplingPost_refl μ⟩

/-- Computations related by equality have the same output measure in the chosen measurable
structure. The diagonal need not be a measurable set. -/
theorem RelWP.evalDist_eq {m₁ : Type u → Type w₁} {m₂ : Type u → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] {mx : m₁ α} {my : m₂ α}
    (h : RelWP mx my (· = ·)) : evalDist mx = evalDist my :=
  CouplingPost.eq h

/-! ## Event bounds and Dirac marginals -/

/-- Let `s` and `u` be events of the left side, with `u` exceptional, and let `t` be an event of
the right side. Suppose that every related pair with `a ∈ s` has `b ∈ t` or `a ∈ u`.
Then, under a coupling, `s` has at most the mass of `t` plus the mass of `u`. -/
theorem CouplingPost.apply_le_add {μ : Measure α} {ν : Measure β} {R : α → β → Prop}
    (h : CouplingPost μ ν R) {s u : Set α} {t : Set β} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hu : MeasurableSet u)
    (hR : ∀ a b, R a b → a ∈ s → b ∈ t ∨ a ∈ u) : μ s ≤ ν t + μ u := by
  obtain ⟨c, hc⟩ := h
  have hle : c.joint (Prod.fst ⁻¹' s) ≤ c.joint (Prod.snd ⁻¹' t ∪ Prod.fst ⁻¹' u) :=
    measure_mono_ae (hc.mono fun z hz hzs => hR z.1 z.2 hz hzs)
  calc μ s = c.joint (Prod.fst ⁻¹' s) := by
        rw [← Measure.fst_apply hs, c.isCoupling.fst_eq]
    _ ≤ c.joint (Prod.snd ⁻¹' t) + c.joint (Prod.fst ⁻¹' u) :=
        hle.trans (measure_union_le _ _)
    _ = ν t + μ u := by
        rw [← Measure.snd_apply ht, ← Measure.fst_apply hu, c.isCoupling.snd_eq,
          c.isCoupling.fst_eq]

/-- Let `t` be an event of the right side, and let `s` and `u` be events of the left side, with
`u` exceptional. Suppose that every related pair with `b ∈ t` has `a ∈ s` or `a ∈ u`.
Then, under a coupling, `t` has at most the mass of `s` plus the mass of `u`. -/
theorem CouplingPost.apply_right_le_add {μ : Measure α} {ν : Measure β} {R : α → β → Prop}
    (h : CouplingPost μ ν R) {s u : Set α} {t : Set β} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hu : MeasurableSet u)
    (hR : ∀ a b, R a b → b ∈ t → a ∈ s ∨ a ∈ u) : ν t ≤ μ s + μ u := by
  obtain ⟨c, hc⟩ := h
  have hle : c.joint (Prod.snd ⁻¹' t) ≤ c.joint (Prod.fst ⁻¹' s ∪ Prod.fst ⁻¹' u) :=
    measure_mono_ae (hc.mono fun z hz hzt => hR z.1 z.2 hz hzt)
  calc ν t = c.joint (Prod.snd ⁻¹' t) := by
        rw [← Measure.snd_apply ht, c.isCoupling.snd_eq]
    _ ≤ c.joint (Prod.fst ⁻¹' s) + c.joint (Prod.fst ⁻¹' u) :=
        hle.trans (measure_union_le _ _)
    _ = μ s + μ u := by
        rw [← Measure.fst_apply hs, ← Measure.fst_apply hu, c.isCoupling.fst_eq]

/-- Let `p` be an event of the left output, `q` an event of the right output, and `bad` an
exceptional event of the left output. Suppose that every related pair with `p a` has `q b` or
`bad a`. Then, for related computations, `p` is at most as probable as `q`, up to the probability
of `bad`. -/
theorem RelWP.prEvent_le_add {m₁ : Type → Type w₁} {m₂ : Type → Type w₂}
    [Monad m₁] [Monad m₂] [LawfulMonad m₁] [LawfulMonad m₂]
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {mx : m₁ α} {my : m₂ β}
    {R : α → β → Prop} (h : RelWP mx my R) {p bad : α → Prop} {q : β → Prop}
    (hp : Measurable p) (hq : Measurable q) (hbad : Measurable bad)
    (hR : ∀ a b, R a b → p a → q b ∨ bad a) :
    prEvent (p <$> mx) ≤ prEvent (q <$> my) + prEvent (bad <$> mx) := by
  rw [prEvent_eq_evalDist mx p hp, prEvent_eq_evalDist my q hq, prEvent_eq_evalDist mx bad hbad]
  exact CouplingPost.apply_le_add h hp.setOf hq.setOf hbad.setOf hR

/-- Let `q` be an event of the right output, `p` an event of the left output, and `bad` an
exceptional event of the left output. Suppose that every related pair with `q b` has `p a` or
`bad a`. Then, for related computations, `q` is at most as probable as `p`, up to the probability
of `bad`. -/
theorem RelWP.prEvent_right_le_add {m₁ : Type → Type w₁} {m₂ : Type → Type w₂}
    [Monad m₁] [Monad m₂] [LawfulMonad m₁] [LawfulMonad m₂]
    [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {mx : m₁ α} {my : m₂ β}
    {R : α → β → Prop} (h : RelWP mx my R) {p bad : α → Prop} {q : β → Prop}
    (hp : Measurable p) (hq : Measurable q) (hbad : Measurable bad)
    (hR : ∀ a b, R a b → q b → p a ∨ bad a) :
    prEvent (q <$> my) ≤ prEvent (p <$> mx) + prEvent (bad <$> mx) := by
  rw [prEvent_eq_evalDist mx p hp, prEvent_eq_evalDist my q hq, prEvent_eq_evalDist mx bad hbad]
  exact CouplingPost.apply_right_le_add h hp.setOf hq.setOf hbad.setOf hR

/-- Consider a relation that reads only the left side. A measure is coupled with a Dirac measure
under this relation exactly when it has mass one and the predicate holds almost everywhere. -/
theorem couplingPost_dirac_right_iff {μ : Measure α} {b : β} {p : α → Prop}
    (hp : MeasurableSet {a | p a}) :
    CouplingPost μ (Measure.dirac b) (fun a _ => p a) ↔ μ Set.univ = 1 ∧ ∀ᵐ a ∂μ, p a := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨by simpa using c.isCoupling.apply_univ_eq, ?_⟩
    have hfst : ∀ᵐ a ∂c.joint.fst, p a := by
      rw [Measure.fst]
      exact (ae_map_iff measurable_fst.aemeasurable hp).2 hc
    rwa [c.isCoupling.fst_eq] at hfst
  · rintro ⟨hμ, hae⟩
    have : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
    have huniv : μ Set.univ = (Measure.dirac b) Set.univ := by simp [hμ]
    refine ⟨⟨_, Measure.IsCoupling.smul_prod μ (Measure.dirac b) huniv⟩, ?_⟩
    exact ((Measure.IsCoupling.smul_prod μ (Measure.dirac b) huniv).ae_mem_prod hp
      MeasurableSet.univ hae (Filter.Eventually.of_forall fun _ => Set.mem_univ _)).mono
      fun _ hz => hz.1

end ExpectationWP

/-! ## Equality in distribution from diagonal couplings -/

namespace EvalDistEq

open ExpectationWP

variable {m : Type → Type v} {m' : Type → Type w} [Monad m] [Monad m'] [LawfulMonad m]
  [LawfulMonad m'] [EvalDistSemantics m] [EvalDistSemantics m'] [LawfulEvalDistSemantics m]
  [LawfulEvalDistSemantics m'] {α : Type} {mx : m α} {my : m' α}

/-- A coupling of the output measures in a discrete structure, concentrated on the diagonal,
gives equality in distribution. The diagonal need not be measurable in the product structure. -/
theorem of_coupling {_ : MeasurableSpace α} [DiscreteMeasurableSpace α] {c : Measure (α × α)}
    (hc : c.IsCoupling (evalDist mx) (evalDist my)) (hdiag : ∀ᵐ z ∂c, z.1 = z.2) :
    EvalDistEq mx my :=
  of_evalDist_eq (hc.eq_of_ae_eq hdiag)

/-- Computations related by equality in a discrete structure on their outputs are equal in
distribution. -/
theorem of_relWP_eq {_ : MeasurableSpace α} [DiscreteMeasurableSpace α]
    (h : RelWP mx my (· = ·)) : EvalDistEq mx my :=
  of_evalDist_eq h.evalDist_eq

/-- Computations equal in distribution are related by equality in every structure with a
measurable diagonal; the diagonal coupling is the witness. -/
theorem relWP_eq [MeasurableSpace α] [MeasurableEq α] (h : EvalDistEq mx my) :
    RelWP mx my (· = ·) := by
  rw [RelWP, h.evalDist_eq]
  exact couplingPost_refl _

/-- Computations equal in distribution are related by equality when the output measure has
measurable singletons and is concentrated on a countable set. -/
theorem relWP_eq_of_ae_mem_countable [MeasurableSpace α] [MeasurableSingletonClass α]
    (h : EvalDistEq mx my) {s : Set α} (hs : s.Countable) (hmx : ∀ᵐ a ∂evalDist mx, a ∈ s) :
    RelWP mx my (· = ·) := by
  rw [RelWP, ← h.evalDist_eq]
  exact couplingPost_refl_of_ae_mem_countable _ hs hmx

end EvalDistEq

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.MeasureTheory.Measure.Coupling.Bind
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Sub-couplings of measures

A sub-coupling of `μ : Measure α` and `ν : Measure β` is a joint measure on `α × β` whose
marginals are dominated by `μ` and `ν`. Couplings exist only between measures of equal total
mass; the zero measure is a sub-coupling of any two. With equal finite masses, every sub-coupling
lies below a coupling, obtained by adding the normalized product of the residual marginals.
Sub-couplings compose by Giry bind.

## Main definitions

* `MeasureTheory.Measure.SubCoupling`: a joint measure with dominated marginals.
* `MeasureTheory.Measure.Coupling.toSubCoupling`: a coupling is a sub-coupling.
* `MeasureTheory.Measure.SubCoupling.bind`: sequential composition.

## Main statements

* `MeasureTheory.Measure.SubCoupling.exists_coupling_le`: with equal finite masses, a
  sub-coupling lies below a coupling.
* `MeasureTheory.Measure.bind_mono_right_ae`: Giry bind is monotone in its continuation.
-/

@[expose] public section

-- upstream candidate

open MeasureTheory

universe u v w x

namespace MeasureTheory.Measure

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- Bind is monotone in its continuation, up to a null set of the initial measure. -/
theorem bind_mono_right_ae {μ : Measure α} {k l : α → Measure β} (hk : AEMeasurable k μ)
    (hl : AEMeasurable l μ) (h : ∀ᵐ a ∂μ, k a ≤ l a) : μ.bind k ≤ μ.bind l := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [bind_apply hs hk, bind_apply hs hl]
  exact lintegral_mono_ae (h.mono fun a ha ↦ ha s)

/-- A sub-coupling of two measures is a joint measure whose marginals are dominated by them. -/
structure SubCoupling (μ : Measure α) (ν : Measure β) where
  /-- The joint measure. -/
  joint : Measure (α × β)
  /-- The first marginal is dominated by the left measure. -/
  fst_le : joint.map Prod.fst ≤ μ
  /-- The second marginal is dominated by the right measure. -/
  snd_le : joint.map Prod.snd ≤ ν

/-- A coupling is a sub-coupling. -/
def Coupling.toSubCoupling {μ : Measure α} {ν : Measure β} (c : Coupling μ ν) :
    SubCoupling μ ν :=
  ⟨c.joint, c.isCoupling.fst_eq.le, c.isCoupling.snd_eq.le⟩

/-- The joint measure of a coupling read as a sub-coupling. -/
@[simp]
theorem Coupling.toSubCoupling_joint {μ : Measure α} {ν : Measure β} (c : Coupling μ ν) :
    c.toSubCoupling.joint = c.joint := rfl

namespace SubCoupling

variable {μ : Measure α} {ν : Measure β}

/-- The zero joint measure is a sub-coupling of any two measures. -/
instance : Nonempty (SubCoupling μ ν) :=
  ⟨⟨0, by simp [Measure.zero_le], by simp [Measure.zero_le]⟩⟩

/-- Concentration of the marginals gives concentration of the joint measure. -/
theorem ae_mem_prod (c : SubCoupling μ ν) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : ∀ᵐ a ∂μ, a ∈ s) (hν : ∀ᵐ b ∂ν, b ∈ t) : ∀ᵐ z ∂c.joint, z ∈ s ×ˢ t := by
  have ha : ∀ᵐ z ∂c.joint, z.1 ∈ s :=
    (ae_map_iff measurable_fst.aemeasurable hs).1 (ae_mono c.fst_le hμ)
  have hb : ∀ᵐ z ∂c.joint, z.2 ∈ t :=
    (ae_map_iff measurable_snd.aemeasurable ht).1 (ae_mono c.snd_le hν)
  exact ha.and hb

/-- The total mass of a sub-coupling is at most the mass of the left measure. -/
theorem joint_apply_univ_le_left (c : SubCoupling μ ν) : c.joint Set.univ ≤ μ Set.univ := by
  have h := c.fst_le Set.univ
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h

/-- With equal finite masses, a sub-coupling lies below a coupling: the normalized product of the
residual marginals is added to it. -/
theorem exists_coupling_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : SubCoupling μ ν)
    (h : μ Set.univ = ν Set.univ) : ∃ d : Coupling μ ν, c.joint ≤ d.joint := by
  have hfst : c.joint.fst ≤ μ := c.fst_le
  have hsnd : c.joint.snd ≤ ν := c.snd_le
  have : IsFiniteMeasure c.joint.fst := isFiniteMeasure_of_le μ hfst
  have : IsFiniteMeasure c.joint.snd := isFiniteMeasure_of_le ν hsnd
  have : IsFiniteMeasure (μ - c.joint.fst) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (ν - c.joint.snd) := isFiniteMeasure_of_le ν Measure.sub_le
  have hmass : (μ - c.joint.fst) Set.univ = (ν - c.joint.snd) Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ hfst, Measure.sub_apply MeasurableSet.univ hsnd,
      Measure.fst_univ, Measure.snd_univ, h]
  have hres := IsCoupling.smul_prod (μ - c.joint.fst) (ν - c.joint.snd) hmass
  refine ⟨⟨c.joint + ((μ - c.joint.fst) Set.univ)⁻¹ •
    (μ - c.joint.fst).prod (ν - c.joint.snd), ⟨?_, ?_⟩⟩, Measure.le_add_right le_rfl⟩
  · rw [Measure.fst_add, hres.fst_eq, add_comm, Measure.sub_add_cancel_of_le hfst]
  · rw [Measure.snd_add, hres.snd_eq, add_comm, Measure.sub_add_cancel_of_le hsnd]

/-- Sequential composition of sub-couplings by a conditional family of sub-couplings, which need
only be measurable and dominated under the initial joint measure. -/
noncomputable def bind (c : SubCoupling μ ν) {k : α → Measure γ} {l : β → Measure δ}
    {j : α × β → Measure (γ × δ)} (hk : Measurable k) (hl : Measurable l)
    (hj : AEMeasurable j c.joint)
    (h₁ : ∀ᵐ z ∂c.joint, (j z).map Prod.fst ≤ k z.1)
    (h₂ : ∀ᵐ z ∂c.joint, (j z).map Prod.snd ≤ l z.2) :
    SubCoupling (μ.bind k) (ν.bind l) where
  joint := c.joint.bind j
  fst_le := by
    rw [map_bind hj measurable_fst.aemeasurable]
    refine le_trans (bind_mono_right_ae
      ((Measure.measurable_map _ measurable_fst).comp_aemeasurable hj)
      (hk.comp measurable_fst).aemeasurable h₁) ?_
    change c.joint.bind (fun z ↦ k z.1) ≤ _
    rw [← bind_map measurable_fst.aemeasurable hk.aemeasurable]
    exact bind_mono_left c.fst_le hk
  snd_le := by
    rw [map_bind hj measurable_snd.aemeasurable]
    refine le_trans (bind_mono_right_ae
      ((Measure.measurable_map _ measurable_snd).comp_aemeasurable hj)
      (hl.comp measurable_snd).aemeasurable h₂) ?_
    change c.joint.bind (fun z ↦ l z.2) ≤ _
    rw [← bind_map measurable_snd.aemeasurable hl.aemeasurable]
    exact bind_mono_left c.snd_le hl

/-- The joint measure of sequentially composed sub-couplings is their Giry bind. -/
@[simp]
theorem bind_joint (c : SubCoupling μ ν) {k : α → Measure γ} {l : β → Measure δ}
    {j : α × β → Measure (γ × δ)} (hk : Measurable k) (hl : Measurable l)
    (hj : AEMeasurable j c.joint)
    (h₁ : ∀ᵐ z ∂c.joint, (j z).map Prod.fst ≤ k z.1)
    (h₂ : ∀ᵐ z ∂c.joint, (j z).map Prod.snd ≤ l z.2) :
    (c.bind hk hl hj h₁ h₂).joint = c.joint.bind j := rfl

end SubCoupling

end MeasureTheory.Measure

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure.Relational.Quantitative
public import ToCslib.MeasureTheory.Measure.SubCoupling
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import ToCslib.Data.ENNReal.OneSub
import ToCslib.Data.ENNReal.TsumSup
import ToCslib.MeasureTheory.Function.AEMeasurable
import ToCslib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The quantitative relational algebra of sub-coupled expectations

`ExpectationWP.eSubRelWP mx my post` is the supremum, over sub-couplings of the two
successful-output measures, of the lower integral of the reward `post`. A sub-coupling exists for
every pair of computations, including those with different failure mass, so the bind rule needs no
hypothesis on the masses. For two lawful, countably concentrated semantics,
`ExpectationWP.eSubRelAlgebra` reads sub-coupled expectations as an ordered relational monad algebra
with carrier `ℝ≥0∞`. When the successful-output masses agree, `eSubRelWP` equals
`ExpectationWP.eRelWP`, the supremum over exact couplings. The outputs lie in `Type` and carry
their discrete structures, and the algebra is a definition selected with `letI`.

## Main definitions

* `ExpectationWP.eSubRelWP`: the supremum of the lower integral over sub-couplings.
* `ExpectationWP.eSubRelAlgebra`: sub-coupled expectations in the discrete structures, as an
  ordered relational monad algebra with carrier `ℝ≥0∞`.

## Main results

* `ExpectationWP.eSubRelWP_eq_eRelWP_of_apply_univ_eq`: agreement with coupled expectations for
  computations of equal mass.
* `ExpectationWP.eSubRelWP_pure_pure` and `ExpectationWP.eSubRelWP_bind_le`: the rules for
  `pure` and bind.
* `ExpectationWP.const_mul_eSubRelWP_le`: scaling a reward by a constant.
* `ExpectationWP.one_sub_add_le_eSubRelWP_bind`: the bind rule with additive error.

## References

* Martin Avanzini, Gilles Barthe, Davide Davoli and Benjamin Grégoire. *A Quantitative
  Probabilistic Relational Hoare Logic*. POPL 2025. https://doi.org/10.1145/3704876
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v w₁ w₂

namespace ExpectationWP

/-- The supremum of the lower integral of the reward over sub-couplings of the two
successful-output measures. -/
noncomputable def eSubRelWP {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ c : Measure.SubCoupling (evalDist mx) (evalDist my), ∫⁻ z, g z.1 z.2 ∂c.joint

section Sub

variable {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
  [EvalDistSemantics m₁] [EvalDistSemantics m₂] {α : Type u} {β : Type v}
  [MeasurableSpace α] [MeasurableSpace β]

/-- Integrating the reward under any one sub-coupling gives a lower bound on `eSubRelWP`. -/
theorem le_eSubRelWP_of_subCoupling (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞)
    (c : Measure.SubCoupling (evalDist mx) (evalDist my)) :
    ∫⁻ z, g z.1 z.2 ∂c.joint ≤ eSubRelWP mx my g :=
  le_iSup (fun c' : Measure.SubCoupling (evalDist mx) (evalDist my) ↦
    ∫⁻ z, g z.1 z.2 ∂c'.joint) c

/-- Monotonicity of the sub-coupled expectation in the reward. -/
theorem eSubRelWP_mono (mx : m₁ α) (my : m₂ β) {g h : α → β → ℝ≥0∞}
    (hgh : ∀ a b, g a b ≤ h a b) : eSubRelWP mx my g ≤ eSubRelWP mx my h :=
  iSup_mono fun _ ↦ lintegral_mono fun z ↦ hgh z.1 z.2

/-- Exact couplings are sub-couplings. -/
theorem eRelWP_le_eSubRelWP (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞) :
    eRelWP mx my g ≤ eSubRelWP mx my g :=
  iSup_le fun c ↦ le_eSubRelWP_of_subCoupling mx my g c.toSubCoupling

/-- With equal successful-output masses, each sub-coupling lies below a coupling, so the two
suprema agree. -/
theorem eSubRelWP_eq_eRelWP_of_apply_univ_eq (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞)
    (hmass : evalDist mx Set.univ = evalDist my Set.univ) :
    eSubRelWP mx my g = eRelWP mx my g := by
  refine le_antisymm (iSup_le fun c ↦ ?_) (eRelWP_le_eSubRelWP mx my g)
  obtain ⟨d, hd⟩ := c.exists_coupling_le hmass
  exact (lintegral_mono' hd le_rfl).trans (le_eRelWP_of_isCoupling mx my g d)

end Sub

/-- The pure rule for sub-couplings. -/
theorem eSubRelWP_pure_pure {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulPureEvalDistSemantics m₁] [LawfulPureEvalDistSemantics m₂]
    {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (a : α) (b : β) (g : α → β → ℝ≥0∞) :
    eSubRelWP (pure a : m₁ α) (pure b : m₂ β) g = g a b := by
  refine le_antisymm (iSup_le fun c ↦ ?_)
    ((eRelWP_pure_pure a b g).ge.trans (eRelWP_le_eSubRelWP _ _ g))
  have hfst : c.joint.map Prod.fst ≤ Measure.dirac a :=
    c.fst_le.trans_eq (evalDist_pure a)
  have hsnd : c.joint.map Prod.snd ≤ Measure.dirac b :=
    c.snd_le.trans_eq (evalDist_pure b)
  have ha : ∀ᵐ z ∂c.joint, z.1 = a :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton a)).1
      (ae_mono hfst ((ae_dirac_iff (measurableSet_singleton a)).2 rfl))
  have hb : ∀ᵐ z ∂c.joint, z.2 = b :=
    (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton b)).1
      (ae_mono hsnd ((ae_dirac_iff (measurableSet_singleton b)).2 rfl))
  have hmass : c.joint Set.univ ≤ 1 :=
    c.joint_apply_univ_le_left.trans (evalDist_apply_univ_le_one (pure a : m₁ α))
  calc (∫⁻ z, g z.1 z.2 ∂c.joint) = ∫⁻ _ : α × β, g a b ∂c.joint :=
        lintegral_congr_ae (by
          filter_upwards [ha, hb] with z hz₁ hz₂
          rw [hz₁, hz₂])
    _ ≤ g a b := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right' hmass

/-- Sequential composition of sub-coupled expectations; the masses are unrestricted. -/
theorem eSubRelWP_bind_le {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂]
    {α γ : Type u} {β δ : Type v} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (mx : m₁ α) (my : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ) (post : γ → δ → ℝ≥0∞) :
    eSubRelWP mx my (fun a b ↦ eSubRelWP (f a) (g b) post) ≤
      eSubRelWP (mx >>= f) (my >>= g) post := by
  classical
  refine iSup_le fun c ↦ ?_
  obtain ⟨s, hs, hμ⟩ := CountableEvalDist.exists_countable_ae_mem mx
  obtain ⟨t, ht, hν⟩ := CountableEvalDist.exists_countable_ae_mem my
  have hS : (s ×ˢ t).Countable := hs.prod ht
  have hcS : ∀ᵐ z ∂c.joint, z ∈ s ×ˢ t :=
    c.ae_mem_prod hs.measurableSet ht.measurableSet hμ hν
  rw [lintegral_eq_tsum_of_ae_mem_countable hS hcS]
  calc ∑' z : ↥(s ×ˢ t), eSubRelWP (f z.val.1) (g z.val.2) post * c.joint {(z : α × β)}
      = ∑' z : ↥(s ×ˢ t),
          ⨆ d : Measure.SubCoupling (evalDist (f z.val.1)) (evalDist (g z.val.2)),
            (∫⁻ w, post w.1 w.2 ∂d.joint) * c.joint {(z : α × β)} :=
        tsum_congr fun z ↦ ENNReal.iSup_mul ..
    _ ≤ ⨆ D : ∀ z : ↥(s ×ˢ t),
            Measure.SubCoupling (evalDist (f z.val.1)) (evalDist (g z.val.2)),
          ∑' z : ↥(s ×ˢ t), (∫⁻ w, post w.1 w.2 ∂(D z).joint) * c.joint {(z : α × β)} :=
        ENNReal.tsum_iSup_le_iSup_tsum _
    _ ≤ eSubRelWP (mx >>= f) (my >>= g) post := iSup_le fun D ↦ ?_
  let j : α × β → Measure (γ × δ) := fun z ↦ if hz : z ∈ s ×ˢ t then (D ⟨z, hz⟩).joint else 0
  have hj : AEMeasurable j c.joint := aemeasurable_of_ae_mem_countable hS hcS j
  have h₁ : ∀ᵐ z ∂c.joint, (j z).map Prod.fst ≤ evalDist (f z.1) :=
    hcS.mono fun z hz ↦ by simpa only [j, dite_eq_left hz] using (D ⟨z, hz⟩).fst_le
  have h₂ : ∀ᵐ z ∂c.joint, (j z).map Prod.snd ≤ evalDist (g z.2) :=
    hcS.mono fun z hz ↦ by simpa only [j, dite_eq_left hz] using (D ⟨z, hz⟩).snd_le
  let e₀ := c.bind (k := fun a ↦ evalDist (f a)) (l := fun b ↦ evalDist (g b))
    Measurable.of_discrete Measurable.of_discrete hj h₁ h₂
  let e : Measure.SubCoupling (evalDist (mx >>= f)) (evalDist (my >>= g)) :=
    ⟨c.joint.bind j, e₀.fst_le.trans_eq (evalDist_bind_of_discrete mx f).symm,
      e₀.snd_le.trans_eq (evalDist_bind_of_discrete my g).symm⟩
  obtain ⟨p, hp, hpμ⟩ := CountableEvalDist.exists_countable_ae_mem (mx >>= f)
  obtain ⟨q, hq, hqν⟩ := CountableEvalDist.exists_countable_ae_mem (my >>= g)
  have hpost : AEMeasurable (fun w : γ × δ ↦ post w.1 w.2) (c.joint.bind j) :=
    aemeasurable_of_ae_mem_countable (hp.prod hq)
      (e.ae_mem_prod hp.measurableSet hq.measurableSet hpμ hqν) _
  refine le_trans (le_of_eq ?_) (le_eSubRelWP_of_subCoupling _ _ post e)
  change _ = ∫⁻ w, post w.1 w.2 ∂(c.joint.bind j)
  rw [Measure.lintegral_bind hj hpost, lintegral_eq_tsum_of_ae_mem_countable hS hcS]
  exact tsum_congr fun z ↦ by simp only [j, dite_eq_left z.property]

/-- Sub-coupled expectations in the discrete structures, for two lawful, countably
concentrated semantics, as an ordered relational monad algebra with carrier `ℝ≥0∞`. -/
@[expose, instance_reducible]
noncomputable def eSubRelAlgebra (m₁ : Type → Type w₁) (m₂ : Type → Type w₂)
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂] : MAlgRelOrdered m₁ m₂ ℝ≥0∞ where
  rwp {α β} mx my post :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    eSubRelWP mx my post
  rwp_pure {α β} a b post :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    eSubRelWP_pure_pure a b post
  rwp_mono {α β} _ _ _ _ hpost :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    eSubRelWP_mono _ _ hpost
  rwp_bind_le {α β γ δ} mx my f g post :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    letI : MeasurableSpace γ := ⊤; letI : MeasurableSpace δ := ⊤
    eSubRelWP_bind_le mx my f g post

/-- The relational weakest precondition of `eSubRelAlgebra` is `eSubRelWP` in the discrete
structures; the unfolding lemma of `eSubRelAlgebra`. -/
theorem eSubRelAlgebra_relWP {m₁ : Type → Type w₁} {m₂ : Type → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂] {α β : Type}
    (mx : m₁ α) (my : m₂ β) (post : α → β → ℝ≥0∞) :
    (letI := eSubRelAlgebra m₁ m₂; MAlgRelOrdered.RelWP mx my post) =
      (letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤; eSubRelWP mx my post) :=
  rfl

/-- Scaling a reward by a constant scales its sub-coupled expectation from below. -/
theorem const_mul_eSubRelWP_le {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞) :
    c * eSubRelWP mx my g ≤ eSubRelWP mx my fun a b ↦ c * g a b := by
  rw [eSubRelWP, ENNReal.mul_iSup]
  exact iSup_le fun k ↦ (lintegral_const_mul_le c _).trans
    (le_eSubRelWP_of_subCoupling mx my (fun a b ↦ c * g a b) k)

/-- The bind rule with additive error for sub-couplings; the masses are unrestricted. -/
theorem one_sub_add_le_eSubRelWP_bind {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂]
    {α γ : Type u} {β δ : Type v} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {mx : m₁ α} {my : m₂ β} {f : α → m₁ γ} {g : β → m₂ δ}
    {R : α → β → Prop} {S : γ → δ → Prop} {ε ε' : ℝ≥0∞}
    (h : 1 - ε ≤ eSubRelWP mx my (relIndicator R))
    (hf : ∀ a b, R a b → 1 - ε' ≤ eSubRelWP (f a) (g b) (relIndicator S)) :
    1 - (ε + ε') ≤ eSubRelWP (mx >>= f) (my >>= g) (relIndicator S) := by
  have hcut : ∀ a b,
      (1 - ε') * relIndicator R a b ≤ eSubRelWP (f a) (g b) (relIndicator S) := by
    intro a b
    by_cases hR : R a b
    · simpa [relIndicator, hR] using hf a b hR
    · simp [relIndicator, hR]
  calc 1 - (ε + ε') ≤ (1 - ε) * (1 - ε') := ENNReal.one_sub_add_le_one_sub_mul_one_sub _ _
    _ = (1 - ε') * (1 - ε) := mul_comm _ _
    _ ≤ (1 - ε') * eSubRelWP mx my (relIndicator R) := by gcongr
    _ ≤ eSubRelWP mx my fun a b ↦ (1 - ε') * relIndicator R a b :=
        const_mul_eSubRelWP_le _ _ _ _
    _ ≤ eSubRelWP mx my fun a b ↦ eSubRelWP (f a) (g b) (relIndicator S) :=
        eSubRelWP_mono _ _ hcut
    _ ≤ _ := eSubRelWP_bind_le mx my f g _

end ExpectationWP

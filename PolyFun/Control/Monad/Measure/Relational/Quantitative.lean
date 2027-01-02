/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure.Relational.Algebra
public import PolyFun.Control.Monad.Measure.Lossless
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import ToCslib.Data.ENNReal.OneSub

/-!
# The quantitative relational algebra of coupled expectations

`ExpectationWP.eRelWP mx my post` is the supremum, over couplings of the two successful-output
measures, of the lower integral of the reward `post`. Under lawful semantics whose output laws
concentrate on countable sets, coupled expectations compose through bind when the continuations
have equal successful-output mass at every pair of intermediate outputs. A coupling of the first
draws concentrates on a countable set of pairs, and a choice of conditional couplings on that set
glues to a coupling of the two binds.

Couplings exist only between measures of equal mass. For semantics with failure mass the bind
rule needs the mass hypothesis: two equal fair coins followed by a total continuation on the left
and a continuation that fails on one outcome on the right give binds of masses one and one half,
which have no coupling. Lossless semantics meet the hypothesis, and
`ExpectationWP.eRelAlgebra` reads coupled expectations as an ordered relational monad algebra
with carrier `ℝ≥0∞` for two lossless, lawful, countably concentrated semantics, such as free
programs over countable discrete answers. As for `ExpectationWP.couplingAlgebra`, the outputs lie
in `Type` and carry their discrete structures, and the algebra is a definition selected with
`letI`.

## Main definitions

* `ExpectationWP.eRelAlgebra`: coupled expectations in the discrete structures, as an ordered
  relational monad algebra with carrier `ℝ≥0∞`.
* `ExpectationWP.relIndicator`: the reward that is one on a relation and zero elsewhere.

## Main results

* `ExpectationWP.eRelWP_bind_le_of_apply_univ_eq`: sequential composition of coupled
  expectations, for continuations of equal mass at every pair.
* `ExpectationWP.eRelWP_bind_le`: sequential composition under lossless semantics.
* `ExpectationWP.const_mul_eRelWP_le`: scaling a reward by a constant scales its coupled
  expectation from below.
* `ExpectationWP.one_sub_add_le_eRelWP_bind`: the bind rule with additive error, in which the
  errors of the prefix and of the continuations add.

## References

* Martin Avanzini, Gilles Barthe, Davide Davoli and Benjamin Grégoire. *A Quantitative
  Probabilistic Relational Hoare Logic*. POPL 2025. https://doi.org/10.1145/3704876
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v w₁ w₂

/-- A finite sum of suprema is at most the supremum, over choice functions, of the sums. -/
private theorem finset_sum_iSup_le_iSup_sum {ι : Type*} {J : ι → Type*}
    [hne : ∀ i, Nonempty (J i)] (g : (i : ι) → J i → ℝ≥0∞) (s : Finset ι) :
    ∑ i ∈ s, ⨆ j, g i j ≤ ⨆ (f : ∀ i, J i), ∑ i ∈ s, g i (f i) := by
  classical
  have : Nonempty (∀ i, J i) := ⟨fun i ↦ (hne i).some⟩
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  calc (⨆ j, g a j) + ∑ i ∈ s, ⨆ j, g i j
      ≤ (⨆ j, g a j) + ⨆ (f : ∀ i, J i), ∑ i ∈ s, g i (f i) := add_le_add le_rfl ih
    _ = ⨆ j, ⨆ (f : ∀ i, J i), (g a j + ∑ i ∈ s, g i (f i)) := by
        rw [ENNReal.iSup_add]; congr 1; ext j; rw [ENNReal.add_iSup]
    _ ≤ ⨆ (f : ∀ i, J i), (g a (f a) + ∑ i ∈ s, g i (f i)) := by
        refine iSup_le fun j ↦ iSup_le fun f ↦ ?_
        refine le_iSup_of_le (Function.update f a j) (le_of_eq ?_)
        rw [Function.update_self]
        exact congrArg _ <| Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]

/-- A countable sum of suprema is at most the supremum, over choice functions, of the sums. -/
private theorem tsum_iSup_le_iSup_tsum {ι : Type*} {J : ι → Type*}
    [∀ i, Nonempty (J i)] (g : (i : ι) → J i → ℝ≥0∞) :
    ∑' i, ⨆ j, g i j ≤ ⨆ (f : ∀ i, J i), ∑' i, g i (f i) := by
  classical
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (finset_sum_iSup_le_iSup_sum g s).trans
    (iSup_mono fun f ↦ sum_le_tsum _)

/-- A lower integral against a measure concentrated on a countable set is the sum over that
set of the integrand weighted by the singleton masses. -/
private theorem lintegral_eq_tsum_of_ae_mem_countable {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} {s : Set X} (hs : s.Countable)
    (h : ∀ᵐ x ∂μ, x ∈ s) (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑' x : s, f x * μ {(x : X)} := by
  rw [← lintegral_countable f hs, Measure.restrict_eq_self_of_ae_mem h]

namespace ExpectationWP

section Bind

variable {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
  [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
  [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
  [CountableEvalDist m₁] [CountableEvalDist m₂]
  {α γ : Type u} {β δ : Type v} [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace β] [DiscreteMeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSingletonClass γ] [MeasurableSpace δ] [MeasurableSingletonClass δ]

/-- Sequential composition of coupled expectations, when the continuations have equal
successful-output mass at every pair of intermediate outputs. A coupling of the first draws
concentrates on a countable set of pairs; a choice of conditional couplings on that set glues to a
coupling of the two binds. -/
theorem eRelWP_bind_le_of_apply_univ_eq
    (mx : m₁ α) (my : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ) (post : γ → δ → ℝ≥0∞)
    (hmass : ∀ a b, evalDist (f a) Set.univ = evalDist (g b) Set.univ) :
    eRelWP mx my (fun a b ↦ eRelWP (f a) (g b) post) ≤ eRelWP (mx >>= f) (my >>= g) post := by
  classical
  refine iSup_le fun c ↦ ?_
  obtain ⟨s, hs, hμ⟩ := CountableEvalDist.exists_countable_ae_mem mx
  obtain ⟨t, ht, hν⟩ := CountableEvalDist.exists_countable_ae_mem my
  have hS : (s ×ˢ t).Countable := hs.prod ht
  have hcS : ∀ᵐ z ∂c.joint, z ∈ s ×ˢ t :=
    c.isCoupling.ae_mem_prod hs.measurableSet ht.measurableSet hμ hν
  have hne (z : ↥(s ×ˢ t)) :
      Nonempty (Measure.Coupling (evalDist (f z.val.1)) (evalDist (g z.val.2))) :=
    ⟨⟨_, Measure.IsCoupling.smul_prod _ _ (hmass _ _)⟩⟩
  change ∫⁻ z, eRelWP (f z.1) (g z.2) post ∂c.joint ≤ _
  rw [lintegral_eq_tsum_of_ae_mem_countable hS hcS]
  calc ∑' z : ↥(s ×ˢ t), eRelWP (f z.val.1) (g z.val.2) post * c.joint {(z : α × β)}
      = ∑' z : ↥(s ×ˢ t), ⨆ d : Measure.Coupling (evalDist (f z.val.1)) (evalDist (g z.val.2)),
          (∫⁻ w, post w.1 w.2 ∂d.joint) * c.joint {(z : α × β)} :=
        tsum_congr fun z ↦ ENNReal.iSup_mul ..
    _ ≤ ⨆ D : ∀ z : ↥(s ×ˢ t), Measure.Coupling (evalDist (f z.val.1)) (evalDist (g z.val.2)),
          ∑' z : ↥(s ×ˢ t), (∫⁻ w, post w.1 w.2 ∂(D z).joint) * c.joint {(z : α × β)} :=
        tsum_iSup_le_iSup_tsum _
    _ ≤ eRelWP (mx >>= f) (my >>= g) post := iSup_le fun D ↦ ?_
  let j : α × β → Measure (γ × δ) := fun z ↦ if hz : z ∈ s ×ˢ t then (D ⟨z, hz⟩).joint else 0
  have hj : AEMeasurable j c.joint := aemeasurable_of_ae_mem_countable hS hcS j
  have hstep : ∀ᵐ z ∂c.joint, Measure.IsCoupling (j z) (evalDist (f z.1)) (evalDist (g z.2)) :=
    hcS.mono fun z hz ↦ by simpa only [j, dite_eq_left hz] using (D ⟨z, hz⟩).isCoupling
  have hjoint :
      Measure.IsCoupling (c.joint.bind j) (evalDist (mx >>= f)) (evalDist (my >>= g)) := by
    rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
    exact c.isCoupling.bind_of_aemeasurable Measurable.of_discrete Measurable.of_discrete hj hstep
  obtain ⟨p, hp, hpμ⟩ := CountableEvalDist.exists_countable_ae_mem (mx >>= f)
  obtain ⟨q, hq, hqν⟩ := CountableEvalDist.exists_countable_ae_mem (my >>= g)
  have hpost : AEMeasurable (fun w : γ × δ ↦ post w.1 w.2) (c.joint.bind j) :=
    aemeasurable_of_ae_mem_countable (hp.prod hq)
      (hjoint.ae_mem_prod hp.measurableSet hq.measurableSet hpμ hqν) _
  refine le_trans (le_of_eq ?_) (le_eRelWP_of_isCoupling _ _ post ⟨_, hjoint⟩)
  change _ = ∫⁻ w, post w.1 w.2 ∂(c.joint.bind j)
  rw [Measure.lintegral_bind hj hpost, lintegral_eq_tsum_of_ae_mem_countable hS hcS]
  exact tsum_congr fun z ↦ by simp only [j, dite_eq_left z.property]

/-- Sequential composition of coupled expectations under lossless semantics. -/
theorem eRelWP_bind_le [LosslessEvalDistSemantics m₁] [LosslessEvalDistSemantics m₂]
    (mx : m₁ α) (my : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ) (post : γ → δ → ℝ≥0∞) :
    eRelWP mx my (fun a b ↦ eRelWP (f a) (g b) post) ≤ eRelWP (mx >>= f) (my >>= g) post :=
  eRelWP_bind_le_of_apply_univ_eq mx my f g post fun a b ↦ by
    rw [evalDist_apply_univ_of_lossless, evalDist_apply_univ_of_lossless]

end Bind

/-- Scaling a reward by a constant scales its coupled expectation from below. -/
theorem const_mul_eRelWP_le {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [EvalDistSemantics m₁] [EvalDistSemantics m₂] {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (mx : m₁ α) (my : m₂ β) (g : α → β → ℝ≥0∞) :
    c * eRelWP mx my g ≤ eRelWP mx my fun a b ↦ c * g a b := by
  rw [eRelWP, ENNReal.mul_iSup]
  exact iSup_le fun k ↦ (lintegral_const_mul_le c _).trans
    (le_eRelWP_of_isCoupling mx my (fun a b ↦ c * g a b) k)

/-- Coupled expectations in the discrete structures, for two lossless, lawful, countably
concentrated semantics, as an ordered relational monad algebra with carrier `ℝ≥0∞`. -/
@[expose, instance_reducible]
noncomputable def eRelAlgebra (m₁ : Type → Type w₁) (m₂ : Type → Type w₂)
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂]
    [LosslessEvalDistSemantics m₁] [LosslessEvalDistSemantics m₂] :
    MAlgRelOrdered m₁ m₂ ℝ≥0∞ where
  rwp {α β} mx my post :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    eRelWP mx my post
  rwp_pure {α β} a b post :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    eRelWP_pure_pure a b post
  rwp_mono {α β} _ _ _ _ hpost :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    eRelWP_mono _ _ hpost
  rwp_bind_le {α β γ δ} mx my f g post :=
    letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
    letI : MeasurableSpace γ := ⊤; letI : MeasurableSpace δ := ⊤
    eRelWP_bind_le mx my f g post

/-- The relational weakest precondition of `eRelAlgebra` is `eRelWP` in the discrete
structures; the unfolding lemma of `eRelAlgebra`. -/
theorem eRelAlgebra_relWP {m₁ : Type → Type w₁} {m₂ : Type → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂]
    [LosslessEvalDistSemantics m₁] [LosslessEvalDistSemantics m₂] {α β : Type}
    (mx : m₁ α) (my : m₂ β) (post : α → β → ℝ≥0∞) :
    (letI := eRelAlgebra m₁ m₂; MAlgRelOrdered.RelWP mx my post) =
      (letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤; eRelWP mx my post) :=
  rfl

/-! ## The bind rule with additive error -/

open Classical in
/-- The reward that is one on pairs satisfying the relation and zero elsewhere. -/
@[expose]
noncomputable def relIndicator {α : Type u} {β : Type v} (R : α → β → Prop) (a : α) (b : β) :
    ℝ≥0∞ :=
  if R a b then 1 else 0

/-- The bind rule with additive error: a prefix that reaches `R` up to `ε`, and continuations
that reach `S` up to `ε'` from every pair in `R`, reach `S` up to `ε + ε'`. -/
theorem one_sub_add_le_eRelWP_bind {m₁ : Type u → Type w₁} {m₂ : Type v → Type w₂}
    [Monad m₁] [Monad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
    [CountableEvalDist m₁] [CountableEvalDist m₂]
    [LosslessEvalDistSemantics m₁] [LosslessEvalDistSemantics m₂]
    {α γ : Type u} {β δ : Type v} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {mx : m₁ α} {my : m₂ β} {f : α → m₁ γ} {g : β → m₂ δ}
    {R : α → β → Prop} {S : γ → δ → Prop} {ε ε' : ℝ≥0∞}
    (h : 1 - ε ≤ eRelWP mx my (relIndicator R))
    (hf : ∀ a b, R a b → 1 - ε' ≤ eRelWP (f a) (g b) (relIndicator S)) :
    1 - (ε + ε') ≤ eRelWP (mx >>= f) (my >>= g) (relIndicator S) := by
  have hcut : ∀ a b, (1 - ε') * relIndicator R a b ≤ eRelWP (f a) (g b) (relIndicator S) := by
    intro a b
    by_cases hR : R a b
    · simpa [relIndicator, hR] using hf a b hR
    · simp [relIndicator, hR]
  calc 1 - (ε + ε') ≤ (1 - ε) * (1 - ε') := ENNReal.one_sub_add_le_one_sub_mul_one_sub _ _
    _ = (1 - ε') * (1 - ε) := mul_comm _ _
    _ ≤ (1 - ε') * eRelWP mx my (relIndicator R) := by gcongr
    _ ≤ eRelWP mx my fun a b ↦ (1 - ε') * relIndicator R a b := const_mul_eRelWP_le _ _ _ _
    _ ≤ eRelWP mx my fun a b ↦ eRelWP (f a) (g b) (relIndicator S) := eRelWP_mono _ _ hcut
    _ ≤ _ := eRelWP_bind_le mx my f g _

end ExpectationWP

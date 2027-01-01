/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Parallel
public import ToCslib.Probability.UniformOn

/-!
# Couplings from lockstep runs

Regression checks for `PFunctor.FreeM.wpFold_parallel_le_eRelWP` over uniform answers.

* One joint call answered along the graph of `not` gives the query coupling along a bijection: a
  uniform bit and its negation are related with mass one.
* Lockstep couplings are strictly weaker than couplings of the outputs. One uniform draw from
  `Fin 4` and two uniform bits have outputs coupled with mass one on "the draw encodes the two
  bits". Every lockstep coupling reaches at most one half, because the second bit is drawn after
  the first program has returned, independently of its draw. Joining the draw with its first
  binary digit attains one half.
-/

@[expose] public section

namespace PolyFunTest.PFunctor.Free.ParallelCoupling

open _root_.PFunctor MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- One request answered by a bit. -/
abbrev askBit : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- One request answered by an element of `Fin 4`. -/
abbrev askFour : PFunctor.{0, 0} := ⟨Unit, fun _ => Fin 4⟩

/-- Uniform answers to `askBit`. -/
noncomputable instance instAnswerMeasureAskBit : askBit.AnswerMeasure :=
  AnswerMeasure.uniformOfFiniteNonempty askBit

/-- Uniform answers to `askFour`. -/
noncomputable instance instAnswerMeasureAskFour : askFour.AnswerMeasure :=
  AnswerMeasure.uniformOfFiniteNonempty askFour

/-! ## The query coupling along a bijection

This check fails if a joint call stops integrating against its joint measure, or if the soundness
bound stops reaching the coupling that this joint measure induces. -/

/-- Answer a joint call with a uniform bit and its negation. -/
noncomputable def negCoupling (a b : askBit.A) : Measure (askBit.B a × askBit.B b) :=
  (uniformOn Set.univ : Measure Bool).map fun c => (c, !c)

theorem negCoupling_isCoupling (a b : askBit.A) :
    (negCoupling a b).IsCoupling (AnswerMeasure.toMeasure a) (AnswerMeasure.toMeasure b) := by
  have h := Measure.IsCoupling.graph (uniformOn Set.univ : Measure Bool) (f := not)
    Measurable.of_discrete
  rwa [map_uniformOn_univ_of_bijective Measurable.of_discrete
    (Function.Involutive.bijective Bool.not_not)] at h

/-- A uniform bit and its negation are related with mass one. -/
example : 1 ≤ ExpectationWP.eRelWP (FreeM.lift () : FreeM askBit Bool)
    (FreeM.lift () : FreeM askBit Bool) (fun a b => if b = !a then 1 else 0) := by
  refine le_trans ?_ (FreeM.wpFold_parallel_le_eRelWP negCoupling negCoupling_isCoupling _ _
    Measurable.of_discrete)
  change 1 ≤ ∫⁻ z, (if z.2 = !z.1 then 1 else 0) ∂(uniformOn Set.univ : Measure Bool).map
    fun c => (c, !c)
  rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp only [lintegral_const, measure_univ, mul_one, ↓reduceIte, le_refl]

/-! ## Lockstep couplings are weaker than output couplings

`wpFold_parallel_encodes_le` fails if lockstep runs gain a way to correlate the second bit with
the draw, and the attained example fails if that bound is lowered. `one_le_eRelWP_encodes` fails if
the two output laws stop admitting the coupling along the encoding. -/

/-- The element of `Fin 4` whose binary digits are the two bits. -/
def encode : Bool × Bool → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

theorem encode_bijective : Function.Bijective encode := by
  decide

/-- One uniform draw from `Fin 4`. -/
def drawFour : FreeM askFour (Fin 4) :=
  FreeM.lift ()

/-- Two uniform bits, one after the other. -/
def drawTwoBits : FreeM askBit (Bool × Bool) :=
  FreeM.liftBind () fun b₁ => FreeM.liftBind () fun b₂ => pure (b₁, b₂)

/-- The reward for a draw that encodes the two bits. -/
noncomputable def encodes (x : Fin 4) (p : Bool × Bool) : ℝ≥0∞ :=
  if x = encode p then 1 else 0

/-- **Every lockstep coupling reaches at most one half.** The lockstep run joins the draw with the
first bit and then draws the second bit alone, so at most one of its two values completes the
encoding. -/
theorem wpFold_parallel_encodes_le
    (κ : (a : askFour.A) → (b : askBit.A) → Measure (askFour.B a × askBit.B b))
    (hκ : ∀ a b, (κ a b).IsCoupling (AnswerMeasure.toMeasure a) (AnswerMeasure.toMeasure b)) :
    FreeM.wpFold (OpSpec.lintegral (parallelAnswerMeasure AnswerMeasure.toMeasure
        AnswerMeasure.toMeasure κ)) (FreeM.parallel drawFour drawTwoBits)
        (fun z => encodes z.1 z.2) ≤ 2⁻¹ := by
  change ∫⁻ z, (∫⁻ b₂, encodes z.1 (z.2, b₂) ∂(uniformOn Set.univ : Measure Bool)) ∂κ () () ≤ 2⁻¹
  have hmass : κ () () Set.univ = 1 := by
    rw [(hκ () ()).joint_apply_univ_eq_left]
    exact (AnswerMeasure.isProbabilityMeasure (P := askFour) ()).measure_univ
  calc ∫⁻ z, (∫⁻ b₂, encodes z.1 (z.2, b₂) ∂(uniformOn Set.univ : Measure Bool)) ∂κ () ()
      ≤ ∫⁻ _, 2⁻¹ ∂κ () () := by
        refine lintegral_mono fun z => ?_
        obtain ⟨x, b₁⟩ := z
        rw [lintegral_uniformOn_univ]
        fin_cases x <;> cases b₁ <;> simp [encodes, encode, ENNReal.div_eq_inv_mul]
    _ = 2⁻¹ := by rw [lintegral_const, hmass, mul_one]

private theorem two_div_four : (2 : ℝ≥0∞) / 4 = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- The first binary digit of an element of `Fin 4`. -/
def firstBit (x : Fin 4) : Bool :=
  decide (2 ≤ x.val)

/-- Answer a joint call with a uniform draw and its first binary digit. -/
noncomputable def firstBitCoupling (a : askFour.A) (b : askBit.A) :
    Measure (askFour.B a × askBit.B b) :=
  (uniformOn Set.univ : Measure (Fin 4)).map fun x => (x, firstBit x)

theorem firstBitCoupling_isCoupling (a : askFour.A) (b : askBit.A) :
    (firstBitCoupling a b).IsCoupling (AnswerMeasure.toMeasure a) (AnswerMeasure.toMeasure b) := by
  have hmap : (uniformOn Set.univ : Measure (Fin 4)).map firstBit = uniformOn Set.univ := by
    refine Measure.ext_of_singleton fun c => ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton c),
      uniformOn_univ_apply_singleton]
    change (uniformOn Set.univ : Measure (Fin 4)) {x | firstBit x = c} = _
    have hcard : (Finset.univ.filter fun x : Fin 4 => firstBit x = c).card = 2 := by
      cases c <;> decide
    rw [uniformOn_univ_apply_setOf, hcard]
    simpa using two_div_four
  have h := Measure.IsCoupling.graph (uniformOn Set.univ : Measure (Fin 4)) (f := firstBit)
    Measurable.of_discrete
  rwa [hmap] at h

/-- The bound is attained: joining the draw with its first digit completes the encoding with
probability one half. -/
example : FreeM.wpFold (OpSpec.lintegral (parallelAnswerMeasure AnswerMeasure.toMeasure
    AnswerMeasure.toMeasure firstBitCoupling)) (FreeM.parallel drawFour drawTwoBits)
    (fun z => encodes z.1 z.2) = 2⁻¹ := by
  change ∫⁻ z, (∫⁻ b₂, encodes z.1 (z.2, b₂) ∂(uniformOn Set.univ : Measure Bool))
    ∂(uniformOn Set.univ : Measure (Fin 4)).map (fun x => (x, firstBit x)) = 2⁻¹
  have hinner : ∀ x : Fin 4,
      ∫⁻ b₂, encodes x (firstBit x, b₂) ∂(uniformOn Set.univ : Measure Bool) = 2⁻¹ := by
    intro x
    rw [lintegral_uniformOn_univ, Fintype.sum_bool]
    fin_cases x <;> simp [encodes, encode, firstBit]
  rw [lintegral_map Measurable.of_discrete Measurable.of_discrete, lintegral_uniformOn_univ]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Two uniform bits are uniform on pairs. -/
theorem evalDist_drawTwoBits : evalDist drawTwoBits = uniformOn Set.univ := by
  refine Measure.ext_of_singleton fun p => ?_
  rw [FreeM.evalDist_eq_denote, FreeM.denote,
    FreeM.measureFold_apply_eq_wpFold _ _ (measurableSet_singleton p),
    uniformOn_univ_apply_singleton]
  change ∫⁻ b₁, ∫⁻ b₂, ({p} : Set (Bool × Bool)).indicator 1 (b₁, b₂)
    ∂(uniformOn Set.univ : Measure Bool) ∂(uniformOn Set.univ : Measure Bool) = _
  simp only [lintegral_uniformOn_univ, Fintype.sum_bool]
  obtain ⟨b₁, b₂⟩ := p
  cases b₁ <;> cases b₂ <;> simp [Set.indicator, ENNReal.div_eq_inv_mul, ← ENNReal.mul_inv] <;>
    norm_num

/-- **The outputs are coupled with mass one.** Pairing two bits with their encoding couples the
two output laws, and every pair it produces is rewarded. -/
theorem one_le_eRelWP_encodes : 1 ≤ ExpectationWP.eRelWP drawFour drawTwoBits encodes := by
  have hgraph : Measurable fun p : Bool × Bool => (encode p, p) := Measurable.of_discrete
  have hcoupling : ((evalDist drawTwoBits).map fun p => (encode p, p)).IsCoupling
      (evalDist drawFour) (evalDist drawTwoBits) := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst hgraph]
      change (evalDist drawTwoBits).map encode = _
      rw [evalDist_drawTwoBits, map_uniformOn_univ_of_bijective Measurable.of_discrete
        encode_bijective, drawFour, FreeM.evalDist_lift]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hgraph]
      exact Measure.map_id
  refine le_trans ?_ (ExpectationWP.le_eRelWP_of_isCoupling _ _ _ ⟨_, hcoupling⟩)
  change 1 ≤ ∫⁻ z, encodes z.1 z.2 ∂(evalDist drawTwoBits).map fun p => (encode p, p)
  rw [lintegral_map Measurable.of_discrete hgraph, evalDist_drawTwoBits]
  simp [encodes]

end PolyFunTest.PFunctor.Free.ParallelCoupling

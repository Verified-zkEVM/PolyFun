/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Support
public import PolyFun.Control.Monad.Measure.Countable
public import PolyFun.Control.Monad.Measure.Relational
public import PolyFun.PFunctor.Free.Measure.EvalDist
public import PolyFun.PFunctor.Free.Measure.Lintegral
public import ToCslib.MeasureTheory.Measure.AEBind
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Possible outputs and positive mass

PolyFun's `MonadAttach` support of a free program is the set of results some answers can reach.
This module relates it to `PFunctor.FreeM.measureFold`, defined in
`PolyFun/PFunctor/Free/Measure.lean`. For discrete answer spaces and measurable output
singletons, every result of positive mass is a possible output
(`mem_support_of_measureFold_singleton_ne_zero`). Conversely, when every
answer of every operation has positive mass, every possible output has positive mass
(`measureFold_singleton_ne_zero_of_mem_support`). In that case the two sets agree
(`support_eq_setOf_measureFold_ne_zero`).

Without full support the inclusion can be strict. An answer measure may give a reachable answer
zero mass, and then reachability and positive probability are separate notions.

Countable answer types give countable support (`support_countable`). For countable discrete
answer types and measurable output singletons, the measure fold is concentrated on that support
(`ae_mem_support_measureFold`), and an expectation is a sum over it
(`wpFold_lintegral_eq_tsum_support`). Free programs over countable discrete answers
therefore satisfy `CountableEvalDist`, through an instance of priority 20, like the measure
semantics it reads, so that an instance for a monad that unfolds to `FreeM` takes precedence.
A coupling judgment about a free program on the left can then also require the left result to be
a possible output (`relWP_and_mem_support_left`).
-/

@[expose] public section

open MeasureTheory

universe u v w uA

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, u}} [∀ a, MeasurableSpace (P.B a)]
  [∀ a, DiscreteMeasurableSpace (P.B a)] (μ : (a : P.A) → Measure (P.B a))
  {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A result of positive mass under the measure fold is a possible output. -/
theorem mem_support_of_measureFold_singleton_ne_zero {program : FreeM P α} {v : α}
    (h : measureFold μ program {v} ≠ 0) : v ∈ MonadAttach.support program := by
  contrapose h
  rw [measureFold_apply_eq_wpFold μ program (measurableSet_singleton v),
    wpFold_lintegral_indicator_of_notMem_support μ h]

/-- When every answer of every operation has positive mass, every possible output has positive
mass under the measure fold. -/
theorem measureFold_singleton_ne_zero_of_mem_support (hμ : ∀ a b, μ a {b} ≠ 0)
    {program : FreeM P α} {v : α} (h : v ∈ MonadAttach.support program) :
    measureFold μ program {v} ≠ 0 := by
  induction program using FreeM.rec with
  | pure x =>
    obtain rfl := FreeM.canReturn_pure_iff.mp h
    change Measure.dirac v {v} ≠ 0
    simp
  | liftBind a cont ih =>
    obtain ⟨b, hb⟩ := FreeM.mem_support_liftBind.1 h
    rw [measureFold_liftBind μ a cont Measurable.of_discrete.aemeasurable,
      Measure.bind_apply (measurableSet_singleton v) Measurable.of_discrete.aemeasurable]
    refine ne_of_gt (lt_of_lt_of_le ?_ (setLIntegral_le_lintegral {b} _))
    rw [lintegral_singleton]
    exact pos_iff_ne_zero.2 (mul_ne_zero (ih b hb) (hμ a b))

/-- Under answer measures of full support, the possible outputs of a program are exactly its
results of positive mass. -/
theorem support_eq_setOf_measureFold_ne_zero (hμ : ∀ a b, μ a {b} ≠ 0) (program : FreeM P α) :
    MonadAttach.support program = {v | measureFold μ program {v} ≠ 0} :=
  Set.ext fun _ => ⟨measureFold_singleton_ne_zero_of_mem_support μ hμ,
    mem_support_of_measureFold_singleton_ne_zero μ⟩

/-! ## Countable support -/

omit [∀ a, MeasurableSpace (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)] [MeasurableSpace α]
  [MeasurableSingletonClass α] in
/-- A free program over countable answer types has countably many possible outputs. -/
theorem support_countable [∀ a, Countable (P.B a)] (program : FreeM P α) :
    (MonadAttach.support program).Countable := by
  induction program with
  | pure x => simp
  | lift_bind a cont ih =>
    rw [support_lift_bind]
    exact Set.countable_iUnion ih

/-- Over countable discrete answer types, the measure fold of a program is concentrated on its
possible outputs. -/
theorem ae_mem_support_measureFold [∀ a, Countable (P.B a)] (program : FreeM P α) :
    ∀ᵐ v ∂measureFold μ program, v ∈ MonadAttach.support program := by
  change measureFold μ program (MonadAttach.support program)ᶜ = 0
  rw [measureFold_apply_eq_wpFold μ program (support_countable program).measurableSet.compl]
  exact (wpFold_congr_of_forall_mem_support _ fun v hv =>
    Set.indicator_of_notMem (not_not.2 hv) _).trans (wpFold_lintegral_zero μ program)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Over countable answers, an expectation is the sum over the possible outputs of the
probability of each times the value there. The probability of an output is the fold of its
indicator, so the statement needs no measurable structure on the results. -/
theorem wpFold_lintegral_eq_tsum_support [∀ a, Countable (P.B a)] (program : FreeM P α)
    (post : α → ENNReal) :
    wpFold (OpSpec.lintegral μ) program post =
      ∑' v : MonadAttach.support program,
        wpFold (OpSpec.lintegral μ) program (({v.val} : Set α).indicator 1) * post v := by
  let _ : MeasurableSpace α := ⊤
  rw [← lintegral_measureFold_eq_wpFold μ _ Measurable.of_discrete,
    ← Measure.restrict_eq_self_of_ae_mem (ae_mem_support_measureFold μ program),
    lintegral_countable _ (support_countable program)]
  refine tsum_congr fun v => ?_
  rw [measureFold_apply_eq_wpFold μ _ (measurableSet_singleton _), mul_comm]

/-- Over countable discrete answer types, every output measure is concentrated on the countable
set of possible outputs. -/
instance (priority := 20) instCountableEvalDistFreeM [P.AnswerMeasure] [∀ a, Countable (P.B a)] :
    CountableEvalDist (FreeM.{v, uA, u} P) where
  exists_countable_ae_mem program :=
    ⟨_, support_countable program, ae_mem_support_measureFold _ program⟩

/-- Take countable discrete answer types and measurable output singletons. Then a coupling
judgment with a free program on the left may also require the left result to be a possible
output. -/
theorem relWP_and_mem_support_left [∀ a, Countable (P.B a)] [P.AnswerMeasure]
    {m : Type w → Type*} [EvalDistSemantics m] {β : Type w} [MeasurableSpace β]
    {program : FreeM P α} {my : m β} {R : α → β → Prop}
    (h : ExpectationWP.RelWP program my R) :
    ExpectationWP.RelWP program my (fun a b => a ∈ MonadAttach.support program ∧ R a b) :=
  ExpectationWP.CouplingPost.and_of_ae_left h (ae_mem_support_measureFold _ program)

end PFunctor.FreeM

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Instances
public import PolyFun.Realizability.Quantitative.Polynomial

public import PolyFun.Realizability.Quantitative.Reference

/-!
# Polynomial quantitative-realizability checks

The cost-free fixture builds the complete explicit polynomial model. Its zero size function also
makes every bidirectional structural encoding-size certificate immediate. A second fixture, whose
every represented value has encoded size one, carries structural certificates with nonzero sizes
and an output-size recovery, and no zero polynomial certifies its nonzero returned payload. The
fixtures are inhabitation witnesses: they fail to elaborate if a class gains a field that these
backends cannot satisfy. `no_zero_output_recovery` fails if an output-size recovery stops bounding
the returned size.
-/

public section

namespace PFunctor.QuantitativePolynomialTest

open Complexity
open DynSystem.DynComputation

/-- Shared zero-cost reference model for structural resource checks. -/
abbrev zeroBackend := QuantitativeStepClass.Reference.zero

/-- Every function has a zero-cost, zero-growth certificate in the cost-free fixture. -/
def zeroPolyRealizer {A B : Type} (a : StepClass.unconstrained.Str A)
    (b : StepClass.unconstrained.Str B) (f : A → B) : zeroBackend.PolyRealizer a b f where
  code := PUnit.unit
  work := FirstOrderPolynomial.const 0
  outputSize := FirstOrderPolynomial.const 0
  work_le _ := le_rfl
  outputSize_le _ := le_rfl

/-- Polynomial composition certificate for the cost-free fixture. -/
def zeroPolynomialComposition : zeroBackend.PolynomialComposition where
  identityWork _ := FirstOrderPolynomial.const 0
  cost_identity_le _ _ := le_rfl
  composeOverhead _ _ := FirstOrderPolynomial.const 0
  composeOverhead_le _ _ _ := le_rfl

/-- Explicit structural choices for the cost-free fixture. -/
def zeroKernel : zeroBackend.StructuralKernel where
  cProd := inferInstance
  cSum := inferInstance
  cOption := inferInstance
  cDistributive := inferInstance
  qProd := inferInstance
  qSum := inferInstance
  qOption := inferInstance
  qDistributive := inferInstance

/-- Polynomial structural operations and bidirectional size laws for the fixture. -/
def zeroStructural : zeroBackend.PolynomialStructuralClosure zeroKernel where
  fst _ _ := zeroPolyRealizer _ _ Prod.fst
  snd _ _ := zeroPolyRealizer _ _ Prod.snd
  pair _ _ := zeroPolyRealizer _ _ _
  inl _ _ := zeroPolyRealizer _ _ Sum.inl
  inr _ _ := zeroPolyRealizer _ _ Sum.inr
  elim _ _ := zeroPolyRealizer _ _ _
  optionMap _ := zeroPolyRealizer _ _ _
  optionNone _ _ := zeroPolyRealizer _ _ fun _ ↦ none
  optionBindContext _ := zeroPolyRealizer _ _ _
  optionSome _ := zeroPolyRealizer _ _ Option.some
  distribute _ _ _ := zeroPolyRealizer _ _ _
  prodSize _ _ := FirstOrderPolynomial.const 0
  size_prod_le _ _ _ := le_rfl
  prodLeftSize _ _ := FirstOrderPolynomial.const 0
  size_prod_fst_le _ _ _ := le_rfl
  prodRightSize _ _ := FirstOrderPolynomial.const 0
  size_prod_snd_le _ _ _ := le_rfl
  sumLeftSize _ _ := FirstOrderPolynomial.const 0
  size_sum_inl_le _ _ _ := le_rfl
  sumRightSize _ _ := FirstOrderPolynomial.const 0
  size_sum_inr_le _ _ _ := le_rfl
  sumPayloadSize _ _ := FirstOrderPolynomial.const 0
  size_sum_getLeft_le _ _ _ := le_rfl
  size_sum_getRight_le _ _ _ := le_rfl
  optionSomeSize _ := FirstOrderPolynomial.const 0
  size_option_some_le _ _ := le_rfl
  optionPayloadSize _ := FirstOrderPolynomial.const 0
  size_option_get_le _ _ := le_rfl

/-- A query interface with one position and no possible response. -/
abbrev emptyResponse : PFunctor := PFunctor.mk PUnit fun _ ↦ PEmpty

/-- Unit boundary used to exercise returned-output size recovery. -/
abbrev unitBoundary : Boundary StepClass.unconstrained emptyResponse PUnit PUnit :=
  Boundary.unconstrained emptyResponse PUnit PUnit

/-- A fixture whose every represented value has encoded size one. -/
@[expose]
def oneSizeBackend : QuantitativeStepClass StepClass.unconstrained where
  Realizer _ _ _ := PUnit
  size _ _ := 1
  cost _ _ := 0
  admissible _ := True.intro

instance : oneSizeBackend.HasComposition where
  identity _ := PUnit.unit
  compose _ _ := PUnit.unit
  composeOverhead _ _ _ := 0
  cost_compose_le _ _ _ := le_rfl

instance : oneSizeBackend.HasExactComposition where
  cost_compose_eq _ _ _ := rfl

instance : oneSizeBackend.HasProd where
  fst _ _ := PUnit.unit
  snd _ _ := PUnit.unit
  pair _ _ := PUnit.unit

instance : oneSizeBackend.HasSum where
  inl _ _ := PUnit.unit
  inr _ _ := PUnit.unit
  elim _ _ := PUnit.unit

instance : oneSizeBackend.HasOption where
  map _ := PUnit.unit
  none _ _ := PUnit.unit
  bindContext _ := PUnit.unit
  some _ := PUnit.unit

instance : oneSizeBackend.IsDistributive where
  distribute _ _ _ := PUnit.unit

/-- Every function has zero work and constant-one output growth in the nonzero fixture. -/
def onePolyRealizer {A B : Type} (a : StepClass.unconstrained.Str A)
    (b : StepClass.unconstrained.Str B) (f : A → B) : oneSizeBackend.PolyRealizer a b f where
  code := PUnit.unit
  work := FirstOrderPolynomial.const 0
  outputSize := FirstOrderPolynomial.const 1
  work_le _ := le_rfl
  outputSize_le _ := le_rfl

/-- Explicit structural choices for the nonzero fixture. -/
def oneKernel : oneSizeBackend.StructuralKernel where
  cProd := inferInstance
  cSum := inferInstance
  cOption := inferInstance
  cDistributive := inferInstance
  qProd := inferInstance
  qSum := inferInstance
  qOption := inferInstance
  qDistributive := inferInstance

/-- Polynomial structural laws checked against genuinely nonzero encodings. -/
def oneStructural : oneSizeBackend.PolynomialStructuralClosure oneKernel where
  fst _ _ := onePolyRealizer _ _ Prod.fst
  snd _ _ := onePolyRealizer _ _ Prod.snd
  pair _ _ := onePolyRealizer _ _ _
  inl _ _ := onePolyRealizer _ _ Sum.inl
  inr _ _ := onePolyRealizer _ _ Sum.inr
  elim _ _ := onePolyRealizer _ _ _
  optionMap _ := onePolyRealizer _ _ _
  optionNone _ _ := onePolyRealizer _ _ fun _ ↦ none
  optionBindContext _ := onePolyRealizer _ _ _
  optionSome _ := onePolyRealizer _ _ Option.some
  distribute _ _ _ := onePolyRealizer _ _ _
  prodSize _ _ := FirstOrderPolynomial.const 1
  size_prod_le _ _ _ := le_rfl
  prodLeftSize _ _ := FirstOrderPolynomial.const 1
  size_prod_fst_le _ _ _ := le_rfl
  prodRightSize _ _ := FirstOrderPolynomial.const 1
  size_prod_snd_le _ _ _ := le_rfl
  sumLeftSize _ _ := FirstOrderPolynomial.const 1
  size_sum_inl_le _ _ _ := le_rfl
  sumRightSize _ _ := FirstOrderPolynomial.const 1
  size_sum_inr_le _ _ _ := le_rfl
  sumPayloadSize _ _ := FirstOrderPolynomial.const 1
  size_sum_getLeft_le _ _ _ := le_rfl
  size_sum_getRight_le _ _ _ := le_rfl
  optionSomeSize _ := FirstOrderPolynomial.const 1
  size_option_some_le _ _ := le_rfl
  optionPayloadSize _ := FirstOrderPolynomial.const 1
  size_option_get_le _ _ := le_rfl

/-- Identity growth honestly recovers the unit payload from its tagged readout. -/
def oneSizeOutputRecovery : oneSizeBackend.PolyOutputSizeRecovery unitBoundary where
  polynomial := FirstOrderPolynomial.input
  output_le _ := le_rfl

/-- A zero polynomial cannot certify a nonzero returned payload, preventing output construction
from being treated as a free consequence of a short trace. -/
theorem no_zero_output_recovery :
    ¬ ∃ recovery : oneSizeBackend.PolyOutputSizeRecovery unitBoundary,
      recovery.polynomial = FirstOrderPolynomial.const 0 := by
  rintro ⟨recovery, hpolynomial⟩
  have hsize := recovery.output_le PUnit.unit
  rw [hpolynomial] at hsize
  simp [oneSizeBackend] at hsize

/-- Complete explicit polynomial model for the cost-free fixture. -/
def zeroModel : zeroBackend.PolynomialModel where
  composition := inferInstance
  kernel := zeroKernel
  polynomialComposition := zeroPolynomialComposition
  structural := zeroStructural

end PFunctor.QuantitativePolynomialTest

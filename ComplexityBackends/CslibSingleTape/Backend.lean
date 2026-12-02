/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Realizability.Quantitative
public import ComplexityBackends.CslibSingleTape.PolyTime

/-!
# Cslib's single-tape backend for quantitative PolyFun realizability

This module connects the generic quantitative realizability layer of
`PolyFun/Realizability/Quantitative.lean` to cslib's single-tape Turing machines. A type is
represented by a raw Boolean-string encoding. A quantitative realizer of a function is an
`EncPolyTime` witness, and its work charge at an input is the witness's certified time
polynomial evaluated at the encoded input length.

## Main definitions

- `ComplexityBackends.CslibSingleTape.Backend.encodingStepClass`: the step class whose
  representations are encodings `type → List Bool` and which admits every function.
- `ComplexityBackends.CslibSingleTape.Backend.quantitative`: the quantitative step class whose
  realizers are `EncPolyTime` witnesses, with encoding length as size and the time polynomial as
  cost.

## Main statements

- `ComplexityBackends.CslibSingleTape.Backend.cost_eq_time_envelope`: the cost of a realizer is
  its time polynomial at the encoded input length.

## Implementation notes

The qualitative step class accepts every function on purpose. Its role is to carry concrete
encodings into the generic boundary and trace API. Only the quantitative realizer, an
`EncPolyTime` witness, gives a machine that computes the function.
-/

public section

universe u

namespace ComplexityBackends.CslibSingleTape.Backend

open PFunctor

/-- Raw Boolean-string representations with unconstrained qualitative
admissibility. Concrete quantitative morphisms still require cslib code.

This definition is reducibly exposed so that `encodingStepClass.Str type`
elaborates as the function type `type → List Bool` across module boundaries. -/
abbrev encodingStepClass : StepClass.{u, u} where
  Str type := type → List Bool
  Hom _ _ _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- Encodes a pair by concatenating the encodings of its two components. -/
@[instance_reducible] instance instHasProd : encodingStepClass.HasProd where
  prod left right value := left value.1 ++ right value.2
  fst_mem _ _ := trivial
  snd_mem _ _ := trivial
  pair_mem _ _ := trivial

@[simp] theorem prod_apply {A B : Type u} (left : A → List Bool)
    (right : B → List Bool) (value : A × B) :
    instHasProd.prod left right value = left value.1 ++ right value.2 := rfl

/-- Encodes `Sum.inl a` as `false` followed by the encoding of `a`, and `Sum.inr b` as `true`
followed by the encoding of `b`. -/
@[instance_reducible] instance instHasSum : encodingStepClass.HasSum where
  sum left right := Sum.elim (fun value ↦ false :: left value)
    (fun value ↦ true :: right value)
  inl_mem _ _ := trivial
  inr_mem _ _ := trivial
  elim_mem _ _ := trivial

@[simp] theorem sum_inl {A B : Type u} (left : A → List Bool)
    (right : B → List Bool) (value : A) :
    instHasSum.sum left right (Sum.inl value) = false :: left value := rfl

@[simp] theorem sum_inr {A B : Type u} (left : A → List Bool)
    (right : B → List Bool) (value : B) :
    instHasSum.sum left right (Sum.inr value) = true :: right value := rfl

/-- Encodes `none` as `[false]` and `some a` as `true` followed by the encoding of `a`. -/
@[instance_reducible] instance instHasOption : encodingStepClass.HasOption where
  option encoding
    | none => [false]
    | some value => true :: encoding value
  omap_mem _ := trivial
  none_mem _ _ := trivial
  obindCtx_mem _ := trivial
  some_mem _ := trivial

@[simp] theorem option_none {A : Type u} (encoding : A → List Bool) :
    instHasOption.option encoding none = [false] := rfl

@[simp] theorem option_some {A : Type u} (encoding : A → List Bool) (value : A) :
    instHasOption.option encoding (some value) = true :: encoding value := rfl

instance : encodingStepClass.IsDistributive where
  distrib_mem _ _ _ := trivial

/-- Cslib single-tape code as a concrete quantitative backend. The work charge
is a certified operational upper envelope, not an exact step counter.

This definition is reducibly exposed so that its generic `Realizer` family
elaborates as `EncPolyTime`; the named size and cost laws below remain the proof
API. -/
noncomputable abbrev quantitative : QuantitativeStepClass encodingStepClass where
  Realizer source target function := EncPolyTime source target function
  size representation value := (representation value).length
  cost := @fun _ _ source _ _ code input ↦
    code.time.eval (source input).length
  admissible _ := trivial

noncomputable instance : quantitative.HasComposition where
  identity representation := EncPolyTime.id representation
  compose first second := first.comp second
  composeOverhead := @fun _ _ _ source _ _ _ _ first second input ↦
    second.time.eval
      (1 + (source input).length + first.time.eval (source input).length)
  cost_compose_le := @fun _ _ _ source target _ function _ first second input ↦ by
    change (first.comp second).time.eval (source input).length ≤
      first.time.eval (source input).length +
        second.time.eval (target (function input)).length +
        second.time.eval
          (1 + (source input).length + first.time.eval (source input).length)
    rw [EncPolyTime.comp_time_eval]
    omega

@[simp] theorem size_eq_length {type : Type u} (representation : type → List Bool)
    (value : type) : quantitative.size representation value = (representation value).length :=
  rfl

@[simp] theorem cost_eq_time_envelope {source target : Type u}
    {sourceEncoding : source → List Bool} {targetEncoding : target → List Bool}
    {function : source → target}
    (code : EncPolyTime sourceEncoding targetEncoding function) (input : source) :
    quantitative.cost code input = code.time.eval (sourceEncoding input).length :=
  rfl

end ComplexityBackends.CslibSingleTape.Backend

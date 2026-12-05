/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Samuel Schlesinger
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

public import PolyFun.Realizability.PolyRun
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-time multi-tape machines as a step class

A represented type carries an injective binary encoding. The admissible local steps are
Frontier's polynomial-time functions on these encodings. The step class uses the same framed
pair encoding as the machine operations for pairing and projecting results. Sums and optional
values use Frontier's tagged and option encodings. Products distribute over sums: case analysis
on the sum component of a pair can read the other component. The sum, distributivity and option
instances are at `Type`, where Frontier states its sum and option rules.

The size of a value is the length of its encoding, the measure in Frontier's clocks. These sizes
satisfy `StepClass.IsPolySize`: a polynomial-time map has output of length polynomial in the length
of its input, the encoding of a pair is at most one more than twice the combined length of its
components, and the encodings of sums and present optional values add one bit to their payload.
-/

public section

namespace PFunctor.StepClass

open Turing.MultiTapeTM

universe u

/-- The represented maps computed in polynomial time by deterministic multi-tape machines. -/
abbrev multiTapePolyTime : StepClass.{u, u} where
  Str A := A ↪ List Bool
  Hom input output f := ComputableInPolyTime f input output
  id_mem _ := ComputableInPolyTime.id'
  comp_mem hf hg := hg.comp hf

/-- Product representations use Frontier's framed concatenation of the two encoded values. -/
instance : multiTapePolyTime.{u}.HasProd where
  prod := encPair
  fst_mem := ComputableInPolyTime.fst
  snd_mem := ComputableInPolyTime.snd
  pair_mem := ComputableInPolyTime.prod

/-- Sum representations use Frontier's tagged encoding. -/
instance multiTapePolyTime.instHasSum : multiTapePolyTime.{0}.HasSum where
  sum := encSum
  inl_mem := ComputableInPolyTime.sumInl
  inr_mem := ComputableInPolyTime.sumInr
  elim_mem := ComputableInPolyTime.sumElim

/-- Case analysis on the sum component of a pair keeps the other component. -/
instance multiTapePolyTime.instIsDistributive : multiTapePolyTime.{0}.IsDistributive where
  distrib_mem a b i := ComputableInPolyTime.sumElimWithInput (ComputableInPolyTime.fst _ i)
    ((ComputableInPolyTime.sumInl _ _).comp
      ((ComputableInPolyTime.snd _ a).prod (ComputableInPolyTime.fst _ _).snd'))
    ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.snd _ b).prod (ComputableInPolyTime.fst _ _).snd'))

/-- Optional values use Frontier's option encoding. -/
instance multiTapePolyTime.instHasOption : multiTapePolyTime.{0}.HasOption where
  option := encOption
  omap_mem hf := ComputableInPolyTime.optionMapWithInput .id'
    (ComputableInPolyTime.comp hf (ComputableInPolyTime.snd _ _))
  none_mem _ _ := .const none
  obindCtx_mem {_ _ _ a _ e k} hk := by
    have h := ComputableInPolyTime.optionElimWithInput (body := fun y j => k (j, y.2))
      (ComputableInPolyTime.fst (encOption a) e) (.const none)
      (ComputableInPolyTime.comp hk ((ComputableInPolyTime.snd (encPair (encOption a) e) a).prod
        (ComputableInPolyTime.fst _ _).snd'))
    refine h.of_enc_eq ?_
    rintro ⟨_ | _, _⟩ <;> rfl
  some_mem := ComputableInPolyTime.optionSome

/-! ## Sizes of encoded values -/

/-- The size of a value is the length of its encoding, the measure in Frontier's clocks. -/
instance multiTapePolyTime.instHasSize : multiTapePolyTime.{u}.HasSize where
  size encode value := (encode value).length

/-- Sizes are polynomial along polynomial-time maps, whose output length is bounded by their
running time, in the components of a framed pair, and for the payload of a tagged sum or present
optional value, which is one bit shorter than its encoding. -/
instance multiTapePolyTime.instIsPolySize : multiTapePolyTime.{0}.IsPolySize where
  size_hom hf := hf.polyBounded_length.exists_le
  size_prod_le a b := ⟨2, 1, fun x y => by
    change (encPair a b (x, y)).length ≤ 2 * ((a x).length + (b y).length + 1) ^ 1
    rw [length_encPair, pow_one]
    dsimp only
    omega⟩
  size_sum_payload a b := ⟨1, 1, fun value => by
    change value.elim (fun x => (a x).length) (fun y => (b y).length) ≤
      1 * ((encSum a b value).length + 1) ^ 1
    rw [length_encSum]
    cases value <;> simp <;> omega⟩
  size_option_payload a := ⟨1, 1, fun value => by
    change value.elim 0 (fun x => (a x).length) ≤ 1 * ((encOption a value).length + 1) ^ 1
    cases value with
    | none => exact Nat.zero_le _
    | some x =>
      simp only [Option.elim_some, encOption_some, List.length_cons, one_mul, pow_one]
      omega⟩

end PFunctor.StepClass

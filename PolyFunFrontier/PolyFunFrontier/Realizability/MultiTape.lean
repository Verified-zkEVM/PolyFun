/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Samuel Schlesinger
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

public import PolyFun.Realizability.Closure
public import PolyFun.Realizability.Interface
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
on the sum component of a pair can read the other component. An optional value can be read with a
retained fallback (`StepClass.HasOptionGetD`). The sum, distributivity and option instances are at
`Type`, where Frontier states its sum and option rules.

The size of a value is the length of its encoding, the measure in Frontier's clocks. These sizes
satisfy `StepClass.IsPolySize`: a polynomial-time map has output of length polynomial in the length
of its input, the encoding of a pair is at most one more than twice the combined length of its
components, and the encodings of sums and present optional values add one bit to their payload.

The pullback of the identity lens compares the position of an answer index with the exposed
position. `Lens.isAdmissible_id_multiTapePolyTime` makes it admissible once that position can be
read off an encoded index in polynomial time. This gives the tag test `htag` of `Realization.call`
and `isRealizableBy_call`, in `PolyFun/Realizability/Closure.lean`, and of `PolyRun.call`, in
`PolyFun/Realizability/PolyRunClosure.lean`. On a represented interface alone, the same condition
makes it tagged (`InterfaceBoundary.isTagged_multiTapePolyTime`), so it is an object of
`RepresentedInterface multiTapePolyTime`.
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

/-- Reading an optional value with a retained fallback runs in polynomial time. -/
instance multiTapePolyTime.instHasOptionGetD : multiTapePolyTime.{0}.HasOptionGetD where
  getD_mem := ComputableInPolyTime.optionGetD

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

/-! ## The tag test of the identity lens -/

/-- At `StepClass.multiTapePolyTime`, the identity lens is admissible at a boundary's position and
index encodings once the position of an index can be read off in polynomial time. Its answer
pullback compares that position with the exposed one through their common encoding. This is the
hypothesis `htag` of `Realization.call`, `isRealizableBy_call` and `PolyRun.call`. -/
theorem _root_.PFunctor.Lens.isAdmissible_id_multiTapePolyTime {p : PFunctor.{0, 0}}
    [DecidableEq p.A] {α β : Type} (bd : DynSystem.DynComputation.Boundary multiTapePolyTime p α β)
    (hfst : ComputableInPolyTime (fun index : p.Idx => index.1) bd.idx bd.pos) :
    (Lens.id p).IsAdmissible multiTapePolyTime bd bd.pos bd.idx where
  onPos := ComputableInPolyTime.id'
  onPull := by
    have hindex : ComputableInPolyTime (fun x : ((β ⊕ p.A) × p.Idx) × p.A => x.1.2)
        (encPair (encPair (encSum bd.out bd.pos) bd.idx) bd.pos) bd.idx :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    refine (ComputableInPolyTime.sumElimWithInput (value := fun x : (β ⊕ p.A) × p.Idx => x.1)
      (left := fun _ _ => none)
      (right := fun x position => if decide (x.2.1 = position) then some x.2 else none)
      (ComputableInPolyTime.fst _ _) (.const none)
      (ComputableInPolyTime.ite ((hfst.comp hindex).decide_eq' (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.optionSome _).comp hindex) (.const none))).of_enc_eq ?_
    rintro ⟨_ | position, index, direction⟩
    · rfl
    · refine congrArg _ ?_
      by_cases h : index = position
      · subst h
        exact ((Lens.id p).pullHeadIdx_inr_toFunA β index direction).trans
          (ite_eq_left (decide_eq_true rfl)).symm
      · exact ((Lens.id p).pullHeadIdx_inr_of_ne β position (index := ⟨index, direction⟩) h).trans
          (ite_eq_right fun hd => h (of_decide_eq_true hd)).symm

/-- At `StepClass.multiTapePolyTime`, a represented interface is tagged once the position of an
answer index can be read off in polynomial time. -/
theorem _root_.PFunctor.DynSystem.DynComputation.InterfaceBoundary.isTagged_multiTapePolyTime
    {p : PFunctor.{0, 0}} [DecidableEq p.A]
    (ib : DynSystem.DynComputation.InterfaceBoundary multiTapePolyTime p)
    (hfst : ComputableInPolyTime (fun index : p.Idx => index.1) ib.idx ib.pos) : ib.IsTagged :=
  DynSystem.DynComputation.InterfaceBoundary.isTagged_interface
    (Lens.isAdmissible_id_multiTapePolyTime (α := p.A) (β := p.A)
      ⟨ib.pos, ib.pos, ib.pos, ib.idx⟩ hfst)

end PFunctor.StepClass

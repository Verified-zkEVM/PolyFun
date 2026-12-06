/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
-- frontier: CslibFrontier.Computability.Probabilistic.Finite

public import PolyFun.Realizability.Silent
public import PolyFunFrontier.PFunctor.Free.Realization
public import PolyFunFrontier.Realizability.Adequacy
public import PolyFunFrontier.Realizability.MultiTape.Loop
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Probabilistic.Finite

/-!
# Strict PPT conclusions of derivations

A derivation of `IsPolyRealizableBy` or `IsPolyRealizableWithSilent` at the step class
`StepClass.multiTapePolyTime` follows the program; this file turns it into the statement about the
handled program. Against a handler with the certificate of `PolyRun.isPPTOn`, the handled program
is strict PPT (`IsPolyRealizableBy.isPPTOn`, `IsPolyRealizableWithSilent.isPPTOn`), and one finite
probabilistic machine realizes it (`IsPolyRealizableBy.machineRealization`,
`IsPolyRealizableWithSilent.machineRealization`). The conclusions name the program the user wrote
and the user's handler: the silent calls of the loops, the machine and its sizes do not appear.

The silent calls need encodings of the positions and answer indices of `p + y`. Positions are the
tagged sum of the positions of `p` and the unit (`PFunctor.encSilentPos`), and answer indices are
the tagged sum of the answer indices of `p` and the unit (`PFunctor.encSilentIdx`).
`Boundary.withSilent` puts them on a boundary over `p`. At these encodings, everything the silent
calls need follows from the one map a boundary over `p` already needs: reading the position of an
answer index in polynomial time. That map gives the tag test of `p + y`
(`PFunctor.computableInPolyTime_fst_silent`) and the admissibility of `Lens.inl`
(`Lens.isAdmissible_inl_silent`). The handler certificate of `PolyRun.isPPTOn` for
`handler.sum Handler.silent` follows from the certificate of `handler`
(`Handler.isPPTOn_sum_silent`).

The loop rules `IsPolyRealizableWithSilent.foldlM_multiTapePolyTime`,
`IsPolyRealizableWithSilent.findSomeM?_multiTapePolyTime` and
`IsPolyRealizableWithSilent.iterateM_multiTapePolyTime` supply the list and count encodings, the
silent call and the tag test of the core loop rules.

## Main definitions

* `PFunctor.encSilentPos`, `PFunctor.encSilentIdx`: the encodings of the positions and answer
  indices of `p + y`.
* `PFunctor.DynSystem.DynComputation.Boundary.withSilent`: a boundary over `p` moved to `p + y`.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.machineRealization`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.machineRealization`: the machine
  realization of the handled program.

## Main statements

* `PFunctor.Handler.isPPTOn_sum_silent`: the certificate of a handler `handler` gives the
  certificate of `handler.sum Handler.silent`.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.withSilent`:
  a polynomial run over `p` gives one with silent calls.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.isPPTOn`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.isPPTOn`: the handled program is
  strict PPT.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.foldlM_multiTapePolyTime`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.findSomeM?_multiTapePolyTime`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.iterateM_multiTapePolyTime`: the
  loops with no calls of their own, over lists and counts in Frontier's encodings.
-/

public section

open Turing.MultiTapeTM Cslib Cslib.Probability

namespace PFunctor

variable {p : PFunctor.{0, 0}}

/-! ## Encodings of the silent summand -/

/-- The answer indices of `p + y` are those of `p` and the one silent answer. -/
@[expose] def silentIdxEquiv : (p + y.{0, 0}).Idx ≃ p.Idx ⊕ Unit where
  toFun
    | ⟨.inl position, direction⟩ => .inl ⟨position, direction⟩
    | ⟨.inr _, _⟩ => .inr ()
  invFun
    | .inl index => ⟨.inl index.1, index.2⟩
    | .inr _ => ⟨.inr PUnit.unit, PUnit.unit⟩
  left_inv := by
    rintro ⟨_ | ⟨⟩, direction⟩
    · rfl
    · cases direction
      rfl
  right_inv := by
    rintro (_ | ⟨⟩) <;> rfl

/-- The positions of `p + y`: the tagged sum of the positions of `p` in the encoding `pos` and the
silent position. -/
@[expose] def encSilentPos (pos : p.A ↪ List Bool) : (p + y.{0, 0}).A ↪ List Bool :=
  encSum pos encUnit

/-- The answer indices of `p + y`: the tagged sum of the answer indices of `p` in the encoding
`idx` and the silent answer. -/
@[expose] def encSilentIdx (idx : p.Idx ↪ List Bool) : (p + y.{0, 0}).Idx ↪ List Bool :=
  encOfEquiv silentIdxEquiv (encSum idx encUnit)

variable {pos : p.A ↪ List Bool} {idx : p.Idx ↪ List Bool}

/-- The tag test of `p + y`: the position of an answer index is read in polynomial time at the
silent encodings when it is at the encodings of `p`. -/
theorem computableInPolyTime_fst_silent
    (hfst : ComputableInPolyTime (fun index : p.Idx => index.1) idx pos) :
    ComputableInPolyTime (fun index : (p + y.{0, 0}).Idx => index.1) (encSilentIdx idx)
      (encSilentPos pos) := by
  have hsum : ComputableInPolyTime (Sum.elim (fun index : p.Idx => (.inl index.1 : p.A ⊕ Unit))
      fun _ => .inr ()) (encSum idx encUnit) (encSum pos encUnit) :=
    ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInl _ _).comp hfst)
      ((ComputableInPolyTime.sumInr _ _).comp .id')
  refine (hsum.comp (ComputableInPolyTime.of_eq (f := silentIdxEquiv) fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_ | ⟨⟩, _⟩ <;> rfl

/-! ## A handler summed with the silent handler -/

/-- The certificate of `PolyRun.isPPTOn` for a handler gives the certificate for
`handler.sum Handler.silent`, at the silent encodings. -/
theorem Handler.isPPTOn_sum_silent (handler : Handler ProbComp p)
    (hhandler : IsPPTOn pos idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position) :
    IsPPTOn (encSilentPos pos) (encSilentIdx idx) fun position =>
      (fun answer => (⟨position, answer⟩ : (p + y.{0, 0}).Idx)) <$>
        (handler.sum Handler.silent) position := by
  have hsilent : IsPPTOn (encSilentPos pos) (encSilentIdx idx) fun _ =>
      pure (⟨.inr PUnit.unit, PUnit.unit⟩ : (p + y.{0, 0}).Idx) :=
    (ComputableInPolyTime.const _).isPPTOn
  rcases isEmpty_or_nonempty p.A with hempty | hnonempty
  · refine hsilent.congr ?_
    rintro (position | ⟨⟩)
    · exact isEmptyElim position
    · rfl
  obtain ⟨position₀⟩ := hnonempty
  -- A position of `p` is read with a fallback, which only the silent position reaches.
  let left (position : (p + y.{0, 0}).A) : p.A := position.elim _root_.id fun _ => position₀
  have hleft : ComputableInPolyTime left (encSilentPos pos) pos :=
    ComputableInPolyTime.sumElim .id' (.const position₀)
  have hinl : ComputableInPolyTime (fun index : p.Idx => silentIdxEquiv.symm (.inl index)) idx
      (encSilentIdx idx) :=
    (ComputableInPolyTime.sumInl idx encUnit).of_enc_eq fun _ => rfl
  have hisLeft : ComputableInPolyTime (fun position : (p + y.{0, 0}).A => position.isLeft)
      (encSilentPos pos) encBool :=
    (ComputableInPolyTime.sumElim (.const true) (.const false)).of_enc_eq
      fun position => by cases position <;> rfl
  refine (IsPPTOn.finite_cases (tagEncoding := encBool) (tag := fun position => position.isLeft)
    (branch := fun choice position => if choice then
      (fun index => silentIdxEquiv.symm (.inl index)) <$>
        ((fun answer => (⟨left position, answer⟩ : p.Idx)) <$> handler (left position))
    else pure ⟨.inr PUnit.unit, PUnit.unit⟩) hisLeft fun choice => ?_).congr ?_
  · cases choice
    · exact hsilent
    · exact (hhandler.preprocess hleft).map hinl
  · rintro (position | ⟨⟩)
    · exact congrArg ProbComp.eval (Functor.map_map _ _ _)
    · exact congrArg ProbComp.eval (map_pure _ _).symm

end PFunctor

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{0, 0}} {α β : Type}

/-- A boundary over `p` moved to `p + y`: the same input and result encodings, with the silent
encodings of the positions and answer indices. -/
abbrev Boundary.withSilent (bd : Boundary multiTapePolyTime p α β) :
    Boundary multiTapePolyTime (p + y.{0, 0}) α β :=
  bd.withInterface (encSilentPos bd.pos) (encSilentIdx bd.idx)

/-- At the silent encodings, `Lens.inl` into `p + y` is admissible once the position of an answer
index of `p` is read in polynomial time. Its answer pullback is that of the identity lens of `p`
at the answer indices of `p`, and has no answer at the silent one. -/
theorem _root_.PFunctor.Lens.isAdmissible_inl_silent [DecidableEq p.A]
    (bd : Boundary multiTapePolyTime p α β)
    (hfst : ComputableInPolyTime (fun index : p.Idx => index.1) bd.idx bd.pos) :
    (Lens.inl (P := p) (Q := y.{0, 0})).IsAdmissible multiTapePolyTime bd (encSilentPos bd.pos)
      (encSilentIdx bd.idx) where
  onPos := ComputableInPolyTime.sumInl _ _
  onPull := by
    have hid := (Lens.isAdmissible_id_multiTapePolyTime bd hfst).onPull
    refine (ComputableInPolyTime.sumElimWithInput
      (value := fun x : (β ⊕ p.A) × (p + y.{0, 0}).Idx => silentIdxEquiv x.2)
      (left := fun x index => (Lens.id p).pullHeadIdx β (x.1, index)) (right := fun _ _ => none)
      ((ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.snd _ _))
      (hid.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))) (.const none)).of_enc_eq ?_
    rintro ⟨_ | position, _ | ⟨⟩, direction⟩
    · rfl
    · rfl
    · rename_i index
      refine congrArg _ ?_
      by_cases h : index = position
      · subst h
        exact (Lens.inl.pullHeadIdx_inr_toFunA β index direction).trans
          ((Lens.id p).pullHeadIdx_inr_toFunA β index direction).symm
      · exact (Lens.inl.pullHeadIdx_inr_of_ne β position (index := ⟨.inl index, direction⟩)
          fun h' => h (Sum.inl_injective h')).trans
          ((Lens.id p).pullHeadIdx_inr_of_ne β position (index := ⟨index, direction⟩) h).symm
    · exact congrArg _ (Lens.inl.pullHeadIdx_inr_of_ne β position (index := ⟨.inr _, direction⟩)
        Sum.inr_ne_inl)

variable [DecidableEq p.A] {allows : ∀ position, p.B position → Prop} {program : α → FreeM p β}

/-- A polynomial run over `p` gives a polynomial run with silent calls at the silent encodings,
once the position of an answer index is read in polynomial time. -/
theorem IsPolyRealizableBy.withSilent
    {bd : Boundary multiTapePolyTime p α β}
    (h : IsPolyRealizableBy multiTapePolyTime bd allows program)
    (hfst : ComputableInPolyTime (fun index : p.Idx => index.1) bd.idx bd.pos) :
    IsPolyRealizableWithSilent multiTapePolyTime bd.withSilent allows program :=
  IsPolyRealizableWithSilent.of_isPolyRealizableBy h (Lens.isAdmissible_inl_silent bd hfst)

/-! ## Conclusions -/

section Conclusions

variable {bd : Boundary multiTapePolyTime p α β} (handler : Handler ProbComp p)
  (hhandler : IsPPTOn bd.pos bd.idx fun position =>
    (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position)

include hhandler

/-- Let the handler be strict PPT at the boundary's position and index encodings. A program with a
polynomial run over the answers the handler can give is then strict PPT against the handler. -/
theorem IsPolyRealizableBy.isPPTOn
    (h : IsPolyRealizableBy multiTapePolyTime bd (fun position answer =>
      answer ∈ (ProbComp.eval (handler position)).support) program) :
    IsPPTOn bd.input bd.out fun input => (program input).liftM handler :=
  let ⟨run, hrun⟩ := h
  PolyRun.isPPTOn handler hhandler run hrun

/-- Let the handler be strict PPT at the boundary's position and index encodings. A program with a
polynomial run with silent calls, over the answers the handler can give, is then strict PPT
against the handler. The proof handles the program over `p + y` that the run implements by
`handler.sum Handler.silent`, which by `Handler.liftM_sum_silent` is handling its erasure,
`program`, by `handler`. -/
theorem IsPolyRealizableWithSilent.isPPTOn
    (h : IsPolyRealizableWithSilent multiTapePolyTime bd.withSilent (fun position answer =>
      answer ∈ (ProbComp.eval (handler position)).support) program) :
    IsPPTOn bd.input bd.out fun input => (program input).liftM handler := by
  obtain ⟨ticked, hticked, herase⟩ := h
  refine ((hticked.antitone (allows' := fun position answer =>
    answer ∈ (ProbComp.eval ((handler.sum Handler.silent) position)).support) ?_).isPPTOn
      (handler.sum Handler.silent) (Handler.isPPTOn_sum_silent handler hhandler)).congr
        fun input => ?_
  · rintro (position | position) answer hanswer
    · exact hanswer
    · trivial
  · rw [Handler.liftM_sum_silent, herase]

/-- The finite probabilistic machine, with its polynomial clock, that realizes a program with a
polynomial run against a handler that is strict PPT at the boundary's position and index
encodings. -/
noncomputable def IsPolyRealizableBy.machineRealization
    (h : IsPolyRealizableBy multiTapePolyTime bd (fun position answer =>
      answer ∈ (ProbComp.eval (handler position)).support) program) :
    FreeM.MachineRealization handler bd.input bd.out program :=
  FreeM.MachineRealization.ofIsPPTOn (h.isPPTOn handler hhandler)

/-- The finite probabilistic machine, with its polynomial clock, that realizes a program with a
polynomial run with silent calls against a handler that is strict PPT at the boundary's position
and index encodings. -/
noncomputable def IsPolyRealizableWithSilent.machineRealization
    (h : IsPolyRealizableWithSilent multiTapePolyTime bd.withSilent (fun position answer =>
      answer ∈ (ProbComp.eval (handler position)).support) program) :
    FreeM.MachineRealization handler bd.input bd.out program :=
  FreeM.MachineRealization.ofIsPPTOn (h.isPPTOn handler hhandler)

end Conclusions

/-! ## Loops in Frontier's encodings -/

section Loops

variable {bd : Boundary multiTapePolyTime p α β}
  (hfst : ComputableInPolyTime (fun index : p.Idx => index.1) bd.idx bd.pos)

namespace IsPolyRealizableWithSilent

include hfst

/-- A monadic left fold over a list in Frontier's list encoding, whose step has a polynomial run
with silent calls, has a polynomial run with silent calls. The invariant is that of
`IsPolyRealizableWithSilent.foldlM`. -/
theorem foldlM_multiTapePolyTime {ε : Type} {elemEnc : ε ↪ List Bool}
    {step : α → β → ε → FreeM p β}
    (hstep : IsPolyRealizableWithSilent multiTapePolyTime
      (bd.withInput (encPair bd.input (encPair bd.out elemEnc))).withSilent allows
        fun x ↦ step x.1 x.2.1 x.2.2)
    {init : α → β} (hinit : ComputableInPolyTime init bd.input bd.out) {list : α → List ε}
    (hlist : ComputableInPolyTime list bd.input (encList elemEnc))
    (invariant : α → β → List ε → Prop)
    (invariant_init : ∀ input, invariant input (init input) (list input))
    (invariant_step : ∀ input acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input acc head)
          fun acc' ↦ invariant input acc' tail)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input acc rest, rest <:+ list input → invariant input acc rest →
        HasSize.size bd.out acc ≤ bound input) :
    IsPolyRealizableWithSilent multiTapePolyTime bd.withSilent allows fun input ↦
      (list input).foldlM (step input) (init input) :=
  IsPolyRealizableWithSilent.foldlM (bd := bd.withSilent) (isListRep_encList elemEnc) hstep
    (.const _) (Lens.isAdmissible_id_multiTapePolyTime _ (computableInPolyTime_fst_silent hfst))
    hinit hlist invariant invariant_init invariant_step invariant_le

/-- A monadic search over a list in Frontier's list encoding, whose step has a polynomial run with
silent calls, has a polynomial run with silent calls. -/
theorem findSomeM?_multiTapePolyTime {ε : Type} {elemEnc : ε ↪ List Bool}
    {step : α → ε → FreeM p (Option β)}
    (hstep : IsPolyRealizableWithSilent multiTapePolyTime
      ((bd.withInput (encPair bd.input elemEnc)).withOut (encOption bd.out)).withSilent allows
        fun x ↦ step x.1 x.2)
    {list : α → List ε} (hlist : ComputableInPolyTime list bd.input (encList elemEnc)) :
    IsPolyRealizableWithSilent multiTapePolyTime (bd.withOut (encOption bd.out)).withSilent allows
      fun input ↦ (list input).findSomeM? (step input) :=
  IsPolyRealizableWithSilent.findSomeM? (bd := bd.withSilent) (isListRep_encList elemEnc)
    (optionCases_mem_multiTapePolyTime bd.out) hstep (.const _)
    (Lens.isAdmissible_id_multiTapePolyTime _ (computableInPolyTime_fst_silent hfst)) hlist

/-- A step with a polynomial run with silent calls, repeated a number of times in unary, has a
polynomial run with silent calls. The invariant is that of
`IsPolyRealizableWithSilent.iterateM_of_le_size`, since a unary count is its own size. -/
theorem iterateM_multiTapePolyTime {step : α → β → FreeM p β}
    (hstep : IsPolyRealizableWithSilent multiTapePolyTime
      (bd.withInput (encPair bd.input bd.out)).withSilent allows fun x ↦ step x.1 x.2)
    {count : α → ℕ} (hcount : ComputableInPolyTime count bd.input encUnary) {init : α → β}
    (hinit : ComputableInPolyTime init bd.input bd.out) (invariant : α → β → ℕ → Prop)
    (invariant_init : ∀ input, invariant input (init input) (count input))
    (invariant_step : ∀ input value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          invariant input value' left)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input value left, left ≤ count input → invariant input value left →
        HasSize.size bd.out value ≤ bound input) :
    IsPolyRealizableWithSilent multiTapePolyTime bd.withSilent allows fun input ↦
      Nat.iterateM (count input) (step input) (init input) :=
  IsPolyRealizableWithSilent.iterateM_of_le_size (bd := bd.withSilent) isNatRep_encUnary
    (fun count ↦ (size_encUnary count).ge) hstep (.const _)
    (Lens.isAdmissible_id_multiTapePolyTime _ (computableInPolyTime_fst_silent hfst)) hcount hinit
    invariant invariant_init invariant_step invariant_le

@[deprecated (since := "2026-12-05")] alias iterate_multiTapePolyTime := iterateM_multiTapePolyTime

end IsPolyRealizableWithSilent

end Loops

end PFunctor.DynSystem.DynComputation

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.PolyRunClosure
public import PolyFun.Realizability.Representation

/-!
# Representation invariance of polynomial runs

Whether a program has a polynomial run does not depend on the encodings at its boundary, up to
translation. Each statement is an equivalence assembled from two closure rules of
`PolyFun.Realizability.PolyRunClosure`, one in each direction:

* `isPolyRealizableOn_mapLens_iff`: relabelling a program along a lens with an admissible left
  inverse keeps exactly the programs with polynomial runs, when the allowed answers correspond.
  Both directions are `IsPolyRealizableOn.wrap`, and the way back uses
  `FreeM.mapLens_mapLens` and `FreeM.mapLens_id`.
* `isPolyRealizableOn_withInput_iff`: translatable input encodings, by `IsPolyRealizableOn.precomp`
  along the identity. This is where `StepClass.IsPolySize` enters: the rounds and the space are
  bounded in the size of the input, and translating it changes its size polynomially.
* `isPolyRealizableOn_withOut_iff`: translatable result encodings, by
  `IsPolyRealizableOn.mapResult` along the identity.
* `isPolyRealizableOn_iff_of_polyTranslatable`: the three together, for two boundaries whose input
  and result encodings translate and between whose interface encodings the identity lens is
  admissible in both directions.

The lens form rebuilds the run in each direction, so its rounds and space bounds change
polynomially. Two further results keep the machine:

* `isPolyRealizableOn_iff_of_boundary_polyTranslatable`: componentwise translatable boundaries,
  through `PolyRun.translateBoundary`. It is the polynomial-run counterpart of
  `isRealizableBy_iff_of_boundary_polyTranslatable` in `PolyFun.Realizability.Representation`, and
  needs no admissible tag test, but asks for translatable encodings of all four components.
* `IsPolyRealizableOn.mapRefines`: a refinement of step classes that keeps sizes
  (`StepClass.Refines.IsPolySized`) carries polynomial runs, through `PolyRun.mapRefines`. It is
  the polynomial-run counterpart of `IsRealizableBy.mono`. A refinement alone translates
  representations and admissibility; the two size comparisons of `Refines.IsPolySized` are what
  keep the rounds and the state bounded.
-/

@[expose] public section

universe u v v₂

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β : Type u}
  {C : StepClass.{u, v}} [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
  {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop} {s : Set α}
  [DecidableEq p.A] {program : α → FreeM p β}

/-! ## Interfaces -/

/-- Relabelling along a lens `e` with an admissible left inverse `e'` keeps exactly the programs
with polynomial runs. The contracts say that the allowed answers correspond along both lenses. -/
theorem isPolyRealizableOn_mapLens_iff {q : PFunctor.{u, u}} [DecidableEq q.A]
    {posRep : C.Str q.A} {idxRep : C.Str q.Idx} {allowsQ : ∀ position, q.B position → Prop}
    {e : Lens p q} {e' : Lens q p} (hinv : e' ∘ₗ e = Lens.id p)
    (he : e.IsAdmissible C bd posRep idxRep)
    (he' : e'.IsAdmissible C (bd.withInterface posRep idxRep) bd.pos bd.idx)
    (contract : ∀ position direction, allowsQ (e.toFunA position) direction →
      allows position (e.toFunB position direction))
    (contract' : ∀ position direction, allows (e'.toFunA position) direction →
      allowsQ position (e'.toFunB position direction)) :
    IsPolyRealizableOn C (bd.withInterface posRep idxRep) allowsQ s
        (fun input => (program input).mapLens e) ↔
      IsPolyRealizableOn C bd allows s program := by
  refine ⟨fun h => ?_, fun h => h.wrap he contract⟩
  have hback := h.wrap he' contract'
  simp only [FreeM.mapLens_mapLens, hinv, FreeM.mapLens_id] at hback
  exact hback

/-! ## Inputs and results -/

/-- Translatable input encodings give the same programs with polynomial runs. -/
theorem isPolyRealizableOn_withInput_iff [C.IsPolySize] {inputRep : C.Str α}
    (h : PolyTranslatable bd.input inputRep) :
    IsPolyRealizableOn C (bd.withInput inputRep) allows s program ↔
      IsPolyRealizableOn C bd allows s program :=
  ⟨fun hrun => hrun.precomp h.forward, fun hrun => hrun.precomp h.backward⟩

/-- Translatable result encodings give the same programs with polynomial runs. -/
theorem isPolyRealizableOn_withOut_iff {outRep : C.Str β} (h : PolyTranslatable bd.out outRep) :
    IsPolyRealizableOn C (bd.withOut outRep) allows s program ↔
      IsPolyRealizableOn C bd allows s program := by
  refine ⟨fun hrun => ?_, fun hrun => ?_⟩
  · have hmap := hrun.mapResult h.backward
    simp only [id_map] at hmap
    exact hmap
  · have hmap := hrun.mapResult h.forward
    simp only [id_map] at hmap
    exact hmap

/-! ## Whole boundaries -/

/-- Two boundaries give the same programs with polynomial runs when their input and result
encodings translate and the identity lens is admissible in both directions between their interface
encodings. -/
theorem isPolyRealizableOn_iff_of_polyTranslatable [C.IsPolySize] {bd' : Boundary C p α β}
    (hinput : PolyTranslatable bd.input bd'.input) (hout : PolyTranslatable bd.out bd'.out)
    (hid : (Lens.id p).IsAdmissible C bd bd'.pos bd'.idx)
    (hid' : (Lens.id p).IsAdmissible C (bd.withInterface bd'.pos bd'.idx) bd.pos bd.idx) :
    IsPolyRealizableOn C bd allows s program ↔ IsPolyRealizableOn C bd' allows s program := by
  have hinterface : IsPolyRealizableOn C (bd.withInterface bd'.pos bd'.idx) allows s program ↔
      IsPolyRealizableOn C bd allows s program := by
    have h := isPolyRealizableOn_mapLens_iff (s := s) (program := program) (allows := allows)
      (allowsQ := allows) rfl hid hid' (fun _ _ h => h) (fun _ _ h => h)
    simp only [FreeM.mapLens_id] at h
    exact h
  refine hinterface.symm.trans ?_
  refine (isPolyRealizableOn_withInput_iff (bd := bd.withInterface bd'.pos bd'.idx)
    hinput).symm.trans ?_
  exact (isPolyRealizableOn_withOut_iff
    (bd := (bd.withInterface bd'.pos bd'.idx).withInput bd'.input) hout).symm

/-! ## Translated boundaries -/

/-- A polynomial run for one boundary is one for every componentwise translatable boundary, with
the same machine, state representation, rounds and space. The bounds stay polynomial because they
are bounded in the size of the input, and translating the input encoding changes that size
polynomially (`StepClass.IsPolySize`). -/
@[simps toRealization rounds space]
def PolyRun.translateBoundary [C.IsPolySize] {bd' : Boundary C p α β}
    (h : bd.PolyTranslatable bd') (R : PolyRun C bd allows s) : PolyRun C bd' allows s where
  toRealization := R.toRealization.translateBoundary h
  rounds := R.rounds
  resolves := R.resolves
  rounds_poly := R.rounds_poly.comp h.input.backward
  space := R.space
  space_le := R.space_le
  space_poly := R.space_poly.comp h.input.backward

/-- Componentwise translatable boundaries give the same programs with polynomial runs, with the
same machine in both directions (`PolyRun.translateBoundary`).

Its hypotheses and those of `isPolyRealizableOn_iff_of_polyTranslatable` are incomparable. This
one needs no tag test, since the identity lens is never applied, but asks for translatable
encodings of positions and of answer indices. The lens form relates the interface encodings only
through the identity lens, whose pullback compares the position of an answer with the current
query. -/
theorem isPolyRealizableOn_iff_of_boundary_polyTranslatable [C.IsPolySize]
    {bd' : Boundary C p α β} (h : bd.PolyTranslatable bd') :
    IsPolyRealizableOn C bd allows s program ↔ IsPolyRealizableOn C bd' allows s program :=
  ⟨fun ⟨R, hR⟩ => ⟨R.translateBoundary h, hR⟩, fun ⟨R, hR⟩ => ⟨R.translateBoundary h.symm, hR⟩⟩

/-! ## Refinements of step classes -/

variable {D : StepClass.{u, v₂}} [D.HasProd] [D.HasSum] [D.HasOption] [D.HasSize]

/-- A polynomial run translated along a refinement of step classes that keeps sizes. The machine,
state representation and admissibility proofs are those of `Realization.mapRefines`, and the rounds
are unchanged. The space is the largest size of a reachable state under the translated state
representation (`PolyRun.ofReachableBound`), which `Refines.IsPolySized.size_str_le` bounds
polynomially in the old space. -/
noncomputable def PolyRun.mapRefines (R : PolyRun C bd allows s) (Ref : C.Refines D)
    (hRef : Ref.IsPolySized) : PolyRun D (bd.mapRefines Ref) allows s :=
  PolyRun.ofReachableBound (R.toRealization.mapRefines Ref) R.rounds R.resolves
    (R.rounds_poly.trans (hRef.size_le_size_str bd.input)) <| by
    obtain ⟨c, d, h⟩ := hRef.size_str_le R.state
    refine ⟨fun input => c * (R.space input + 1) ^ d,
      (R.space_poly.mul_succ_pow c d).trans (hRef.size_le_size_str bd.input), ?_⟩
    intro input hinput reached hreach
    exact (h reached).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (R.space_le input hinput reached hreach)) _))

@[simp] theorem PolyRun.mapRefines_toRealization (R : PolyRun C bd allows s) (Ref : C.Refines D)
    (hRef : Ref.IsPolySized) :
    (R.mapRefines Ref hRef).toRealization = R.toRealization.mapRefines Ref := rfl

@[simp] theorem PolyRun.mapRefines_rounds (R : PolyRun C bd allows s) (Ref : C.Refines D)
    (hRef : Ref.IsPolySized) : (R.mapRefines Ref hRef).rounds = R.rounds := rfl

/-- Polynomial realizability transports along a refinement of step classes that keeps sizes,
`PolyRun.mapRefines`. Its counterpart without bounds is `IsRealizableBy.mono`. -/
theorem IsPolyRealizableOn.mapRefines (Ref : C.Refines D) (hRef : Ref.IsPolySized)
    (h : IsPolyRealizableOn C bd allows s program) :
    IsPolyRealizableOn D (bd.mapRefines Ref) allows s program := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.mapRefines Ref hRef, hR⟩

end PFunctor.DynSystem.DynComputation

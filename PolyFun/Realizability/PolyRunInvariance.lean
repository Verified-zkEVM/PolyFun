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

These are the polynomial-run counterparts of `isRealizableBy_iff_of_boundary_polyTranslatable`
in `PolyFun.Realizability.Representation`. That theorem keeps one machine. Here the run is rebuilt
in each direction, so its rounds and space bounds change polynomially.
-/

@[expose] public section

universe u v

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

end PFunctor.DynSystem.DynComputation

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Closure
public import PolyFun.Realizability.Representation

/-!
# Admissible lenses between represented interfaces

An `InterfaceBoundary C p` represents the positions and the answer indices of an interface `p` in
the step class `C`. A lens between two represented interfaces is admissible
(`Lens.IsInterfaceAdmissible`) when its position map and its answer pullback `Lens.pullIdx` are
`C`-morphisms. This is the form of `Lens.IsAdmissible` that does not mention a machine's returned
values. The two agree in a distributive class (`Lens.isAdmissible_iff_isInterfaceAdmissible`).

Admissible lenses compose: `Lens.IsInterfaceAdmissible.comp` uses only products and optional
values, and `Lens.IsAdmissible.comp` also uses sums. The pullback of a composite pulls an
answer back along the outer lens and then along the inner one, and the inner comparison of
positions always succeeds there (`Lens.pullIdx_comp`).

Identities are different. The pullback of `Lens.id p` compares the position of an answer with the
exposed position, and a step class need not admit that comparison. A represented interface whose
identity lens is admissible is *tagged* (`InterfaceBoundary.IsTagged`). Tagged represented
interfaces and admissible lenses form a category over lenses,
`PolyFun.Realizability.Interface.Category`.

A change of encoding that keeps the interface is the identity lens between two represented
interfaces. When the position and index encodings translate into each other
(`StepClass.PolyTranslatable`), tags transfer and the identity lens is admissible in both
directions (`InterfaceBoundary.isInterfaceAdmissible_id_of_polyTranslatable`).

## Main definitions

* `PFunctor.Lens.IsInterfaceAdmissible`: the position map and the answer pullback of a lens are
  `C`-morphisms between two represented interfaces.
* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsTagged`: the identity lens of a
  represented interface is admissible.
* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.mapRefines`: translate a represented
  interface along a refinement of step classes.

## Main statements

* `PFunctor.Lens.IsInterfaceAdmissible.comp` and `PFunctor.Lens.IsAdmissible.comp`: admissible
  lenses compose. Both need only `HasProd`, `HasSum` and `HasOption`.
* `PFunctor.Lens.isAdmissible_iff_isInterfaceAdmissible`: in a distributive class, a lens is
  admissible at a realizability boundary exactly when it is admissible between the represented
  interfaces.
* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsTagged.isAdmissible_id`: a tag supplies
  the hypothesis `(Lens.id p).IsAdmissible` of `Realization.call` and `Realization.loop`.
* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.isInterfaceAdmissible_id_of_polyTranslatable`
  and `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsTagged.of_polyTranslatable`: a
  translatable change of encoding is admissible, and keeps tags.
* `PFunctor.Lens.IsInterfaceAdmissible.mapRefines`: admissibility transports along a refinement of
  step classes.
-/

@[expose] public section

universe u v v₂ uA₁ uB₁ uA₂ uB₂

namespace PFunctor

/-! ## The answer pullback of a readout -/

namespace Lens

/-- The pullback of a machine's readout is the pullback at a position. -/
@[simp] theorem pullHeadIdx_inr {p : PFunctor.{uA₁, uB₁}} {q : PFunctor.{uA₂, uB₂}}
    [DecidableEq q.A] (lens : Lens p q) (β : Type*) (position : p.A) (index : q.Idx) :
    lens.pullHeadIdx β (Sum.inr position, index) = lens.pullIdx (position, index) :=
  rfl

end Lens

namespace DynSystem.DynComputation

variable {C : StepClass.{u, v}} [P : C.HasProd] [O : C.HasOption]
  {p q r : PFunctor.{u, u}}

/-! ## Admissibility between represented interfaces -/

/-- A lens is admissible between two represented interfaces when its position map and its answer
pullback `Lens.pullIdx` are `C`-morphisms.

Unlike `Lens.IsAdmissible`, the source is an `InterfaceBoundary` rather than a whole realizability
boundary, so the predicate does not depend on how a machine represents its returned values. -/
structure _root_.PFunctor.Lens.IsInterfaceAdmissible (C : StepClass.{u, v}) [C.HasProd]
    [C.HasOption] {p q : PFunctor.{u, u}} [DecidableEq q.A] (src : InterfaceBoundary C p)
    (tgt : InterfaceBoundary C q) (lens : Lens p q) : Prop where
  /-- The position map is admissible. -/
  onPos : C.Hom src.pos tgt.pos lens.toFunA
  /-- The answer pullback is admissible. -/
  onPull : C.Hom (StepClass.HasProd.prod src.pos tgt.idx) (StepClass.HasOption.option src.idx)
    lens.pullIdx

/-- Admissible lenses between represented interfaces compose. The composite pullback pulls back
along `l` at the position `l'` exposes, then binds into the pullback along `l'`, keeping the source
position as context (`Lens.pullIdx_comp`). -/
theorem _root_.PFunctor.Lens.IsInterfaceAdmissible.comp [DecidableEq q.A] [DecidableEq r.A]
    {src : InterfaceBoundary C p} {mid : InterfaceBoundary C q} {tgt : InterfaceBoundary C r}
    {l : Lens q r} {l' : Lens p q} (h : l.IsInterfaceAdmissible C mid tgt)
    (h' : l'.IsInterfaceAdmissible C src mid) : (l ∘ₗ l').IsInterfaceAdmissible C src tgt where
  onPos := (C.comp_mem h'.onPos h.onPos :)
  onPull :=
    (C.comp_mem
      (P.pair_mem (C.comp_mem (P.pairRight_mem h'.onPos) h.onPull) (P.fst_mem src.pos tgt.idx))
      (O.obindCtx_mem (C.comp_mem (P.swap_mem mid.idx src.pos) h'.onPull))).congr fun x =>
      (Lens.pullIdx_comp l l' x).symm

variable [S : C.HasSum] {α β : Type u}

/-- A lens admissible at a realizability boundary is admissible between its represented
interfaces: restrict the readout to positions. -/
theorem _root_.PFunctor.Lens.IsAdmissible.isInterfaceAdmissible [DecidableEq q.A]
    {bd : Boundary C p α β} {posRep : C.Str q.A} {idxRep : C.Str q.Idx} {lens : Lens p q}
    (h : lens.IsAdmissible C bd posRep idxRep) :
    lens.IsInterfaceAdmissible C bd.interface ⟨posRep, idxRep⟩ where
  onPos := h.onPos
  onPull := C.comp_mem (P.pairRight_mem (S.inr_mem bd.out bd.pos)) h.onPull

/-- In a distributive class, a lens admissible between represented interfaces is admissible at
every realizability boundary over the source: the pullback of a returned value is the constant
`none`. -/
theorem _root_.PFunctor.Lens.IsInterfaceAdmissible.isAdmissible [C.IsDistributive]
    [DecidableEq q.A] {bd : Boundary C p α β} {tgt : InterfaceBoundary C q} {lens : Lens p q}
    (h : lens.IsInterfaceAdmissible C bd.interface tgt) :
    lens.IsAdmissible C bd tgt.pos tgt.idx where
  onPos := h.onPos
  onPull := (StepClass.IsDistributive.elimCtx_mem (O.none_mem _ bd.idx) h.onPull).congr <| by
    rintro ⟨_ | _, _⟩ <;> rfl

/-- In a distributive class, admissibility at a realizability boundary is admissibility between
the represented interfaces. -/
theorem _root_.PFunctor.Lens.isAdmissible_iff_isInterfaceAdmissible [C.IsDistributive]
    [DecidableEq q.A] {bd : Boundary C p α β} {posRep : C.Str q.A} {idxRep : C.Str q.Idx}
    {lens : Lens p q} :
    lens.IsAdmissible C bd posRep idxRep ↔
      lens.IsInterfaceAdmissible C bd.interface ⟨posRep, idxRep⟩ :=
  ⟨Lens.IsAdmissible.isInterfaceAdmissible, Lens.IsInterfaceAdmissible.isAdmissible⟩

/-- Admissible lenses compose. The second lens is admissible at the boundary that the first one
transports to. -/
theorem _root_.PFunctor.Lens.IsAdmissible.comp [DecidableEq q.A] [DecidableEq r.A]
    {bd : Boundary C p α β} {posQ : C.Str q.A} {idxQ : C.Str q.Idx} {posR : C.Str r.A}
    {idxR : C.Str r.Idx} {l : Lens q r} {l' : Lens p q}
    (h : l.IsAdmissible C (bd.withInterface posQ idxQ) posR idxR)
    (h' : l'.IsAdmissible C bd posQ idxQ) : (l ∘ₗ l').IsAdmissible C bd posR idxR where
  onPos := (C.comp_mem h'.onPos h.onPos :)
  onPull := by
    refine (C.comp_mem
      (P.pair_mem
        (C.comp_mem (P.pairRight_mem (S.map_mem (C.id_mem bd.out) h'.onPos)) h.onPull)
        (P.fst_mem bd.head idxR))
      (O.obindCtx_mem (C.comp_mem (P.swap_mem idxQ bd.head) h'.onPull))).congr ?_
    rintro ⟨_ | position, index⟩
    · rfl
    · exact (Lens.pullIdx_comp l l' (position, index)).symm

/-! ## Tagged represented interfaces -/

namespace InterfaceBoundary

variable [DecidableEq p.A]

/-- A represented interface is tagged when its identity lens is admissible: the class compares the
position of an encoded answer with an encoded position. A step class need not do this, so a tag is
a hypothesis. At `StepClass.multiTapePolyTime` it follows from reading the position of an answer
index in polynomial time. -/
def IsTagged (ib : InterfaceBoundary C p) : Prop :=
  (Lens.id p).IsInterfaceAdmissible C ib ib

/-- A tag supplies the tag test `(Lens.id p).IsAdmissible` that `Realization.call`,
`Realization.loop` and the calls of polynomial runs take. -/
theorem IsTagged.isAdmissible_id [C.IsDistributive] {bd : Boundary C p α β}
    (h : bd.interface.IsTagged) : (Lens.id p).IsAdmissible C bd bd.pos bd.idx :=
  Lens.IsInterfaceAdmissible.isAdmissible h

/-- A boundary whose identity lens is admissible has a tagged interface. -/
theorem isTagged_interface {bd : Boundary C p α β}
    (h : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) : bd.interface.IsTagged :=
  h.isInterfaceAdmissible

variable {src tgt : InterfaceBoundary C p}

omit S in
/-- Re-encoding the positions and the indices along translations keeps the identity lens
admissible, provided the target is tagged. The pullback translates the source position forward,
runs the target's comparison, and translates the answer index back. -/
theorem isInterfaceAdmissible_id_of_polyTranslatable
    (hpos : StepClass.PolyTranslatable src.pos tgt.pos)
    (hidx : StepClass.PolyTranslatable src.idx tgt.idx) (htag : tgt.IsTagged) :
    (Lens.id p).IsInterfaceAdmissible C src tgt where
  onPos := hpos.forward
  onPull := C.comp_mem (C.comp_mem (P.map_id_mem hpos.forward (C.id_mem tgt.idx)) htag.onPull)
    (O.map_id_mem hidx.backward)

omit S in
/-- Tags transfer along translations of the position and index encodings. -/
theorem IsTagged.of_polyTranslatable (htag : src.IsTagged)
    (hpos : StepClass.PolyTranslatable src.pos tgt.pos)
    (hidx : StepClass.PolyTranslatable src.idx tgt.idx) : tgt.IsTagged where
  onPos := C.id_mem tgt.pos
  onPull := C.comp_mem (C.comp_mem (P.map_id_mem hpos.backward hidx.backward) htag.onPull)
    (O.map_id_mem hidx.forward)

end InterfaceBoundary

/-! ## Refinements of the step class -/

variable {D : StepClass.{u, v₂}} [D.HasProd] [D.HasSum] [D.HasOption]

/-- Translate a represented interface along a refinement of step classes. -/
def InterfaceBoundary.mapRefines (Ref : C.Refines D) (ib : InterfaceBoundary C p) :
    InterfaceBoundary D p :=
  ⟨Ref.str ib.pos, Ref.str ib.idx⟩

/-- Translating a boundary along a refinement translates its interface. -/
@[simp] theorem Boundary.interface_mapRefines (Ref : C.Refines D) (bd : Boundary C p α β) :
    (bd.mapRefines Ref).interface = bd.interface.mapRefines Ref :=
  rfl

/-- Admissibility between represented interfaces transports along a refinement of step
classes. -/
theorem _root_.PFunctor.Lens.IsInterfaceAdmissible.mapRefines [DecidableEq q.A]
    (Ref : C.Refines D) {src : InterfaceBoundary C p} {tgt : InterfaceBoundary C q}
    {lens : Lens p q} (h : lens.IsInterfaceAdmissible C src tgt) :
    lens.IsInterfaceAdmissible D (src.mapRefines Ref) (tgt.mapRefines Ref) where
  onPos := Ref.hom h.onPos
  onPull := by
    have hpull := Ref.hom h.onPull
    rwa [Ref.str_prod, Ref.str_option] at hpull

/-- Tags transport along a refinement of step classes. -/
theorem InterfaceBoundary.IsTagged.mapRefines [DecidableEq p.A] (Ref : C.Refines D)
    {ib : InterfaceBoundary C p} (h : ib.IsTagged) : (ib.mapRefines Ref).IsTagged :=
  Lens.IsInterfaceAdmissible.mapRefines Ref h

end DynSystem.DynComputation

end PFunctor

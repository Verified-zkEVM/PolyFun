/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Interface.Category
public import PolyFunTest.Realizability.PolyRunClosure

/-!
# Represented interface checks

On the `polySize` fixture of `PolyFunTest.Realizability.PolyRunClosure`, over the counter interface
and the sum of two copies of it:
- the tag test `htag` and the embedding `hinl` compose by `Lens.IsAdmissible.comp`, and the
  composite relabels the polynomial run of the call (`PolyRun.wrap`);
- the counter interface with the encodings of `bd`, and the sum with its encodings, are represented
  interfaces, and `Lens.inl` is a morphism between them;
- encoding positions and answer indices at twice their size is a translatable change of encoding,
  so it is an isomorphism over the identity lens (`RepresentedInterface.isoOfPolyTranslatable`).
  Composing its inverse with the embedding makes `Lens.inl` admissible from the doubled encoding,
  with no new proof about the embedding.

These checks fail if composition needs structure that `polySize` lacks, if the composite stops
meeting `PolyRun.wrap`, or if a translatable change of encoding stops giving an isomorphism.
-/

@[expose] public section

namespace PFunctor.InterfaceTest

open CategoryTheory DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest

/-! ## Composing admissible lenses -/

/-- The tag test followed by the embedding into the left summand. -/
theorem hinlComp : (Lens.inl ∘ₗ Lens.id counter).IsAdmissible polySize bd posSum idxSum :=
  hinl.comp htag

/-- The call, relabelled along the composite. -/
noncomputable def inlCallRun :
    PolyRun polySize (bd.withInterface posSum idxSum) allowsSum Set.univ :=
  callRun.wrap hinlComp fun _ _ hallows => hallows

/-! ## Represented interfaces -/

/-- The identity lens of the sum is admissible at its encodings. -/
theorem tagSum : InterfaceBoundary.IsTagged (C := polySize) ⟨posSum, idxSum⟩ where
  onPos := polySize.id_mem posSum
  onPull := ⟨1, 1, by
    rintro ⟨exposed, index⟩
    change HasOption.option idxSum ((Lens.id (counter + counter)).pullIdx (exposed, index)) ≤ _
    by_cases h : index.1 = exposed
    · obtain ⟨position, direction⟩ := index
      dsimp only at h
      subst h
      rw [Lens.pullIdx_toFunA (Lens.id (counter + counter)) position direction]
      exact le_one_mul_succ_pow_one (Nat.le_add_left _ _)
    · rw [Lens.pullIdx_of_ne _ _ h]
      exact Nat.zero_le _⟩

/-- The counter interface with the encodings of `bd`. -/
def counterRep : RepresentedInterface polySize :=
  ⟨counter, bd.interface, InterfaceBoundary.isTagged_interface htag⟩

/-- The sum of two counter interfaces with the encodings `posSum` and `idxSum`. -/
def sumRep : RepresentedInterface polySize :=
  ⟨counter + counter, ⟨posSum, idxSum⟩, tagSum⟩

/-- The embedding into the left summand, as a morphism of represented interfaces. -/
def inlHom : counterRep ⟶ sumRep :=
  ⟨Lens.inl, hinl.isInterfaceAdmissible⟩

/-! ## A change of encoding -/

/-- Positions encoded at twice their size. -/
def posDouble : polySize.Str counter.A := fun position => 2 * position

/-- Answer indices encoded at twice their size. -/
def idxDouble : polySize.Str counter.Idx := fun index => 2 * (index.1 + index.2)

/-- Doubling a size is a polynomial bound, and so is halving it. -/
theorem polyTranslatable_double {A : Type} (a : polySize.Str A) :
    PolyTranslatable (C := polySize) a fun x => 2 * a x where
  forward := ⟨2, 1, fun x => by
    change 2 * a x ≤ 2 * (a x + 1) ^ 1
    rw [pow_one]
    omega⟩
  backward := ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change a x ≤ 2 * a x
    omega)⟩

/-- Encoding the counter interface at twice the size, as an isomorphism over the identity lens. -/
def doubleIso : counterRep ≅ ⟨counter, ⟨posDouble, idxDouble⟩,
    counterRep.isTagged.of_polyTranslatable (polyTranslatable_double _)
      (polyTranslatable_double _)⟩ :=
  counterRep.isoOfPolyTranslatable ⟨posDouble, idxDouble⟩ (polyTranslatable_double _)
    (polyTranslatable_double _)

example : (RepresentedInterface.forget polySize).map doubleIso.hom = Lens.id counter := rfl

/-- The embedding is admissible from the doubled encoding: compose it with the change of
encoding. -/
example : (Lens.inl (P := counter) (Q := counter)).IsAdmissible polySize
    ⟨id, id, posDouble, idxDouble⟩ posSum idxSum :=
  Lens.IsInterfaceAdmissible.isAdmissible (tgt := ⟨posSum, idxSum⟩)
    (doubleIso.inv ≫ inlHom).isInterfaceAdmissible

end PFunctor.InterfaceTest

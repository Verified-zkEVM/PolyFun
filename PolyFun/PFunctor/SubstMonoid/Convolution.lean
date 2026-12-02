/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Comonoid
public import PolyFun.PFunctor.InternalHom
public import PolyFun.PFunctor.Lens.Duoidal
public import PolyFun.PFunctor.SubstMonoid

/-!
# Convolution substitution monoids

The internal hom `[C, M]` from a composition comonoid `C` to a substitution monoid `M` carries
a canonical substitution monoid structure. Its unit discards the `C`-input with the counit and
applies the unit of `M`. Its multiplication copies the `C`-input with the comultiplication,
evaluates the two internal-hom positions, and combines their outputs with the multiplication of
`M`. This is the convolution monoid induced by the duoidal interaction between tensor and
polynomial substitution. In the pattern-runs-on-matter action of Libkind and Spivak, it extends
a curried map out of a free substitution monoid.

## Main definitions

* `PFunctor.SubstMonoid.convolutionOneRaw`, `PFunctor.SubstMonoid.convolutionMulRaw`: the
  uncurried unit and multiplication, as lenses out of `_ ⊗ C.carrier`.
* `PFunctor.SubstMonoid.convolution`: the convolution substitution monoid `[C, M]`.

## Main statements

* `PFunctor.SubstMonoid.uncurry_convolution_one`, `PFunctor.SubstMonoid.uncurry_convolution_mul`:
  uncurrying the unit and multiplication of `convolution C M` gives the uncurried operations.

## Implementation notes

The comonoid and the target monoid may use four independent universes. The convolution carrier
has position universe `max cA cB mA mB` and direction universe `max cA mB`, which are exactly
the universes of the internal hom `[C, M]`.

## References

Libkind and Spivak [LS25]; see `REFERENCES.md`.
-/

@[expose] public section

universe cA cB mA mB pA pB qA qB rA rB

namespace PFunctor
namespace SubstMonoid

/-! ## The comonoid action on tensor -/

/-- Unit comparison for the action `p ↦ p ⊗ C`, instantiated at the universe
pair of the convolution carrier. Tensoring with `C` may enlarge the direction
universe from `max cA mB` to `max cA cB mB`. -/
private def actionUnit (C : Comonoid.{cA, cB})
    (_M : SubstMonoid.{mA, mB}) :
    Lens (y.{max cA cB mA mB, max cA mB} ⊗ C.carrier)
      y.{max cA cB mA mB, max cA cB mB} :=
  (fun _ => PUnit.unit) ⇆
    (fun pos _ => (PUnit.unit, C.counit.toFunB pos.2 PUnit.unit))

/-- Binary comparison for the action `p ↦ p ⊗ C`. It copies the
`C`-input and then applies duoidal interchange. -/
private def actionMap (C : Comonoid.{cA, cB})
    (p : PFunctor.{pA, pB}) (q : PFunctor.{qA, qB}) :
    Lens ((p ◃ q) ⊗ C.carrier)
      ((p ⊗ C.carrier) ◃ (q ⊗ C.carrier)) :=
  Lens.duoidalLens p q C.carrier C.carrier ∘ₗ
    (Lens.id (p ◃ q) ⊗ₗ C.comul)

/-- The action comparison is associative. This is exactly the
three-interchange coherence followed by coassociativity of `C`. -/
private theorem action_assoc (C : Comonoid.{cA, cB})
    (p : PFunctor.{pA, pB}) (q : PFunctor.{qA, qB})
    (r : PFunctor.{rA, rB}) :
    Lens.Equiv.compAssoc.toLens ∘ₗ
        (actionMap C p q ◃ₗ Lens.id (r ⊗ C.carrier)) ∘ₗ
        actionMap C (p ◃ q) r =
      (Lens.id (p ⊗ C.carrier) ◃ₗ actionMap C q r) ∘ₗ
        actionMap C p (q ◃ r) ∘ₗ
        (Lens.Equiv.compAssoc.toLens ⊗ₗ Lens.id C.carrier) := by
  change
    (Lens.id (p ⊗ C.carrier) ◃ₗ
        Lens.duoidalLens q r C.carrier C.carrier) ∘ₗ
      Lens.duoidalLens p (q ◃ r) C.carrier
        (C.carrier ◃ C.carrier) ∘ₗ
      (Lens.Equiv.compAssoc.toLens ⊗ₗ
        (Lens.Equiv.compAssoc.toLens ∘ₗ
          (C.comul ◃ₗ Lens.id C.carrier) ∘ₗ C.comul)) =
    (Lens.id (p ⊗ C.carrier) ◃ₗ
        Lens.duoidalLens q r C.carrier C.carrier) ∘ₗ
      Lens.duoidalLens p (q ◃ r) C.carrier
        (C.carrier ◃ C.carrier) ∘ₗ
      (Lens.Equiv.compAssoc.toLens ⊗ₗ
        ((Lens.id C.carrier ◃ₗ C.comul) ∘ₗ C.comul))
  rw [C.comul_assoc]

/-- The unique lens from the post-action composition unit to the universe
instance required by `M.one`. It carries no mathematical data; it only
compares two copies of `y`. -/
private def compositionUnitMap (_C : Comonoid.{cA, cB})
    (_M : SubstMonoid.{mA, mB}) :
    Lens y.{max cA cB mA mB, max cA cB mB}
      y.{max mA mB, mB} :=
  Lens.unitComparison

/-! ## Raw convolution operations -/

/-- The uncurried convolution unit. It discards the comonoid input with the
counit and then applies the unit of `M`. Public declarations cannot depend on
the private universe-normalization helpers above. This body therefore copies
`compositionUnitMap` and `actionUnit`, and the copies must stay definitionally
equal to those helpers. -/
def convolutionOneRaw (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    Lens (y.{max cA cB mA mB, max cA mB} ⊗ C.carrier)
      M.carrier :=
  M.one ∘ₗ
    (show Lens y.{max cA cB mA mB, max cA cB mB}
        y.{max mA mB, mB} from Lens.unitComparison) ∘ₗ
    ((fun _ => PUnit.unit) ⇆
      (fun pos _ => (PUnit.unit, C.counit.toFunB pos.2 PUnit.unit)))

/-- The uncurried convolution multiplication. It copies the `C`-input,
interchanges tensor with substitution, evaluates both internal-hom positions,
and multiplies their `M`-outputs. -/
def convolutionMulRaw (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    Lens (((ihom C.carrier M.carrier) ◃
      (ihom C.carrier M.carrier)) ⊗ C.carrier) M.carrier :=
  M.mul ∘ₗ
    ((Lens.eval C.carrier M.carrier ◃ₗ
      Lens.eval C.carrier M.carrier) ∘ₗ
      Lens.duoidalLens (ihom C.carrier M.carrier)
        (ihom C.carrier M.carrier) C.carrier C.carrier ∘ₗ
      (Lens.id ((ihom C.carrier M.carrier) ◃
        (ihom C.carrier M.carrier)) ⊗ₗ C.comul))

/-! The following two factorization lemmas isolate the unit-universe
comparison and reduce the action unit laws exactly to the counit laws of `C`.
-/

private theorem one_mul_factor (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    ((compositionUnitMap C M ∘ₗ actionUnit C M) ◃ₗ
        Lens.eval C.carrier M.carrier) ∘ₗ
        actionMap C y (ihom C.carrier M.carrier) ∘ₗ
        (Lens.Equiv.yComp.invLens ⊗ₗ Lens.id C.carrier) =
      Lens.Equiv.yComp.invLens ∘ₗ
        Lens.eval C.carrier M.carrier := by
  apply Lens.cancel_toLens Lens.Equiv.yComp
  change
    Lens.eval C.carrier M.carrier ∘ₗ
        (Lens.id (ihom C.carrier M.carrier) ⊗ₗ
          (Lens.Equiv.yComp.toLens ∘ₗ
            (C.counit ◃ₗ Lens.id C.carrier) ∘ₗ C.comul)) =
      Lens.eval C.carrier M.carrier
  rw [C.counit_comul, Lens.tensorMap_id, Lens.comp_id]

private theorem mul_one_factor (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    (Lens.eval C.carrier M.carrier ◃ₗ
        (compositionUnitMap C M ∘ₗ actionUnit C M)) ∘ₗ
        actionMap C (ihom C.carrier M.carrier) y ∘ₗ
        (Lens.Equiv.compY.invLens ⊗ₗ Lens.id C.carrier) =
      Lens.Equiv.compY.invLens ∘ₗ
        Lens.eval C.carrier M.carrier := by
  apply Lens.cancel_toLens Lens.Equiv.compY
  change
    Lens.eval C.carrier M.carrier ∘ₗ
        (Lens.id (ihom C.carrier M.carrier) ⊗ₗ
          (Lens.Equiv.compY.toLens ∘ₗ
            (Lens.id C.carrier ◃ₗ C.counit) ∘ₗ C.comul)) =
      Lens.eval C.carrier M.carrier
  rw [C.comul_counit, Lens.tensorMap_id, Lens.comp_id]

private theorem convolution_mul_assoc_raw (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    convolutionMulRaw C M ∘ₗ
        ((Lens.curry (convolutionMulRaw C M) ◃ₗ
          Lens.id (ihom C.carrier M.carrier)) ⊗ₗ Lens.id C.carrier) =
      convolutionMulRaw C M ∘ₗ
        (((Lens.id (ihom C.carrier M.carrier) ◃ₗ
            Lens.curry (convolutionMulRaw C M)) ∘ₗ
          Lens.Equiv.compAssoc.toLens) ⊗ₗ Lens.id C.carrier) := by
  calc
    _ = M.mul ∘ₗ (M.mul ◃ₗ Lens.id M.carrier) ∘ₗ
        ((Lens.eval C.carrier M.carrier ◃ₗ
            Lens.eval C.carrier M.carrier) ◃ₗ
          Lens.eval C.carrier M.carrier) ∘ₗ
        (actionMap C (ihom C.carrier M.carrier)
            (ihom C.carrier M.carrier) ◃ₗ
          Lens.id (ihom C.carrier M.carrier ⊗ C.carrier)) ∘ₗ
        actionMap C
          (ihom C.carrier M.carrier ◃ ihom C.carrier M.carrier)
          (ihom C.carrier M.carrier) := rfl
    _ = (M.mul ∘ₗ (Lens.id M.carrier ◃ₗ M.mul) ∘ₗ
          Lens.Equiv.compAssoc.toLens) ∘ₗ
        ((Lens.eval C.carrier M.carrier ◃ₗ
            Lens.eval C.carrier M.carrier) ◃ₗ
          Lens.eval C.carrier M.carrier) ∘ₗ
        (actionMap C (ihom C.carrier M.carrier)
            (ihom C.carrier M.carrier) ◃ₗ
          Lens.id (ihom C.carrier M.carrier ⊗ C.carrier)) ∘ₗ
        actionMap C
          (ihom C.carrier M.carrier ◃ ihom C.carrier M.carrier)
          (ihom C.carrier M.carrier) :=
      congrArg
        (fun l => l ∘ₗ
          ((Lens.eval C.carrier M.carrier ◃ₗ
              Lens.eval C.carrier M.carrier) ◃ₗ
            Lens.eval C.carrier M.carrier) ∘ₗ
          (actionMap C (ihom C.carrier M.carrier)
              (ihom C.carrier M.carrier) ◃ₗ
            Lens.id (ihom C.carrier M.carrier ⊗ C.carrier)) ∘ₗ
          actionMap C
            (ihom C.carrier M.carrier ◃ ihom C.carrier M.carrier)
            (ihom C.carrier M.carrier)) M.mul_assoc
    _ = M.mul ∘ₗ (Lens.id M.carrier ◃ₗ M.mul) ∘ₗ
        (Lens.eval C.carrier M.carrier ◃ₗ
          (Lens.eval C.carrier M.carrier ◃ₗ
            Lens.eval C.carrier M.carrier)) ∘ₗ
        (Lens.Equiv.compAssoc.toLens ∘ₗ
          (actionMap C (ihom C.carrier M.carrier)
              (ihom C.carrier M.carrier) ◃ₗ
            Lens.id (ihom C.carrier M.carrier ⊗ C.carrier)) ∘ₗ
          actionMap C
            (ihom C.carrier M.carrier ◃ ihom C.carrier M.carrier)
            (ihom C.carrier M.carrier)) := rfl
    _ = M.mul ∘ₗ (Lens.id M.carrier ◃ₗ M.mul) ∘ₗ
        (Lens.eval C.carrier M.carrier ◃ₗ
          (Lens.eval C.carrier M.carrier ◃ₗ
            Lens.eval C.carrier M.carrier)) ∘ₗ
        ((Lens.id (ihom C.carrier M.carrier ⊗ C.carrier) ◃ₗ
            actionMap C (ihom C.carrier M.carrier)
              (ihom C.carrier M.carrier)) ∘ₗ
          actionMap C (ihom C.carrier M.carrier)
            (ihom C.carrier M.carrier ◃ ihom C.carrier M.carrier) ∘ₗ
          (Lens.Equiv.compAssoc.toLens ⊗ₗ Lens.id C.carrier)) := by
      rw [action_assoc]
    _ = _ := rfl

/-! ## The convolution monoid -/

/-- The convolution substitution monoid `[C, M]`. Its carrier is the internal hom
`ihom C.carrier M.carrier`, and its unit and multiplication are the curried forms of
`convolutionOneRaw C M` and `convolutionMulRaw C M`. -/
def convolution (C : Comonoid.{cA, cB}) (M : SubstMonoid.{mA, mB}) :
    SubstMonoid.{max cA cB mA mB, max cA mB} where
  carrier := ihom C.carrier M.carrier
  one := Lens.curry (convolutionOneRaw C M)
  mul := Lens.curry (convolutionMulRaw C M)
  one_mul := by
    apply Lens.curryEquiv.symm.injective
    change
      convolutionMulRaw C M ∘ₗ
          (((Lens.curry (convolutionOneRaw C M) ◃ₗ
              Lens.id (ihom C.carrier M.carrier)) ∘ₗ
            Lens.Equiv.yComp.invLens) ⊗ₗ Lens.id C.carrier) =
        Lens.eval C.carrier M.carrier
    calc
      _ = M.mul ∘ₗ (M.one ◃ₗ Lens.id M.carrier) ∘ₗ
          (((compositionUnitMap C M ∘ₗ actionUnit C M) ◃ₗ
              Lens.eval C.carrier M.carrier) ∘ₗ
            actionMap C y (ihom C.carrier M.carrier) ∘ₗ
            (Lens.Equiv.yComp.invLens ⊗ₗ Lens.id C.carrier)) := rfl
      _ = M.mul ∘ₗ (M.one ◃ₗ Lens.id M.carrier) ∘ₗ
          Lens.Equiv.yComp.invLens ∘ₗ
          Lens.eval C.carrier M.carrier := by
        rw [one_mul_factor]
        rfl
      _ = Lens.eval C.carrier M.carrier := by
        simpa only [Lens.id_comp] using congrArg
          (fun l => l ∘ₗ Lens.eval C.carrier M.carrier) M.one_mul
  mul_one := by
    apply Lens.curryEquiv.symm.injective
    change
      convolutionMulRaw C M ∘ₗ
          (((Lens.id (ihom C.carrier M.carrier) ◃ₗ
              Lens.curry (convolutionOneRaw C M)) ∘ₗ
            Lens.Equiv.compY.invLens) ⊗ₗ Lens.id C.carrier) =
        Lens.eval C.carrier M.carrier
    calc
      _ = M.mul ∘ₗ (Lens.id M.carrier ◃ₗ M.one) ∘ₗ
          ((Lens.eval C.carrier M.carrier ◃ₗ
              (compositionUnitMap C M ∘ₗ actionUnit C M)) ∘ₗ
            actionMap C (ihom C.carrier M.carrier) y ∘ₗ
            (Lens.Equiv.compY.invLens ⊗ₗ Lens.id C.carrier)) := rfl
      _ = M.mul ∘ₗ (Lens.id M.carrier ◃ₗ M.one) ∘ₗ
          Lens.Equiv.compY.invLens ∘ₗ
          Lens.eval C.carrier M.carrier := by
        rw [mul_one_factor]
        rfl
      _ = Lens.eval C.carrier M.carrier := by
        simpa only [Lens.id_comp] using congrArg
          (fun l => l ∘ₗ Lens.eval C.carrier M.carrier) M.mul_one
  mul_assoc := by
    apply Lens.curryEquiv.symm.injective
    change
      convolutionMulRaw C M ∘ₗ
          ((Lens.curry (convolutionMulRaw C M) ◃ₗ
            Lens.id (ihom C.carrier M.carrier)) ⊗ₗ Lens.id C.carrier) =
        convolutionMulRaw C M ∘ₗ
          (((Lens.id (ihom C.carrier M.carrier) ◃ₗ
              Lens.curry (convolutionMulRaw C M)) ∘ₗ
            Lens.Equiv.compAssoc.toLens) ⊗ₗ Lens.id C.carrier)
    exact convolution_mul_assoc_raw C M

@[simp]
theorem convolution_carrier (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    (convolution C M).carrier = ihom C.carrier M.carrier :=
  rfl

/-- Uncurrying the convolution unit recovers its counit-then-unit semantic
map. -/
theorem uncurry_convolution_one (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    Lens.uncurry (convolution C M).one = convolutionOneRaw C M :=
  rfl

/-- Uncurrying the convolution multiplication recovers its
copy-interchange-evaluate-multiply semantic map. -/
theorem uncurry_convolution_mul (C : Comonoid.{cA, cB})
    (M : SubstMonoid.{mA, mB}) :
    Lens.uncurry (convolution C M).mul = convolutionMulRaw C M :=
  rfl

end SubstMonoid
end PFunctor

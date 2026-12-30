/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.PFunctor.Category.Coclosure

/-!
# The left coclosure as a left adjoint

Regression checks for `CompCat.coclosureAdjunction`: its hom-set bijection is
`Lens.fromCoclosureEquiv`, the `IsRightAdjoint` instance reaches Mathlib's limit preservation, and
the other side `q ◃ −` is not a right adjoint.
-/

@[expose] public section

namespace PolyFunTest.PFunctor.Category.Coclosure

open CategoryTheory Limits MonoidalCategory _root_.PFunctor

universe u w w'

/-- `1` is terminal in `CompCat`. -/
def isTerminalOne : IsTerminal (CompCat.of.{u, u} 1) :=
  IsTerminal.ofUnique (h := fun _ => Lens.uniqueToOne) _

/-! ## The adjunction and limit preservation

The hom-set bijection of the adjunction is `Lens.fromCoclosureEquiv` by `rfl`. Through the
`IsRightAdjoint` instance, instance search finds that `− ◃ q` preserves limits (Niu–Spivak, Prop
6.68 (p. 207)) for index categories of every size, in particular the terminal object. These fail
when `coclosureAdjunction` is rebuilt with a hom-set bijection other than `fromCoclosureEquiv`, or
when the instance `instIsRightAdjointTensorRight` is removed or stated for another functor. -/

example (q p r : CompCat.{u, u}) :
    (CompCat.coclosureAdjunction q).homEquiv p r = Lens.fromCoclosureEquiv := rfl

noncomputable example (q : CompCat.{u, u}) : PreservesLimitsOfSize.{w, w'} (tensorRight q) :=
  inferInstance

/-- `1 ◃ q` is terminal: `− ◃ q` preserves the terminal object. -/
noncomputable example (q : CompCat.{u, u}) : IsTerminal (CompCat.of.{u, u} (1 ◃ q.toPFunctor)) :=
  isTerminalOne.isTerminalObj (tensorRight q) _

/-! ## The other side

`◃` does not distribute over products on the right (Niu–Spivak, Exercise 6.56 (p. 204)). In the
nullary case `q ◃ 1` has the positions of `q`. With two positions in `q`, `q ◃ 1` is not
terminal, so `q ◃ −` does not preserve the terminal object and is not a right adjoint. This
fails when the tensor product of `CompCat` changes so that `q ◃ 1` has one position, for example
with its arguments swapped. -/

/-- The lens `1 ⇆ C Bool ◃ 1` that picks the position `b`. -/
def pick (b : Bool) :
    CompCat.of.{0, 0} 1 ⟶ CompCat.of.{0, 0} (C Bool) ⊗ CompCat.of.{0, 0} 1 :=
  (fun _ => ⟨b, PEmpty.elim⟩) ⇆ fun _ d => PEmpty.elim d.1

example : ¬ (tensorLeft (CompCat.of.{0, 0} (C Bool))).IsRightAdjoint := fun _ =>
  absurd
    (congrArg (fun l : Lens (1 : PFunctor.{0, 0}) (C.{0, 0} Bool ◃ 1) => (l.toFunA PUnit.unit).1)
      ((isTerminalOne.isTerminalObj (tensorLeft (CompCat.of.{0, 0} (C Bool))) _).hom_ext
        (pick true) (pick false)))
    (by decide)

end PolyFunTest.PFunctor.Category.Coclosure

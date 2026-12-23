/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import PolyFun.IPFunctor.Nested

/-!
# Nested inductive types: rose trees and iterated nesting

Lists and options as one-container families, rose trees `node : List T → T` as a nested
signature, and the iterated nesting `node : List (Option T) → T` as a nested signature over the
composite family. The checks exercise the equivalences with the W-type of the composite
polynomial and with the mutual translation.
-/

@[expose] public noncomputable section

namespace PolyFunTest.Nested

/-- Lists: shape `false` is `nil`, shape `true` is `cons` with one element and one tail. -/
def listFam : ContainerFamily PUnit.{1} where
  A _ := Bool
  E _ c := cond c PUnit PEmpty
  F _ c := cond c PUnit PEmpty
  next _ _ _ := PUnit.unit

/-- Options: shape `true` is `some` with one element. -/
def optFam : ContainerFamily PUnit.{1} where
  A _ := Bool
  E _ c := cond c PUnit PEmpty
  F _ _ := PEmpty
  next _ _ b := b.elim

/-- Rose trees, nested in lists. -/
def roseSig : NestSig PUnit.{1} where
  R := listFam
  A := PUnit
  D _ := PEmpty
  N _ := PUnit
  nest _ _ := PUnit.unit

/-- The empty list of rose trees. -/
def nilT : listFam.Tree roseSig.T PUnit.unit :=
  .mk PUnit.unit false (fun x => PEmpty.elim x) fun x => PEmpty.elim x

/-- The rose tree with no children. -/
def leaf : roseSig.T := .node PUnit.unit (fun x => PEmpty.elim x) fun _ => nilT

example : roseSig.equivMutual.symm (roseSig.equivMutual leaf) = leaf :=
  roseSig.equivMutual.left_inv leaf

example : roseSig.equivW.symm (roseSig.equivW leaf) = leaf :=
  roseSig.equivW.left_inv leaf

example : roseSig.compPFunctor.W ≃ roseSig.mutualPoly.W none := roseSig.compEquivMutual

/-- Trees nested in lists of options: `node : List (Option T) → T`. -/
def listOptSig : NestSig (PUnit.{1} ⊕ PUnit.{1}) where
  R := listFam.comp optFam PUnit.unit
  A := PUnit
  D _ := PEmpty
  N _ := PUnit
  nest _ _ := Sum.inl PUnit.unit

example :
    listOptSig.R.Tree listOptSig.T (Sum.inl PUnit.unit) ≃
      listFam.Tree (optFam.Tree listOptSig.T PUnit.unit) PUnit.unit :=
  ContainerFamily.compTreeEquiv listFam optFam PUnit.unit _ PUnit.unit

example : listOptSig.T ≃ listOptSig.mutualPoly.W none := listOptSig.equivMutual

end PolyFunTest.Nested

end

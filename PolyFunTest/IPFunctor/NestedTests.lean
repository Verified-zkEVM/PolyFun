/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import PolyFun.IPFunctor.Nested

/-!
# Nested inductive types: rose trees, iterated nesting and boundary cases

Lists and options as one-container families, rose trees `node : List T → T` as a nested signature,
and the iterated nesting `node : List (Option T) → T` over the composite family.

`roseEquiv` identifies the encoded rose trees with a nested inductive type declared in Lean, from
the injectivity of its constructors and its induction principle. The boundary cases are a signature
without a base case, whose type is empty, and an algebra that is not good.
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

/-- Rose trees as a nested inductive type of Lean. -/
inductive Rose : Type
  /-- A node with its list of children. -/
  | node : List Rose → Rose

/-- The sorts of the mutual translation of `Rose`: rose trees, and lists of rose trees. -/
def RoseSort : Option PUnit.{1} → Type
  | none => Rose
  | some _ => List Rose

/-- The constructors of `Rose` and of `List Rose`, as an algebra of the mutual translation. -/
def roseMk : ∀ {s : Option PUnit.{1}} (a : roseSig.mutualPoly.A s),
    ((b : roseSig.mutualPoly.B s a) → RoseSort (roseSig.mutualPoly.src s a b)) → RoseSort s
  | none, _, f => Rose.node (f (Sum.inr PUnit.unit))
  | some _, false, _ => ([] : List Rose)
  | some _, true, f => (f (Sum.inl PUnit.unit) :: f (Sum.inr PUnit.unit) : List Rose)

theorem roseMk_isGood : IPFunctor.W.IsGood roseMk where
  inj := by
    rintro (_ | _) a a' f f' h
    · refine ⟨rfl, heq_of_eq (funext fun b => ?_)⟩
      rcases b with b | _
      · exact b.elim
      · exact Rose.node.inj h
    · rcases a with _ | _ <;> rcases a' with _ | _
      · exact ⟨rfl, heq_of_eq (funext fun b => by rcases b with b | b <;> exact b.elim)⟩
      · exact absurd h (List.cons_ne_nil _ _).symm
      · exact absurd h (List.cons_ne_nil _ _)
      · refine ⟨rfl, heq_of_eq (funext fun b => ?_)⟩
        rcases b with _ | _
        · exact (List.cons.inj h).1
        · exact (List.cons.inj h).2
  ind C h := by
    have hnil : C (some PUnit.unit) ([] : List Rose) :=
      h (some PUnit.unit) false (fun b => by rcases b with b | b <;> exact b.elim)
        fun b => by rcases b with b | b <;> exact b.elim
    have hcons (r : Rose) (l : List Rose) (hr : C none r) (hl : C (some PUnit.unit) l) :
        C (some PUnit.unit) (r :: l : List Rose) :=
      h (some PUnit.unit) true
        (fun | Sum.inl _ => r | Sum.inr _ => l) fun | Sum.inl _ => hr | Sum.inr _ => hl
    have hnode (l : List Rose) (hl : C (some PUnit.unit) l) : C none (Rose.node l) :=
      h none PUnit.unit (fun | Sum.inl b => b.elim | Sum.inr _ => l)
        fun | Sum.inl b => b.elim | Sum.inr _ => hl
    rintro (_ | _) x
    · exact Rose.rec (motive_1 := C none) (motive_2 := C (some PUnit.unit)) hnode hnil hcons x
    · exact Rose.rec_1 (motive_1 := C none) (motive_2 := C (some PUnit.unit)) hnode hnil hcons x

/-- The rose trees declared in Lean are the type of the nested signature `roseSig`. -/
def roseEquiv : Rose ≃ roseSig.T := NestSig.equivOfGood roseMk_isGood

/-- Without a base case the nested type is empty: `node : List T → T → T`. -/
def loopSig : NestSig PUnit.{1} := { roseSig with D := fun _ => PUnit }

example : IsEmpty loopSig.T :=
  ⟨NestSig.T.rec (motive_2 := fun _ _ => True) (fun _ _ _ ih _ => ih PUnit.unit)
    fun _ _ _ _ _ _ => trivial⟩

/-- The one-point algebra has the induction principle, but its constructor map is not injective. -/
example : ¬ IPFunctor.W.IsGood (P := roseSig.mutualPoly) (X := fun _ => PUnit.{1})
    (fun _ _ => PUnit.unit) := fun h =>
  Bool.false_ne_true (h.inj (i := some PUnit.unit) (a := false) (a' := true)
    (f := fun _ => PUnit.unit) (f' := fun _ => PUnit.unit) rfl).1

example : IPFunctor.W.IsGood (P := roseSig.mutualPoly) IPFunctor.W.mk := IPFunctor.W.isGood_mk

end PolyFunTest.Nested

end

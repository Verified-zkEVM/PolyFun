/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Cslib.Foundations.Data.PFunctor.Basic
public import Mathlib.Data.PFunctor.Multivariate.Basic
public import Mathlib.Util.Notation3
public import PolyFun.PFunctor.Obj

/-!
# Polynomial operations, lenses, and charts

This module extends Mathlib's `PFunctor` and cslib's polynomial constructions with the universe
polynomial, indexed sums and products, tensor, composition powers, lifts and exponentials,
together with lenses and charts. A lens maps positions forward and directions
backward; a chart maps both forward. The `Lens`, `Chart`, and `Equiv` subtrees supply their laws,
and `Category` packages the corresponding categories.

cslib's `Cslib.Foundations.Data.PFunctor.Basic` supplies the monomial `A y^ B` and its special
cases `C`, `linear`, `selfMonomial`, `purePower` (`y^ B`) and `y` as reducible abbreviations, the
constants `0` and `1`, the sum `P + Q` through `PFunctor.add`, the product `P * Q` through
`PFunctor.prod`, and the extensionality lemma `PFunctor.ext`. This module adds the head and child
equations of the abbreviations, the direction equations `add_B_inl` and `add_B_inr` of `P + Q`,
and the position instances `IsEmpty (A 0)` and `Unique (A 1)` at every child universe. Positions
of `P + Q` and of `PFunctor.sigma F` have decidable equality when the positions of the summands, and
the index type of `F`, do (`PFunctor.instDecidableEqAddA`, `PFunctor.sigma.instDecidableEqA`).

## Main definitions

* `PFunctor.univ`: the universe polynomial, whose positions are types and whose directions at a
  type are its elements.
* `PFunctor.sigma`, `PFunctor.pi`: the sum and the product of an indexed family of polynomial
  functors.
* `PFunctor.tensor`: the tensor product `P ⊗ Q`, which pairs positions and pairs directions.
* `PFunctor.compNth`: the composition power `P ◃^ n`.
* `PFunctor.ulift`: a polynomial functor lifted to larger universes.
* `PFunctor.exp`: the cartesian exponential `P ^ Q`.
* `PFunctor.Fintype`, `PFunctor.Inhabited`, `PFunctor.DecidableEq`: every direction type is
  finite, every direction type is inhabited, and positions and directions have decidable
  equality.
* `PFunctor.Equiv`: an equivalence `P ≃ₚ Q` of positions with an equivalence of directions at
  each position, with `PFunctor.Equiv.refl`, `PFunctor.Equiv.symm` and `PFunctor.Equiv.trans`, and
  the equivalence `PFunctor.Equiv.idxEquiv` of answer indices.
* `PFunctor.Lens`: a map of polynomial functors that sends positions forward and directions
  backward, written `toFunA ⇆ toFunB`.
* `PFunctor.Chart`: a map of polynomial functors that sends positions and directions forward,
  written `toFunA ⇉ toFunB`.
-/

@[expose] public section

universe u v uA uB uA₁ uB₁ uA₂ uB₂ uA₃ uB₃ uA₄ uB₄ uA₅ uB₅ uA₆ uB₆ vA vB

namespace PFunctor

section Basic

instance : IsEmpty (A 0) := inferInstanceAs (IsEmpty PEmpty)
instance instUniqueAOfNatOne : Unique (A 1) := inferInstanceAs (Unique PUnit)

/-- The **universe polynomial functor** `Σ (T : Type u), y^ T`: positions are types,
and the directions at a position `T` are its elements. Its extension `univ.Obj S` is
`Σ (T : Type u), T → S`, so a dynamical system over `univ` is a transition system that
exposes at each state the type of its currently enabled events; see `PFunctor.DynSystem`.

Reducible so that a direction type `univ.B T` unfolds to `T` during elaboration and
instance search, keeping transitions over `univ` as ergonomic as bare functions. -/
@[reducible]
def univ : PFunctor.{u + 1, u} :=
  ⟨Type u, fun T => T⟩

section Coprod

/- The head and child equations of cslib's abbreviations are not simp lemmas: simp's projection
step already reduces these projections of a structure literal. They remain available to `rw` and
`simp only`. -/

lemma C_A (A : Type u) : (C A).A = A := rfl
lemma C_B (A : Type u) (a : (C A).A) : (C A).B a = PEmpty := rfl

lemma y_A : y.A = PUnit := rfl
lemma y_B (a : y.A) : y.B a = PUnit := rfl

lemma linear_A (A : Type u) : (linear A).A = A := rfl
lemma linear_B (A : Type u) (a : (linear A).A) : (linear A).B a = PUnit := rfl

lemma selfMonomial_A (S : Type u) : (selfMonomial S).A = S := rfl
lemma selfMonomial_B (S : Type u) (a : (selfMonomial S).A) : (selfMonomial S).B a = S := rfl

lemma purePower_A (B : Type u) : (purePower B).A = PUnit := rfl
lemma purePower_B (B : Type u) (a : (purePower B).A) : (purePower B).B a = B := rfl

@[simp] lemma univ_A : univ.{u}.A = Type u := rfl
lemma univ_B (T : Type u) : univ.{u}.B T = T := rfl

section Sum

/- The sum of two polynomial functors is cslib's `P + Q` (`PFunctor.add`, with simp lemmas
`hAdd_A` and `hAdd_B`); both summands share the direction universe. The equations `add_B_inl`
and `add_B_inr` are not simp lemmas, since `hAdd_B` and iota reduction already compute them. -/

/-- The directions of `P + Q` at a left position are those of `P`. -/
lemma add_B_inl (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) (a : P.A) :
    (P + Q).B (.inl a) = P.B a := rfl

/-- The directions of `P + Q` at a right position are those of `Q`. -/
lemma add_B_inr (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) (a : Q.A) :
    (P + Q).B (.inr a) = Q.B a := rfl

lemma add_def (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) :
    P + Q = ⟨P.A ⊕ Q.A, @Sum.rec P.A Q.A (fun _ => Type uB) P.B Q.B⟩ := rfl

/-- Positions of a sum have decidable equality when the positions of both summands do. Instance
search does not see through `P + Q` to the sum type. -/
instance instDecidableEqAddA {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}} [DecidableEq P.A]
    [DecidableEq Q.A] : DecidableEq (P + Q).A :=
  inferInstanceAs (DecidableEq (P.A ⊕ Q.A))

/-- The generalized sum (sigma type) of an indexed family of polynomial functors. -/
def sigma {I : Type v} (F : I → PFunctor.{uA, uB}) : PFunctor.{max uA v, uB} :=
  ⟨Σ i, (F i).A, fun ⟨i, a⟩ => (F i).B a⟩

namespace sigma

variable {I : Type v} {F : I → PFunctor.{uA, uB}}

/-- A position of `sigma F`: a family index together with a position of that member.

Use this constructor rather than the anonymous constructor `⟨i, a⟩`, whose type is the
underlying sigma type only after `sigma` unfolds; `sigma.mk i a` has type `(sigma F).A` at
every transparency, so statements about indexed-sum positions elaborate in ordinary-import
consumers and under `linter.tacticCheckInstances`. Apply the projections as `sigma.fst x`
and `sigma.snd x`: generalized field notation on a position resolves to `Sigma.fst` and
`Sigma.snd`, because the position type unfolds to a sigma type. -/
@[implicit_reducible, match_pattern]
def mk (i : I) (a : (F i).A) : (sigma F).A := ⟨i, a⟩

/-- The family index of a position of `sigma F`. -/
@[implicit_reducible] def fst (x : (sigma F).A) : I := x.1

/-- The member position of a position of `sigma F`. -/
@[implicit_reducible] def snd (x : (sigma F).A) : (F (fst x)).A := x.2

/-- To prove a statement about every position of `sigma F`, prove it for `sigma.mk i a`. -/
@[implicit_reducible, elab_as_elim]
def rec {motive : (sigma F).A → Sort*} (mk : ∀ i a, motive (sigma.mk i a)) : ∀ x, motive x :=
  fun x => mk x.1 x.2

@[simp] theorem rec_mk {motive : (sigma F).A → Sort*} {mk : ∀ i a, motive (sigma.mk i a)}
    (i : I) (a : (F i).A) : sigma.rec mk (sigma.mk i a) = mk i a := rfl

@[simp] theorem fst_mk (i : I) (a : (F i).A) : fst (mk (F := F) i a) = i := rfl

@[simp] theorem snd_mk (i : I) (a : (F i).A) : snd (mk (F := F) i a) = a := rfl

@[simp] theorem eta (x : (sigma F).A) : mk (fst x) (snd x) = x := rfl

/-- The directions at `sigma.mk i a` are the directions of the member `F i` at `a`. -/
@[simp] theorem B_mk (i : I) (a : (F i).A) : (sigma F).B (mk i a) = (F i).B a := rfl

/-- The directions at a position are the member's directions at its component. -/
theorem B_eq (x : (sigma F).A) : (sigma F).B x = (F (fst x)).B (snd x) := rfl

@[ext] theorem ext {x y : (sigma F).A} (h₁ : fst x = fst y) (h₂ : HEq (snd x) (snd y)) :
    x = y :=
  Sigma.ext h₁ h₂

theorem mk.inj_iff {i j : I} {a : (F i).A} {b : (F j).A} :
    mk (F := F) i a = mk j b ↔ i = j ∧ HEq a b :=
  Sigma.mk.inj_iff

theorem mk.inj {i j : I} {a : (F i).A} {b : (F j).A} (h : mk (F := F) i a = mk j b) :
    i = j ∧ HEq a b :=
  mk.inj_iff.mp h

/-- Positions of an indexed sum have decidable equality when the index type and the positions of
every member do. Instance search does not see through `sigma` to the underlying sigma type. -/
instance instDecidableEqA [DecidableEq I] [∀ i, DecidableEq (F i).A] :
    DecidableEq (sigma F).A :=
  inferInstanceAs (DecidableEq (Σ i, (F i).A))

end sigma

/-- `Σₚ i, F i` is the indexed sum `PFunctor.sigma F` of a family of polynomial functors. -/
scoped notation3 "Σₚ "(...)", "F:60:(scoped f => PFunctor.sigma f) => F

end Sum

section Prod

/-- The generalized product (pi type) of an indexed family of polynomial functors. -/
def pi {I : Type v} (F : I → PFunctor.{uA, uB}) : PFunctor.{max uA v, max uB v} :=
  ⟨(i : I) → (F i).A, fun f => Σ i, (F i).B (f i)⟩

/-- `Πₚ i, F i` is the indexed product `PFunctor.pi F` of a family of polynomial functors. -/
scoped notation3 "Πₚ "(...)", "F:60:(scoped f => PFunctor.pi f) => F

end Prod

section Tensor

/-- The tensor (also called parallel or Dirichlet) product of two polynomial functors `P` and `Q`.

Defined as the product of the head types and the product of the child types. -/
def tensor (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    PFunctor.{max uA₁ uA₂, max uB₁ uB₂} :=
  ⟨P.A × Q.A, fun ab => P.B ab.1 × Q.B ab.2⟩

/-- Infix notation for tensor product `P ⊗ Q` -/
scoped[PFunctor] infixl:70 " ⊗ " => tensor

/-- The unit for the tensor product, the variable `y` -/
alias tensorUnit := y

end Tensor

section Comp

/-- Infix notation for `PFunctor.comp P Q` -/
scoped[PFunctor] infixl:80 " ◃ " => PFunctor.comp

/-- The unit for composition, the variable `y` -/
alias compUnit := y

/-- The composition power `P ◃^ n`, the `n`-fold composite `P ◃ P ◃ ... ◃ P`. -/
@[simp]
def compNth (P : PFunctor.{uA, uB}) : Nat → PFunctor.{max uA uB, uB}
  | 0 => y
  | Nat.succ n => P ◃ compNth P n

@[inherit_doc] scoped[PFunctor] infixl:85 " ◃^ " => compNth

end Comp

section ULift

/-- Lift a polynomial functor `P` to a pair of larger universes. -/
protected def ulift (P : PFunctor.{uA, uB}) : PFunctor.{max uA vA, max uB vB} :=
  ⟨ULift P.A, fun a => ULift (P.B (ULift.down a))⟩

end ULift

/-- The cartesian exponential `P ^ Q`, the product over the positions `a` of `Q` of
`P ◃ (y + C (Q.B a))`. When `R`, `Q` and `P` share a universe pair, lenses `R * Q ⇆ P`
correspond to lenses `R ⇆ P ^ Q`
(`PFunctor.CartesianClosed.curryEquiv`, in `PolyFun/PFunctor/CartesianClosed.lean`). It is not
the internal hom of the tensor product `⊗`, which is `PFunctor.ihom`. -/
def exp (P Q : PFunctor.{uA, uB}) : PFunctor.{max uA uB, max uA uB} :=
  pi (fun a => P ◃ (y + C (Q.B a)))

instance instHPowPFunctor :
    HPow PFunctor.{uA, uB} PFunctor.{uA, uB} PFunctor.{max uA uB, max uA uB} where
  hPow := exp

section Fintype

/-- A polynomial functor is finitely branching if each of its branches is a finite type. -/
protected class Fintype (P : PFunctor.{uA, uB}) where
  /-- The direction type over each position `a` is a finite type. -/
  fintypeB : ∀ a, Fintype (P.B a)

instance {P : PFunctor.{uA, uB}} [inst : P.Fintype] : PFunctor.Fintype (PFunctor.ulift P) where
  fintypeB := fun a => by
    unfold PFunctor.ulift
    have : Fintype (P.B (ULift.down a)) := inst.fintypeB (ULift.down a)
    infer_instance

@[simp]
instance {P : PFunctor.{uA, uB}} [inst : P.Fintype] : ∀ a, Fintype (P.B a) :=
  fun a => inst.fintypeB a

instance : PFunctor.Fintype 0 where
  fintypeB _ := Fintype.instPEmpty

instance : PFunctor.Fintype 1 where
  fintypeB _ := Fintype.instPEmpty

end Fintype

section Inhabited

/-- A polynomial functor is pointwise inhabited if each of its branches is an inhabited type. -/
protected class Inhabited (P : PFunctor.{uA, uB}) where
  /-- The direction type over each position `a` is inhabited. -/
  inhabitedB : ∀ a, Inhabited (P.B a)

instance {P : PFunctor.{uA, uB}} [inst : P.Inhabited] :
    PFunctor.Inhabited (PFunctor.ulift P) where
  inhabitedB := fun a => by
    unfold PFunctor.ulift
    have : Inhabited (P.B (ULift.down a)) := inst.inhabitedB (ULift.down a)
    infer_instance

@[simp]
instance {P : PFunctor.{uA, uB}} [inst : P.Inhabited] : ∀ a, Inhabited (P.B a) :=
  fun a => inst.inhabitedB a

end Inhabited

section DecidableEq

/-- A polynomial functor has decidable equality if its position type and each of its
direction types have decidable equality. -/
protected class DecidableEq (P : PFunctor.{uA, uB}) where
  /-- The position type `P.A` has decidable equality. -/
  decidableEqA : DecidableEq P.A
  /-- The direction type over each position `a` has decidable equality. -/
  decidableEqB : ∀ a, DecidableEq (P.B a)

instance {P : PFunctor.{uA, uB}} [inst : P.DecidableEq] : DecidableEq P.A :=
  inst.decidableEqA

instance {P : PFunctor.{uA, uB}} [inst : P.DecidableEq] (a : P.A) :
    DecidableEq (P.B a) := inst.decidableEqB a

@[simp]
instance {P : PFunctor.{uA, uB}} [inst : P.DecidableEq] :
    PFunctor.DecidableEq (PFunctor.ulift P) where
  decidableEqA := by
    unfold PFunctor.ulift
    infer_instance
  decidableEqB := fun a => by
    unfold PFunctor.ulift
    infer_instance

instance : PFunctor.DecidableEq 0 where
  decidableEqA := inferInstanceAs (DecidableEq PEmpty)
  decidableEqB _ := inferInstanceAs (DecidableEq PEmpty)

instance : PFunctor.DecidableEq 1 where
  decidableEqA := inferInstanceAs (DecidableEq PUnit)
  decidableEqB _ := inferInstanceAs (DecidableEq PEmpty)

end DecidableEq

section monomial

variable (A : Type uA) (B : Type uB)

instance [Fintype B] : (monomial A B).Fintype where
  fintypeB _ := inferInstanceAs (Fintype B)

instance [DecidableEq A] [DecidableEq B] : (monomial A B).DecidableEq where
  decidableEqA := inferInstanceAs (DecidableEq A)
  decidableEqB _ := inferInstanceAs (DecidableEq B)

instance [Inhabited B] : (monomial A B).Inhabited where
  inhabitedB _ := inferInstanceAs (Inhabited B)

end monomial

/-- An equivalence between two polynomial functors `P` and `Q`, written `P ≃ₚ Q`, is given by an
equivalence of the `A` types and an equivalence between the `B` types for each `a : A`. -/
@[ext]
protected structure Equiv (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) where
  /-- An equivalence between the `A` types -/
  equivA : P.A ≃ Q.A
  /-- An equivalence between the `B` types for each `a : A` -/
  equivB : ∀ a, P.B a ≃ Q.B (equivA a)

@[inherit_doc] scoped[PFunctor] infixl:25 " ≃ₚ " => PFunctor.Equiv

namespace Equiv

variable {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}}

/-- The identity equivalence between a polynomial functor `P` and itself. -/
@[refl, simps]
def refl (P : PFunctor.{uA, uB}) : P ≃ₚ P where
  equivA := _root_.Equiv.refl P.A
  equivB := fun a => _root_.Equiv.refl (P.B a)

/-- The inverse of an equivalence between polynomial functors. Its direction equivalences are
transported along `E.equivA.apply_symm_apply`, so only its position equivalence is a `simp`
projection (`symm_equivA`). -/
@[symm]
def symm {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (E : P ≃ₚ Q) : Q ≃ₚ P where
  equivA := E.equivA.symm
  equivB := fun a =>
    (Equiv.cast (congrArg Q.B ((Equiv.symm_apply_eq E.equivA).mp rfl))).trans
      (E.equivB (E.equivA.symm a)).symm

/-- The composition of two equivalences between polynomial functors. -/
@[trans, simps]
def trans {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
    (E : P ≃ₚ Q) (F : Q ≃ₚ R) : P ≃ₚ R where
  equivA := E.equivA.trans F.equivA
  equivB := fun a => (E.equivB a).trans (F.equivB (E.equivA a))

@[simp] theorem symm_equivA {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (E : P ≃ₚ Q) :
    E.symm.equivA = E.equivA.symm := rfl

/-- Polynomial equivalences compose in `calc` chains, across independent universes. -/
instance instTrans :
    @Trans PFunctor.{uA₁, uB₁} PFunctor.{uA₂, uB₂} PFunctor.{uA₃, uB₃}
      PFunctor.Equiv PFunctor.Equiv PFunctor.Equiv where
  trans := Equiv.trans

/-- Equivalence between two polynomial functors `P` and `Q` that are equal. -/
def cast {P Q : PFunctor.{uA, uB}} (hA : P.A = Q.A) (hB : ∀ a, P.B a = Q.B (cast hA a)) :
    P ≃ₚ Q where
  equivA := _root_.Equiv.cast hA
  equivB := fun a => _root_.Equiv.cast (hB a)

theorem symm_equivA_comp_equivA {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}}
    (e : P ≃ₚ Q) : e.symm.equivA ∘ e.equivA = id := by
  simp [Equiv.symm]

/-- An equivalence of polynomial functors is an equivalence of their answer indices: a position
with an answer goes to the image position with the image answer. -/
def idxEquiv {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (e : P ≃ₚ Q) : P.Idx ≃ Q.Idx :=
  _root_.Equiv.sigmaCongr e.equivA e.equivB

@[simp] theorem idxEquiv_apply {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (e : P ≃ₚ Q)
    (index : P.Idx) : e.idxEquiv index = ⟨e.equivA index.1, e.equivB index.1 index.2⟩ := rfl

/-- The answer index at an image position is the image of the answer index at the position, with
the answer pulled back. -/
theorem idxEquiv_symm_mk {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} (e : P ≃ₚ Q)
    (position : P.A) (answer : Q.B (e.equivA position)) :
    e.idxEquiv.symm ⟨e.equivA position, answer⟩ = ⟨position, (e.equivB position).symm answer⟩ :=
  e.idxEquiv.symm_apply_eq.mpr <| congrArg (fun answer => (⟨e.equivA position, answer⟩ : Q.Idx))
    ((e.equivB position).apply_symm_apply answer).symm

/-- The position of the answer index that an equivalence pulls back is the pulled-back
position. -/
@[simp] theorem idxEquiv_symm_apply_fst {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}}
    (e : P ≃ₚ Q) (index : Q.Idx) : (e.idxEquiv.symm index).1 = e.equivA.symm index.1 := by
  obtain ⟨index, rfl⟩ := e.idxEquiv.surjective index
  rw [e.idxEquiv.symm_apply_apply]
  exact (e.equivA.symm_apply_apply index.1).symm

@[simp] theorem idxEquiv_refl (P : PFunctor.{uA, uB}) :
    (Equiv.refl P).idxEquiv = _root_.Equiv.refl P.Idx := rfl

/-- Rewrite a dependent `Eq.rec` with identity to a cast on the argument. -/
lemma eqRec_id_apply {α : Sort u} {β : α → Sort v}
    {a1 a0 : α} (h : a1 = a0) (x : β a0) :
    Eq.rec (motive := fun y _ => β y → β a1) id h x = _root_.cast (congrArg β h).symm x := by
  cases h
  rfl

/-- Cast-normalization helper for `equivB` under equal `equivA` images. -/
lemma equivB_symm_apply_of_eq (e : P ≃ₚ Q) {a a' : P.A} (ha : e.equivA a = e.equivA a')
    (b : P.B a') :
    (e.equivB a).symm ((_root_.Equiv.cast (congrArg Q.B ha)).symm ((e.equivB a') b)) =
      _root_.cast (congrArg P.B (e.equivA.injective ha).symm) b := by
  have ha' : a = a' := e.equivA.injective ha
  cases ha'
  simp

/-- Cast-normalization helper for `symm.equivB` under equal `symm.equivA` images. -/
lemma symm_equivB_symm_apply_of_eq (e : P ≃ₚ Q) {a a' : Q.A}
    (ha : e.symm.equivA a = e.symm.equivA a') (b : Q.B a') :
    (e.symm.equivB a).symm ((_root_.Equiv.cast (congrArg P.B ha)).symm ((e.symm.equivB a') b)) =
      _root_.cast (congrArg Q.B (e.symm.equivA.injective ha).symm) b := by
  simpa using equivB_symm_apply_of_eq (e := e.symm) (a := a) (a' := a') (ha := ha) (b := b)

/-- Specialized cast-normalization for `e` followed by `e.symm`. -/
lemma equivB_symm_apply (e : P ≃ₚ Q) (a : P.A) (b : P.B (e.equivA.symm (e.equivA a))) :
    (e.equivB a).symm ((e.symm.equivB (e.equivA a)).symm b) =
      _root_.cast (congrArg P.B (e.equivA.symm_apply_apply a)) b := by
  have hEqA : e.equivA a = e.equivA (e.equivA.symm (e.equivA a)) := by
    simp
  simp only [PFunctor.Equiv.symm]
  exact equivB_symm_apply_of_eq (e := e)
    (a := a) (a' := e.equivA.symm (e.equivA a))
    (ha := hEqA) (b := b)

/-- Specialized cast-normalization for `e.symm` followed by `e`. -/
lemma symm_equivB_symm_apply (e : P ≃ₚ Q) (a : Q.A) (b : Q.B (e.equivA (e.equivA.symm a))) :
    (e.symm.equivB a).symm ((e.equivB (e.equivA.symm a)).symm b) =
      _root_.cast (congrArg Q.B (e.equivA.apply_symm_apply a)) b := by
  change ((_root_.Equiv.cast (congrArg Q.B ((_root_.Equiv.symm_apply_eq e.equivA).mp rfl))).symm
      ((e.equivB (e.equivA.symm a)) ((e.equivB (e.equivA.symm a)).symm b))) = _
  rw [_root_.Equiv.apply_symm_apply (e.equivB (e.equivA.symm a)) b]
  change _root_.cast (congrArg Q.B ((_root_.Equiv.symm_apply_eq e.equivA).mp rfl)).symm b =
    _root_.cast (congrArg Q.B (e.equivA.apply_symm_apply a)) b
  simp

/-- Applying `equivB` and then `symm.equivB` gives a cast. -/
lemma symm_equivB_equivB (e : P ≃ₚ Q) (a : P.A) (b : P.B a) :
    e.symm.equivB (e.equivA a) (e.equivB a b) =
      _root_.cast (congrArg P.B (e.equivA.symm_apply_apply a).symm) b := by
  change (((_root_.Equiv.cast _).trans
    (e.equivB (e.equivA.symm (e.equivA a))).symm) (e.equivB a b)) = _
  simp only [_root_.Equiv.trans_apply]
  exact equivB_symm_apply_of_eq e
    (a := e.equivA.symm (e.equivA a)) (a' := a)
    (ha := e.equivA.apply_symm_apply _) (b := b)

/-- Applying `symm.equivB` and then `equivB` gives a cast. -/
lemma equivB_symm_equivB (e : P ≃ₚ Q) (a : Q.A)
    (b : Q.B a) :
    e.equivB (e.equivA.symm a) (e.symm.equivB a b) =
      _root_.cast
        (congrArg Q.B (e.equivA.apply_symm_apply a).symm) b := by
  change ((e.equivB (e.equivA.symm a)))
    (((_root_.Equiv.cast _).trans
      (e.equivB (e.equivA.symm a)).symm) b) = _
  simp [_root_.Equiv.trans_apply]

end Equiv

/-- A **lens** from `P` to `Q` sends each position `a` of `P` to a position `toFunA a` of `Q`,
and each direction of `Q` at `toFunA a` back to a direction of `P` at `a`. Lenses are the
morphisms of the category of polynomial functors. A lens maps `P.Obj α` to `Q.Obj α`
(`PFunctor.Lens.mapObj`, in `PolyFun/PFunctor/Lens/Basic.lean`). -/
structure Lens (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) where
  /-- The forward map on positions, sending each position of `P` to a position of `Q`. -/
  toFunA : P.A → Q.A
  /-- The backward map on directions, pulling a direction of `Q` at `toFunA a` back to a
  direction of `P` at `a`. -/
  toFunB : ∀ a, Q.B (toFunA a) → P.B a

/-- Infix notation for constructing a lens `toFunA ⇆ toFunB`; activate it with
`open scoped PFunctor`. -/
scoped infixr:25 " ⇆ " => Lens.mk

/-- A **chart** from `P` to `Q` sends each position `a` of `P` to a position `toFunA a` of `Q`,
and each direction of `P` at `a` forward to a direction of `Q` at `toFunA a`. A lens sends
directions backward instead. -/
structure Chart (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) where
  /-- The forward map on positions, sending each position of `P` to a position of `Q`. -/
  toFunA : P.A → Q.A
  /-- The forward map on directions, pushing a direction of `P` at `a` to a direction of `Q`
  at `toFunA a`. -/
  toFunB : ∀ a, P.B a → Q.B (toFunA a)

/-- Infix notation for constructing a chart `toFunA ⇉ toFunB`; activate it with
`open scoped PFunctor`. -/
scoped infixr:25 " ⇉ " => Chart.mk

section Lemmas

lemma y_eq_linear_pUnit : y = linear PUnit := rfl
lemma y_eq_purePower_pUnit : y = purePower PUnit := rfl

section ULift

variable {P : PFunctor.{uA, uB}}

@[simp]
theorem ulift_A : (P.ulift).A = ULift P.A := rfl

@[simp]
theorem ulift_B {a : P.A} : (P.ulift).B (ULift.up a) = ULift (P.B a) := rfl

end ULift

end Lemmas

end Coprod
end Basic
end PFunctor

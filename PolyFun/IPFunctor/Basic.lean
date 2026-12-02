/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Basic

/-!
# Indexed polynomial functors

This file defines `IPFunctor I J`, an Atkey-style polynomial functor between categories of
indexed families. Equivalently, it is the container form of the polynomial diagram

```
I ←—— E ——▶ B ——▶ J
```

denoting a functor `(I → Type) → (J → Type)`. The data is

* `A : J → Type`: the head shapes available at each output index `j : J`;
* `B : (j : J) → A j → Type`: the response (child) type for each shape;
* `src : (j : J) → (a : A j) → B j a → I`: the source index of each child.

The associated object action sends a family `X : I → Type` and an output index `j : J` to

```
P.Obj X j = Σ a : A j, (b : B j a) → X (src j a b)
```

A child at position `(j, a, b)` is therefore drawn from the fiber `X (src j a b)`. In the free
monads of `PolyFun/IPFunctor/Free/`, the output index `j` is the current state. A shape at `j`
is a command available in that state, and the response `b` leads to the state `src j a b`.

## Main definitions

* `IPFunctor`: an indexed polynomial functor from `I`-indexed to `J`-indexed families.
* `IPFunctor.Endo`: the endomorphic case `IPFunctor I I`.
* `IPFunctor.Obj`: the action of an indexed polynomial on an indexed family.
* `IPFunctor.fiberPFunctor`, `IPFunctor.toPFunctor`: the `PFunctor` at the unique output index,
  with the source-index map erased.
* `IPFunctor.sigmaPFunctor`: the `PFunctor` whose positions pair an output index with a shape,
  for any index types.
* `IPFunctor.sum`, `IPFunctor.sumULift`: coproducts over shared indices.
* `IPFunctor.comp`: composition `Q ◃ P`, the container of the composite functor.
* `IPFunctor.X`: the identity indexed polynomial.
* `IPFunctor.DeterministicTransitions`: the class of indexed polynomials whose source index does
  not depend on the response.

## Main statements

* `IPFunctor.toPFunctor_injective`: with unique input and output indices, erasing the indices
  loses no information.

## Implementation notes

The free constructions of this library (`IFreeM`, `FreeM`, `FreeM₂`) and the indexed monad
structure only make sense when input and output indices coincide. The abbreviation
`IPFunctor.Endo I := IPFunctor I I` names this case, as ordinary monads arise from
endofunctors.

The rest of the API is in other files:

* The state-indexed free monad `IPFunctor.IFreeM` on an `IPFunctor.Endo I` is defined in
  [`PolyFun/IPFunctor/Free/Family.lean`](Free/Family.lean). Its constant-family and
  equality-tagged specializations `IPFunctor.FreeM` and `IPFunctor.FreeM₂` are defined in
  [`PolyFun/IPFunctor/Free/Basic.lean`](Free/Basic.lean) and
  [`PolyFun/IPFunctor/Free/Indexed.lean`](Free/Indexed.lean).
* The lens injections and copairing of `IPFunctor.sum` and `IPFunctor.sumULift` are in
  [`PolyFun/IPFunctor/Lens/Basic.lean`](Lens/Basic.lean).
* Indexed lenses, charts and structural equivalences, each with a law that preserves source
  indices, are in [`PolyFun/IPFunctor/Lens/Basic.lean`](Lens/Basic.lean),
  [`PolyFun/IPFunctor/Chart/Basic.lean`](Chart/Basic.lean) and
  [`PolyFun/IPFunctor/Equiv/Basic.lean`](Equiv/Basic.lean).

## References

Atkey [Atk09]; see `REFERENCES.md`.
-/

@[expose] public section

universe uI uJ uK uA uA₁ uA₂ uB uB₁ uB₂ uX uY uZ

set_option linter.checkUnivs false in
/-- Atkey-style polynomial functor between indexed family categories. Given input index type
`I` and output index type `J`, `IPFunctor I J` packages the shapes available at each `j : J`,
the response type at each shape, and the source index (in `I`) of each child. -/
-- `uA` (head/position universe) and `uB` (child/direction universe) are independent
-- components of a polynomial functor and are deliberately kept separate for full
-- universe polymorphism; they need not coincide.
structure IPFunctor (I : Type uI) (J : Type uJ) where
  /-- The head type at each output index. -/
  A : J → Type uA
  /-- The child family of types, dependent on the output index and chosen shape. -/
  B : (j : J) → A j → Type uB
  /-- Source-index map: each child of position `(j, a, b)` is drawn from fiber `X (src j a b)`
  in the target family `X : I → Type`. -/
  src : (j : J) → (a : A j) → B j a → I

set_option linter.checkUnivs false in
/-- Endomorphic specialization `IPFunctor I I`. This is the case where the polynomial action
is an endofunctor `(I → Type) → (I → Type)`, and free monads / indexed monads / `do`-notation
make sense. -/
-- Inherits `IPFunctor`'s independent head/child universes `uA`, `uB`; kept separate.
abbrev IPFunctor.Endo (I : Type uI) : Type _ := IPFunctor.{uI, uI, uA, uB} I I

namespace IPFunctor

variable {I : Type uI} {J : Type uJ} {K : Type uK}

/-- Applying `P : IPFunctor I J` to an indexed family `X : I → Type` at output index `j : J`.
The child at position `⟨a, f⟩` and response `b` is the value `f b : X (P.src j a b)`. -/
@[coe, implicit_reducible]
def Obj (P : IPFunctor I J) (X : I → Type*) (j : J) : Type _ :=
  Σ a : P.A j, (b : P.B j a) → X (P.src j a b)

instance : CoeFun (IPFunctor I J) (fun _ => (I → Type*) → J → Type _) where
  coe := Obj

/-! ## Polynomial objects -/

namespace Obj

variable {P : IPFunctor I J} {X : I → Type uX} {j : J}

/-- An indexed polynomial object with a shape and a child in each prescribed fiber. -/
@[implicit_reducible, match_pattern]
def mk (a : P.A j) (f : (b : P.B j a) → X (P.src j a b)) : P.Obj X j := ⟨a, f⟩

/-- Eliminate an indexed polynomial object through its shape and child family. -/
@[implicit_reducible, elab_as_elim, induction_eliminator, cases_eliminator]
def rec {motive : P.Obj X j → Sort*}
    (mk : ∀ a f, motive (Obj.mk a f)) : ∀ x, motive x :=
  fun x => mk x.1 x.2

@[simp]
theorem rec_mk {motive : P.Obj X j → Sort*}
    {mk : ∀ a f, motive (Obj.mk a f)} (a : P.A j)
    (f : (b : P.B j a) → X (P.src j a b)) :
    Obj.rec mk (Obj.mk a f) = mk a f := rfl

/-- The shape of an indexed polynomial object. -/
@[implicit_reducible]
def fst (x : P.Obj X j) : P.A j := x.1

/-- The child family of an indexed polynomial object. -/
@[implicit_reducible]
def snd (x : P.Obj X j) : (b : P.B j x.fst) → X (P.src j x.fst b) := x.2

@[simp]
theorem fst_mk (a : P.A j) (f : (b : P.B j a) → X (P.src j a b)) :
    (Obj.mk a f).fst = a := rfl

@[simp]
theorem snd_mk (a : P.A j) (f : (b : P.B j a) → X (P.src j a b)) :
    (Obj.mk a f).snd = f := rfl

@[simp]
theorem eta (x : P.Obj X j) : Obj.mk x.fst x.snd = x := rfl

/-- Indexed polynomial objects are equal when their shapes and child families agree. -/
@[ext]
theorem ext {x y : P.Obj X j} (h : x.fst = y.fst) (h' : HEq x.snd y.snd) : x = y := by
  cases x using Obj.rec with | mk a f =>
    cases y using Obj.rec with | mk b g =>
      cases h
      cases h'
      rfl

end Obj

/-- Map a fiberwise function through the object action of an indexed
polynomial functor.  The shape is unchanged and each child is mapped in the
fiber selected by `P.src`. -/
def map (P : IPFunctor I J) {X : I → Type uX} {Y : I → Type uY}
    (f : (i : I) → X i → Y i) {j : J} (x : P.Obj X j) : P.Obj Y j :=
  .mk x.fst fun direction => f _ (x.snd direction)

@[simp]
theorem map_fst (P : IPFunctor I J) {X : I → Type uX} {Y : I → Type uY}
    (f : (i : I) → X i → Y i) {j : J} (x : P.Obj X j) :
    (P.map f x).fst = x.fst :=
  rfl

@[simp]
theorem map_snd (P : IPFunctor I J) {X : I → Type uX} {Y : I → Type uY}
    (f : (i : I) → X i → Y i) {j : J} (x : P.Obj X j)
    (direction : P.B j x.fst) :
    (P.map f x).snd direction = f _ (x.snd direction) :=
  rfl

@[simp]
theorem map_id (P : IPFunctor I J) {X : I → Type uX} {j : J}
    (x : P.Obj X j) : P.map (fun _ => id) x = x := rfl

@[simp]
theorem map_comp (P : IPFunctor I J)
    {X : I → Type uX} {Y : I → Type uY} {Z : I → Type uZ}
    (g : (i : I) → Y i → Z i) (f : (i : I) → X i → Y i)
    {j : J} (x : P.Obj X j) :
    P.map g (P.map f x) = P.map (fun i => g i ∘ f i) x :=
  rfl

/-- The zero `IPFunctor`: no shapes are available at any output index. -/
instance (I : Type uI) (J : Type uJ) : Zero (IPFunctor.{uI, uJ, uA, uB} I J) where
  zero := { A _ := PEmpty, B _ _ := PEmpty, src _ _ := PEmpty.elim }

/-- The unit `IPFunctor`: a single trivial shape at each output index, with no continuation. -/
instance (I : Type uI) (J : Type uJ) : One (IPFunctor.{uI, uJ, uA, uB} I J) where
  one := { A _ := PUnit, B _ _ := PEmpty, src _ _ := PEmpty.elim }

instance : Inhabited (IPFunctor I J) := ⟨0⟩

/-- The **selected-output-fiber** view of an `IPFunctor I J` as a plain `PFunctor`, when
`J` has exactly one element. The single fiber `P.A default` becomes the position type and
`P.B default` the response. The source map `P.src : … → I` is dropped, so this is an
*erasure*: when `I` is non-trivial, distinct children of the same shape may originate in
different `I`-fibers and that distinction is lost on the target.

The constraint is `[Unique J]` rather than `[Inhabited J]` because a richer `J` would have
multiple fibers and silently picking the default one would discard observable information.
For arbitrary `J`, use [`sigmaPFunctor`](#IPFunctor.sigmaPFunctor) instead, which Σ-bundles
the index into positions and preserves every fiber. With `[Unique I]` as well,
`toPFunctor_injective` proves that the selected-output-fiber view loses no information. -/
@[reducible, inline]
def fiberPFunctor [Unique J] (P : IPFunctor I J) : PFunctor where
  A := P.A default
  B := P.B default

@[simp] lemma fiberPFunctor_zero [Unique J] :
    (0 : IPFunctor.{uI, uJ, uA, uB} I J).fiberPFunctor = 0 := rfl

@[simp] lemma fiberPFunctor_one [Unique J] :
    (1 : IPFunctor.{uI, uJ, uA, uB} I J).fiberPFunctor = 1 := rfl

/-- The selected-output-fiber view of an indexed polynomial, with its source-index map
forgotten. This is `fiberPFunctor`; when the input index is also unique,
`toPFunctor_injective` gives its information-preservation guarantee. -/
@[reducible, inline]
def toPFunctor [Unique J] (P : IPFunctor I J) : PFunctor := P.fiberPFunctor

/-- Selecting the unique output fiber loses no information when the input index is unique:
the source-index map is then determined by its codomain. -/
theorem toPFunctor_injective [Unique I] [Unique J] :
    Function.Injective (fun P : IPFunctor.{uI, uJ, uA, uB} I J => P.toPFunctor) := by
  intro P Q h
  cases P with
  | mk A B src =>
    cases Q with
    | mk A' B' src' =>
      have hA : A = A' := funext fun j => by
        simpa only [Subsingleton.elim j default] using congrArg PFunctor.A h
      cases hA
      have hB : B = B' := funext fun j => by
        have hj : j = default := Subsingleton.elim _ _
        subst j
        exact eq_of_heq (PFunctor.mk.inj h).2
      cases hB
      have hs : src = src' := funext fun j => funext fun a => funext fun b =>
        Subsingleton.elim _ _
      cases hs
      rfl

@[simp] lemma toPFunctor_zero [Unique J] :
    (0 : IPFunctor.{uI, uJ, uA, uB} I J).toPFunctor = 0 := rfl

@[simp] lemma toPFunctor_one [Unique J] :
    (1 : IPFunctor.{uI, uJ, uA, uB} I J).toPFunctor = 1 := rfl

/-- View an `IPFunctor` as a `PFunctor` by Σ-bundling the output index into each position.
All output fibers are retained: positions become `Σ j : J, P.A j`, and
the source map `P.src` is still not represented on the target side. Works for any input
and output index types (no `[Inhabited J]` required).

A tree of the indexed free monad maps to a plain `PFunctor.FreeM` tree over this functor by
forgetting the indices. -/
@[reducible, inline]
def sigmaPFunctor (P : IPFunctor I J) : PFunctor where
  A := Σ j : J, P.A j
  B := fun x => P.B x.1 x.2

/-! ## Coproducts

`sum P Q` offers, at each output index `j`, the shapes of both summands, and a shape keeps the
responses and source indices of its summand. As with the sum `P + Q` (`PFunctor.add`), the
response and source maps are `Sum` recursors written directly, so on `Sum.inl a` and
`Sum.inr a` they reduce to those of `a` at implicit transparency; the summands then share one
response universe. `sumULift P Q` allows independent response universes by lifting each
summand's responses to their maximum. -/

/-- The coproduct of two indexed polynomial functors over the same indices, with a shared
response universe: the shapes at `j` are `P.A j ⊕ Q.A j`, and each shape keeps the responses and
source indices of its summand. -/
abbrev sum (P : IPFunctor.{uI, uJ, uA₁, uB} I J) (Q : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    IPFunctor.{uI, uJ, max uA₁ uA₂, uB} I J where
  A j := P.A j ⊕ Q.A j
  B j := @Sum.rec (P.A j) (Q.A j) (fun _ => Type uB) (P.B j) (Q.B j)
  src j := @Sum.rec (P.A j) (Q.A j)
    (fun a => @Sum.rec (P.A j) (Q.A j) (fun _ => Type uB) (P.B j) (Q.B j) a → I)
    (P.src j) (Q.src j)

section sum

variable {P : IPFunctor.{uI, uJ, uA₁, uB} I J} {Q : IPFunctor.{uI, uJ, uA₂, uB} I J}

@[simp] lemma sum_A (j : J) : (sum P Q).A j = (P.A j ⊕ Q.A j) := rfl

@[simp] lemma sum_B_inl (j : J) (a : P.A j) : (sum P Q).B j (.inl a) = P.B j a := rfl

@[simp] lemma sum_B_inr (j : J) (a : Q.A j) : (sum P Q).B j (.inr a) = Q.B j a := rfl

@[simp] lemma sum_src_inl (j : J) (a : P.A j) (b : P.B j a) :
    (sum P Q).src j (.inl a) b = P.src j a b := rfl

@[simp] lemma sum_src_inr (j : J) (a : Q.A j) (b : Q.B j a) :
    (sum P Q).src j (.inr a) b = Q.src j a b := rfl

end sum

/-- The coproduct of two indexed polynomial functors whose responses lie in independent
universes. Each summand's responses are lifted to `Type (max uB₁ uB₂)`, and its source map
reads the lifted response through `ULift.down`. -/
abbrev sumULift (P : IPFunctor.{uI, uJ, uA₁, uB₁} I J) (Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J) :
    IPFunctor.{uI, uJ, max uA₁ uA₂, max uB₁ uB₂} I J where
  A j := P.A j ⊕ Q.A j
  B j := @Sum.rec (P.A j) (Q.A j) (fun _ => Type (max uB₁ uB₂))
    (fun a => ULift.{uB₂} (P.B j a)) (fun a => ULift.{uB₁} (Q.B j a))
  src j := @Sum.rec (P.A j) (Q.A j)
    (fun a => @Sum.rec (P.A j) (Q.A j) (fun _ => Type (max uB₁ uB₂))
      (fun a => ULift.{uB₂} (P.B j a)) (fun a => ULift.{uB₁} (Q.B j a)) a → I)
    (fun a b => P.src j a b.down) (fun a b => Q.src j a b.down)

section sumULift

variable {P : IPFunctor.{uI, uJ, uA₁, uB₁} I J} {Q : IPFunctor.{uI, uJ, uA₂, uB₂} I J}

@[simp] lemma sumULift_A (j : J) : (sumULift P Q).A j = (P.A j ⊕ Q.A j) := rfl

@[simp] lemma sumULift_B_inl (j : J) (a : P.A j) :
    (sumULift P Q).B j (.inl a) = ULift.{uB₂} (P.B j a) := rfl

@[simp] lemma sumULift_B_inr (j : J) (a : Q.A j) :
    (sumULift P Q).B j (.inr a) = ULift.{uB₁} (Q.B j a) := rfl

@[simp] lemma sumULift_src_inl (j : J) (a : P.A j) (b : ULift.{uB₂} (P.B j a)) :
    (sumULift P Q).src j (.inl a) b = P.src j a b.down := rfl

@[simp] lemma sumULift_src_inr (j : J) (a : Q.A j) (b : ULift.{uB₁} (Q.B j a)) :
    (sumULift P Q).src j (.inr a) b = Q.src j a b.down := rfl

end sumULift

/-! ## Composition

`Q ◃ P : IPFunctor I K` is the container realising the functor composition
`Q ∘ P : (I → Type) → (K → Type)`, for `P : IPFunctor I J` and `Q : IPFunctor J K`.

A position in `Q ◃ P` at output index `k : K` is a `Q`-shape `a : Q.A k` together with, for
each response `b : Q.B k a`, a `P`-shape at the source index `Q.src k a b`. A response is a
pair `(b, b')` with `b : Q.B k a` and `b' : P.B _ (f b)`; its source index is the source of
`b'` in the inner `P`. -/

/-- Composition of indexed polynomials. For `P : IPFunctor I J` and `Q : IPFunctor J K`,
`Q ◃ P : IPFunctor I K` is the container for the composite functor `Q ∘ P`. -/
def comp (Q : IPFunctor.{uJ, uK, uA₁, uB₁} J K) (P : IPFunctor.{uI, uJ, uA₂, uB₂} I J) :
    IPFunctor.{uI, uK, max uA₁ uA₂ uB₁, max uB₁ uB₂} I K where
  A k := Σ a : Q.A k, (b : Q.B k a) → P.A (Q.src k a b)
  B k := fun x => Σ b : Q.B k x.1, P.B (Q.src k x.1 b) (x.2 b)
  src k := fun x d => P.src (Q.src k x.1 d.1) (x.2 d.1) d.2

@[inherit_doc] scoped infixl:80 " ◃ " => IPFunctor.comp

/-- The identity indexed polynomial on `I`. Realises the identity functor `X ↦ X` on
`(I → Type)`: a unique position at each index, a single response landing at the same index.
This is the categorical identity for [`comp`](#IPFunctor.comp); see `compX` / `XComp` /
`compAssoc` in [`PolyFun/IPFunctor/Equiv/Basic.lean`](Equiv/Basic.lean) for the laws. -/
abbrev X : IPFunctor.Endo.{uI, uA, uB} I where
  A _ := PUnit
  B _ _ := PUnit
  src i _ _ := i

end IPFunctor

/-! ## Deterministic transitions

When `P.src j a b` is independent of the response `b`, the source map collapses to a function
`next : (j : J) → P.A j → I`. Under this hypothesis, a single `lift`-style step of the
free monad lands at a uniquely determined source index, which permits a specialized bind
operation and the deterministic `do`-notation in
[`PolyFun/IPFunctor/Notation/Deterministic.lean`](Notation/Deterministic.lean). -/

/-- An `IPFunctor` has *deterministic transitions* when `P.src j a b` is independent of the
response `b`. Equivalently, `(fun b => P.src j a b)` is a constant function for every shape `a`.

This is the structural condition that lets `lift`-style steps of the single-index free monad
`IPFunctor.FreeM` land at a uniquely determined source index. -/
class IPFunctor.DeterministicTransitions {I : Type uI} {J : Type uJ}
    (P : IPFunctor.{uI, uJ, uA, uB} I J) where
  /-- The (unique) source index after taking shape `a` at output `j`. -/
  next : (j : J) → P.A j → I
  /-- `P.src j a b` agrees with `next j a` for every response `b`. -/
  spec : ∀ j a b, P.src j a b = next j a

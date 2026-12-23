/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Derivative
public import PolyFun.PFunctor.Display.Chart
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Sum

/-!
# Marks on the directions of a polynomial functor

A display `S` over `P` marks directions of `P`. A displayed position `c : S.position a` is a
configuration of marks at the position `a`, and `S.direction a c b` is the type of the marks that
`c` puts on the direction `b`. A direction is marked when that type is inhabited, and it can
carry more than one mark. `PFunctor.Display.total` is the polynomial of the marks. This module
adds the polynomial of the directions without a mark, `PFunctor.Display.unmarked`, and the
displays of some families of marks.

The derivative is the first case. `PFunctor.Display.single P` marks one direction, and its
unmarked half is `PFunctor.derivative P` (`PFunctor.Display.unmarkedSingleEquiv`).
`PFunctor.Display.andThen S T` marks with `S` and then marks the unmarked directions with `T`.
Its unmarked half is that of `T` (`PFunctor.Display.unmarkedAndThenEquiv`). Two ordered marks
therefore leave the second derivative (`PFunctor.Display.unmarkedTwoOrderedEquiv`).

## Main definitions

* `PFunctor.Display.unmarked`: the polynomial of the directions a configuration does not mark,
  over the positions of `PFunctor.Display.total`.
* `PFunctor.Display.MarkedObj`: a layer with a value of one type at each mark and a value of
  another type at each unmarked direction.
* `PFunctor.Display.ofMarks`: the display of a predicate on directions, for each configuration.
* `PFunctor.Display.single`, `PFunctor.Display.atMostOne`, `PFunctor.Display.all`,
  `PFunctor.Display.subsetsOfCard`, `PFunctor.Display.embeddingsOfCard`,
  `PFunctor.Display.sample`: one marked direction, at most one, every direction, a set of a given
  size, a list of a given length with no repetition, and a finite list with repetition.
* `PFunctor.Display.ContainsMarked`: a set of directions contains every marked direction of
  some configuration.
* `PFunctor.Display.andThen`: mark, then mark again among the unmarked directions.
* `PFunctor.Display.twoOrdered`: two ordered marks on different directions.

## Main statements

* `PFunctor.Display.unmarkedSingleEquiv`: the unmarked half of one mark is the derivative.
* `PFunctor.Display.markedObjSingleEquiv`: a layer with one marked direction is the value at the
  mark together with a one-hole context.
* `PFunctor.Display.unmarkedAndThenEquiv`: after marking twice, the unmarked directions are
  those of the second marking.
* `PFunctor.Display.unmarkedTwoOrderedEquiv`: the unmarked half of two ordered marks is the
  second derivative.

## Implementation notes

A direction `b` is unmarked when `S.direction a c b` is empty. The definitions and the
equivalences of this module take no decidability hypothesis.

`PFunctor.Display.ofMarks` wraps its predicate in `PLift`, as `PFunctor.Display.ofPredicates`
does. `PFunctor.Display.ofMarksTotalBEquiv` and `PFunctor.Display.ofMarksUnmarkedBEquiv` read
its marked and unmarked directions as the subtypes of the predicate and of its negation.
-/

@[expose] public section

universe u v uA uB uC uD uC' uD'

namespace PFunctor

namespace Display

variable {P : PFunctor.{uA, uB}}

/-! ## The unmarked half -/

/-- The directions a configuration does not mark, as a polynomial over the positions of
`Display.total`. -/
def unmarked (S : Display.{uA, uB, uC, uD} P) : PFunctor.{max uA uC, uB} :=
  ⟨Σ a, S.position a, fun x => {b : P.B x.1 // IsEmpty (S.direction x.1 x.2 b)}⟩

theorem unmarked_A (S : Display.{uA, uB, uC, uD} P) : (unmarked S).A = S.total.A :=
  rfl

theorem unmarked_B (S : Display.{uA, uB, uC, uD} P) (x : Σ a, S.position a) :
    (unmarked S).B x = {b : P.B x.1 // IsEmpty (S.direction x.1 x.2 b)} :=
  rfl

/-- A layer with marks: a configuration, a value of `U` at each mark and a value of `V` at each
unmarked direction. -/
def MarkedObj (S : Display.{uA, uB, uC, uD} P) (U : Type u) (V : Type v) :
    Type (max uA uB uC uD u v) :=
  Σ x : (Σ a, S.position a), (S.total.B x → U) × ((unmarked S).B x → V)

/-! ## Marks given by a predicate -/

/-- The display whose configurations at `a` are `config a` and whose marked directions are those
that satisfy `marked a c`. Each marked direction carries one mark. -/
def ofMarks (config : P.A → Type uC) (marked : (a : P.A) → config a → P.B a → Prop) :
    Display.{uA, uB, uC, 0} P :=
  ⟨config, fun a c b => PLift (marked a c b)⟩

@[simp]
theorem ofMarks_position (config : P.A → Type uC)
    (marked : (a : P.A) → config a → P.B a → Prop) (a : P.A) :
    (ofMarks config marked).position a = config a :=
  rfl

@[simp]
theorem ofMarks_direction (config : P.A → Type uC)
    (marked : (a : P.A) → config a → P.B a → Prop) (a : P.A) (c : config a) (b : P.B a) :
    (ofMarks config marked).direction a c b = PLift (marked a c b) :=
  rfl

/-- A pre- and postcondition is the display of marks whose configurations are the proofs of the
precondition. -/
theorem ofPredicates_eq_ofMarks (pre : P.A → Prop) (post : (a : P.A) → pre a → P.B a → Prop) :
    ofPredicates pre post = ofMarks (fun a => PLift (pre a)) fun a h b => post a h.down b :=
  rfl

/-- The marks of a predicate are the directions that satisfy it. -/
def ofMarksTotalBEquiv (config : P.A → Type uC)
    (marked : (a : P.A) → config a → P.B a → Prop) (x : Σ a, config a) :
    (ofMarks config marked).total.B x ≃ {b : P.B x.1 // marked x.1 x.2 b} :=
  _root_.Equiv.sigmaPLiftEquivSubtype _

/-- The unmarked directions of a predicate are the directions that do not satisfy it. -/
def ofMarksUnmarkedBEquiv (config : P.A → Type uC)
    (marked : (a : P.A) → config a → P.B a → Prop) (x : Σ a, config a) :
    (unmarked (ofMarks config marked)).B x ≃ {b : P.B x.1 // ¬ marked x.1 x.2 b} :=
  _root_.Equiv.subtypeEquivRight fun _ => isEmpty_plift.trans isEmpty_Prop

/-! ## Families of marks -/

/-- One marked direction. -/
def single (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ofMarks P.B fun _ c b => b = c

/-- At most one marked direction. -/
def atMostOne (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ofMarks (fun a => Option (P.B a)) fun _ c b => c = some b

/-- Every direction marked. -/
def all (P : PFunctor.{uA, uB}) : Display.{uA, uB, 0, 0} P :=
  ⟨fun _ => PUnit, fun _ _ _ => PUnit⟩

/-- A set of `k a` marked directions at each position `a`. -/
def subsetsOfCard (k : P.A → ℕ) : Display.{uA, uB, uB, 0} P :=
  ofMarks (fun a => {s : Finset (P.B a) // s.card = k a}) fun _ s b => b ∈ s.val

/-- `k a` marked directions, in order and different, at each position `a`. -/
def embeddingsOfCard (k : P.A → ℕ) : Display.{uA, uB, uB, 0} P :=
  ofMarks (fun a => Fin (k a) ↪ P.B a) fun _ f b => b ∈ Set.range f

/-- A finite list of directions. Each index of the list is a mark, so a direction that occurs
twice carries two marks. -/
def sample (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ⟨fun a => Σ n : ℕ, Fin n → P.B a, fun _ c b => {i : Fin c.1 // c.2 i = b}⟩

/-! ## Sets of directions that contain the marks of a configuration -/

/-- The set `G` of directions at `a` contains every marked direction of some configuration. -/
def ContainsMarked (S : Display.{uA, uB, uC, uD} P) (a : P.A) (G : Set (P.B a)) : Prop :=
  ∃ c : S.position a, ∀ b, Nonempty (S.direction a c b) → b ∈ G

theorem ContainsMarked.mono {S : Display.{uA, uB, uC, uD} P} {a : P.A} {G G' : Set (P.B a)}
    (h : S.ContainsMarked a G) (hG : G ⊆ G') : S.ContainsMarked a G' :=
  let ⟨c, hc⟩ := h
  ⟨c, fun b hb => hG (hc b hb)⟩

/-- A set contains one marked direction exactly when it is nonempty. -/
theorem containsMarked_single_iff (a : P.A) (G : Set (P.B a)) :
    (single P).ContainsMarked a G ↔ G.Nonempty :=
  ⟨fun ⟨c, hc⟩ => ⟨c, hc c ⟨⟨rfl⟩⟩⟩, fun ⟨c, hc⟩ => ⟨c, fun _ ⟨⟨e⟩⟩ => e ▸ hc⟩⟩

/-- A set contains every direction exactly when it is the whole type. -/
theorem containsMarked_all_iff (a : P.A) (G : Set (P.B a)) :
    (all P).ContainsMarked a G ↔ G = Set.univ :=
  ⟨fun ⟨_, hc⟩ => Set.eq_univ_of_forall fun b => hc b ⟨⟨⟩⟩,
    fun h => ⟨⟨⟩, fun b _ => h ▸ Set.mem_univ b⟩⟩

/-- A set contains a marked set of `k a` directions exactly when it has a subset of that
size. -/
theorem containsMarked_subsetsOfCard_iff (k : P.A → ℕ) (a : P.A) (G : Set (P.B a)) :
    (subsetsOfCard k).ContainsMarked a G ↔ ∃ s : Finset (P.B a), s.card = k a ∧ ↑s ⊆ G :=
  ⟨fun ⟨c, hc⟩ => ⟨c.val, c.property, fun b hb => hc b ⟨⟨hb⟩⟩⟩,
    fun ⟨s, hs, hsG⟩ => ⟨⟨s, hs⟩, fun _ ⟨⟨hb⟩⟩ => hsG hb⟩⟩

/-! ## One mark and the derivative -/

/-- The unmarked half of one mark is the derivative, with the same positions. -/
def unmarkedSingleEquiv (P : PFunctor.{uA, uB}) : unmarked (single P) ≃ₚ derivative P where
  equivA := _root_.Equiv.refl _
  equivB x := ofMarksUnmarkedBEquiv P.B (fun _ c b => b = c) x

@[simp]
theorem unmarkedSingleEquiv_equivA (P : PFunctor.{uA, uB}) (x : (unmarked (single P)).A) :
    (unmarkedSingleEquiv P).equivA x = x :=
  rfl

/-- On directions, the equivalence keeps the direction of `P`. -/
theorem coe_unmarkedSingleEquiv_equivB (P : PFunctor.{uA, uB}) (x : (unmarked (single P)).A)
    (b : (unmarked (single P)).B x) : ((unmarkedSingleEquiv P).equivB x b).val = b.val :=
  rfl

/-- A layer with one marked direction is the value at the mark together with a one-hole
context. -/
def markedObjSingleEquiv (P : PFunctor.{uA, uB}) (U : Type u) (V : Type v) :
    MarkedObj (single P) U V ≃ U × (derivative P).Obj V :=
  (_root_.Equiv.sigmaCongrRight fun (x : Σ a, P.B a) =>
    _root_.Equiv.prodCongr
      ((_root_.Equiv.arrowCongr (ofMarksTotalBEquiv P.B (fun _ c b => b = c) x)
        (_root_.Equiv.refl U)).trans (_root_.Equiv.funUnique {b : P.B x.1 // b = x.2} U))
      (_root_.Equiv.arrowCongr (ofMarksUnmarkedBEquiv P.B (fun _ c b => b = c) x)
        (_root_.Equiv.refl V))).trans
    ⟨fun y => (y.2.1, ⟨y.1, y.2.2⟩), fun y => ⟨y.2.1, y.1, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩

@[simp]
theorem markedObjSingleEquiv_apply_fst {U : Type u} {V : Type v}
    (x : MarkedObj (single P) U V) :
    (markedObjSingleEquiv P U V x).1 = x.2.1 ⟨x.1.2, ⟨rfl⟩⟩ :=
  rfl

@[simp]
theorem markedObjSingleEquiv_apply_snd_fst {U : Type u} {V : Type v}
    (x : MarkedObj (single P) U V) : (markedObjSingleEquiv P U V x).2.1 = x.1 :=
  rfl

/-- The context holds the values at the unmarked directions. -/
theorem markedObjSingleEquiv_apply_snd_snd {U : Type u} {V : Type v}
    (x : MarkedObj (single P) U V) (b : (unmarked (single P)).B x.1) :
    (markedObjSingleEquiv P U V x).2.2 ((unmarkedSingleEquiv P).equivB x.1 b) = x.2.2 b :=
  rfl

/-! ## Marking twice -/

/-- Mark with `S`, then mark the unmarked directions with `T`. A mark of the result is a mark of
`S` or a mark of `T`. -/
def andThen (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{max uA uC, uB, uC', uD'} (unmarked S)) :
    Display.{uA, uB, max uC uC', max uD uD'} P where
  position a := Σ c : S.position a, T.position ⟨a, c⟩
  direction a c b :=
    S.direction a c.1 b ⊕
      (Σ' h : IsEmpty (S.direction a c.1 b), T.direction ⟨a, c.1⟩ c.2 ⟨b, h⟩)

/-- After marking twice, the unmarked directions are those of the second marking. -/
def unmarkedAndThenEquiv (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{max uA uC, uB, uC', uD'} (unmarked S)) :
    unmarked (andThen S T) ≃ₚ unmarked T where
  equivA := (_root_.Equiv.sigmaAssoc fun a c => T.position ⟨a, c⟩).symm
  equivB x :=
    (_root_.Equiv.subtypeEquivRight fun b =>
      (⟨fun hE => ⟨(isEmpty_sum.1 hE).1,
          ⟨fun d => (isEmpty_sum.1 hE).2.false ⟨(isEmpty_sum.1 hE).1, d⟩⟩⟩,
        fun ⟨hS, hT⟩ => isEmpty_sum.2 ⟨hS, ⟨fun d => hT.false d.2⟩⟩⟩ :
        IsEmpty ((andThen S T).direction x.1 x.2 b) ↔
          ∃ h : IsEmpty (S.direction x.1 x.2.1 b),
            IsEmpty (T.direction ⟨x.1, x.2.1⟩ x.2.2 ⟨b, h⟩))).trans
      (_root_.Equiv.subtypeSubtypeEquivSubtypeExists
        (fun b : P.B x.1 => IsEmpty (S.direction x.1 x.2.1 b))
        fun b' => IsEmpty (T.direction ⟨x.1, x.2.1⟩ x.2.2 b')).symm

@[simp]
theorem unmarkedAndThenEquiv_equivA (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{max uA uC, uB, uC', uD'} (unmarked S)) (a : P.A) (c : S.position a)
    (d : T.position ⟨a, c⟩) :
    (unmarkedAndThenEquiv S T).equivA ⟨a, ⟨c, d⟩⟩ = ⟨⟨a, c⟩, d⟩ :=
  rfl

@[simp]
theorem coe_coe_unmarkedAndThenEquiv_equivB (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{max uA uC, uB, uC', uD'} (unmarked S)) (x : (unmarked (andThen S T)).A)
    (b : (unmarked (andThen S T)).B x) :
    (((unmarkedAndThenEquiv S T).equivB x b).val).val = b.val :=
  rfl

/-- Two ordered marks on different directions: one mark, then one among the rest. -/
def twoOrdered (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  andThen (single P) (single (unmarked (single P)))

/-- The unmarked half of two ordered marks is the second derivative. -/
def unmarkedTwoOrderedEquiv (P : PFunctor.{uA, uB}) :
    unmarked (twoOrdered P) ≃ₚ derivative (derivative P) :=
  ((unmarkedAndThenEquiv (single P) (single (unmarked (single P)))).trans
    (unmarkedSingleEquiv (unmarked (single P)))).trans
    (Equiv.derivativeCongr (unmarkedSingleEquiv P))

/-- On positions, the first mark is the first hole and the second mark is the second hole. -/
theorem unmarkedTwoOrderedEquiv_equivA (P : PFunctor.{uA, uB}) (a : P.A) (first : P.B a)
    (second : (unmarked (single P)).B ⟨a, first⟩) :
    (unmarkedTwoOrderedEquiv P).equivA ⟨a, ⟨first, second⟩⟩ =
      ⟨⟨a, first⟩, (unmarkedSingleEquiv P).equivB ⟨a, first⟩ second⟩ :=
  rfl

/-- On directions, the equivalence keeps the direction of `P`. -/
theorem coe_coe_unmarkedTwoOrderedEquiv_equivB (P : PFunctor.{uA, uB})
    (x : (unmarked (twoOrdered P)).A) (b : (unmarked (twoOrdered P)).B x) :
    (((unmarkedTwoOrderedEquiv P).equivB x b).val).val = b.val :=
  rfl

end Display

end PFunctor

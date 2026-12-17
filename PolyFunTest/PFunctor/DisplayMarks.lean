/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Display.Marks

/-!
# Marks on directions: regression tests

These examples evaluate the displays of `PolyFun.PFunctor.Display.Marks` on a polynomial functor
with three directions at each position. They state which directions each configuration leaves
unmarked, and where the equivalences with the derivative send closed terms.

Examples here fail under each of these changes to `PolyFun.PFunctor.Display.Marks`:

* a `sample` that marks the set of the directions in the list, with one mark each;
* a `subsetsOfCard` that marks the complement of the set;
* an `atMostOne` that marks the directions other than the chosen one.
-/

@[expose] public section

namespace PFunctor.DisplayMarksTest

open PFunctor.Display

/-- Two positions, three directions at each. -/
abbrev P : PFunctor.{0, 0} := monomial Bool (Fin 3)

/-! ## One mark -/

/-- The mark at `1` leaves the directions `0` and `2`. -/
example (b : (unmarked (single P)).B ⟨true, (1 : Fin 3)⟩) : b.val = 0 ∨ b.val = 2 :=
  (by decide : ∀ b : Fin 3, b ≠ 1 → b = 0 ∨ b = 2) b.val fun h => b.property.false ⟨h⟩

/-- The direction `2`, as an unmarked direction of the mark at `1`. -/
def two : (unmarked (single P)).B ⟨true, (1 : Fin 3)⟩ :=
  ⟨2, ⟨fun h => absurd h.down (by decide)⟩⟩

/-- The derivative has the same position, and the direction `2` away from the hole `1`. -/
example : (unmarkedSingleEquiv P).equivA ⟨true, (1 : Fin 3)⟩ = ⟨true, (1 : Fin 3)⟩ :=
  rfl

example : ((unmarkedSingleEquiv P).equivB ⟨true, (1 : Fin 3)⟩ two).val = 2 :=
  rfl

/-! ## A layer with one mark -/

/-- A layer with the mark at `1`: a string at the mark and a number at each other direction. -/
def marked : MarkedObj (single P) String ℕ :=
  ⟨⟨true, (1 : Fin 3)⟩, fun _ => "mark", fun b => 10 * (b.val.val + 1)⟩

example : (markedObjSingleEquiv P String ℕ marked).1 = "mark" :=
  rfl

example : (markedObjSingleEquiv P String ℕ marked).2.1 = ⟨true, (1 : Fin 3)⟩ :=
  rfl

example : (markedObjSingleEquiv P String ℕ marked).2.2 ⟨(2 : Fin 3), by decide⟩ = 30 :=
  rfl

/-- The same layer with a number at the mark. -/
def markedNat : MarkedObj (single P) ℕ ℕ :=
  ⟨⟨true, (1 : Fin 3)⟩, fun _ => 20, fun b => 10 * (b.val.val + 1)⟩

/-- Plugging the value at the mark into the context gives the layer `10`, `20`, `30`. -/
example (i : Fin 3) :
    ((markedObjSingleEquiv P ℕ ℕ markedNat).2.plug (markedObjSingleEquiv P ℕ ℕ markedNat).1).snd i =
      10 * (i.val + 1) := by
  revert i
  decide

/-! ## Two ordered marks -/

/-- The second mark `1`, as an unmarked direction of the first mark `0`. -/
def second : (unmarked (single P)).B ⟨true, (0 : Fin 3)⟩ :=
  ⟨1, ⟨fun h => absurd h.down (by decide)⟩⟩

/-- The marks `0` and then `1` leave the direction `2`. -/
example (b : (unmarked (twoOrdered P)).B ⟨true, ⟨(0 : Fin 3), second⟩⟩) : b.val = 2 := by
  obtain ⟨b, hb⟩ := b
  have h0 : b ≠ 0 := fun h => hb.false (.inl ⟨h⟩)
  have h1 : b ≠ 1 := fun h => hb.false (.inr ⟨⟨fun d => h0 d.down⟩, ⟨Subtype.ext h⟩⟩)
  exact (by decide : ∀ b : Fin 3, b ≠ 0 → b ≠ 1 → b = 2) b h0 h1

/-- In the second derivative, the first hole is the first mark and the second hole is the second
mark. -/
example :
    (unmarkedTwoOrderedEquiv P).equivA ⟨true, ⟨(0 : Fin 3), second⟩⟩ =
      ⟨⟨true, (0 : Fin 3)⟩, ⟨(1 : Fin 3), by decide⟩⟩ :=
  rfl

/-! ## Families -/

/-- With every direction marked, no direction is unmarked. -/
example (x : (unmarked (all P)).A) : IsEmpty ((unmarked (all P)).B x) :=
  ⟨fun b => b.property.false ⟨⟩⟩

/-- With no mark, every direction is unmarked. -/
example (b : Fin 3) : (unmarked (atMostOne P)).B ⟨true, none⟩ :=
  ⟨b, ⟨fun h => nomatch h.down⟩⟩

/-- The set `{0, 2}` marks `0` and leaves `1`. -/
def pair : (subsetsOfCard (P := P) fun _ => 2).position true :=
  ⟨{0, 2}, by decide⟩

example : Nonempty ((subsetsOfCard (P := P) fun _ => 2).direction true pair 0) :=
  ⟨⟨by decide⟩⟩

example : IsEmpty ((subsetsOfCard (P := P) fun _ => 2).direction true pair 1) :=
  ⟨fun h => absurd h.down (by decide)⟩

/-- In the list `0`, `1`, `0`, the direction `0` carries two marks and `2` carries none. -/
example :
    Fintype.card {i : Fin 3 // (![0, 1, 0] : Fin 3 → Fin 3) i = 0} = 2 ∧
      (sample P).direction true ⟨3, ![0, 1, 0]⟩ 0 =
        {i : Fin 3 // (![0, 1, 0] : Fin 3 → Fin 3) i = 0} :=
  ⟨by decide, rfl⟩

example : IsEmpty ((sample P).direction true ⟨3, ![0, 1, 0]⟩ 2) :=
  ⟨fun i => absurd i.property ((by decide : ∀ i : Fin 3, (![0, 1, 0] : Fin 3 → Fin 3) i ≠ 2) i.val)⟩

end PFunctor.DisplayMarksTest

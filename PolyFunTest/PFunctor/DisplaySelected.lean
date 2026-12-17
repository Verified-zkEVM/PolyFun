/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.WP.Selected

/-!
# Selected trees: regression tests

One program asks twice and returns the two answers, each one of three. The examples build
selected trees over it for four displays, read their leaves, and evaluate the equivalences with
paths, cursors and functions on paths. The last section folds the game reading of a display over
the program: a tree with two answers at every node and different answers at every leaf exists,
and a tree with three answers at every node does not.

The examples of the game reading fail if the body of `PFunctor.Display.toOpSpec` is hidden.
-/

@[expose] public section

namespace PFunctor.DisplaySelectedTest

open PFunctor.Display PFunctor.FreeM

/-- One position, three directions. -/
abbrev P : PFunctor.{0, 0} := monomial Unit (Fin 3)

/-- What is left after the first answer: ask again and return both answers. -/
def askSecond (first : Fin 3) : FreeM P (Fin 3 × Fin 3) :=
  FreeM.liftBind () fun second => pure (first, second)

/-- Ask twice and return the two answers. -/
def askTwice : FreeM P (Fin 3 × Fin 3) :=
  FreeM.liftBind () askSecond

/-! ## Two answers at every node -/

/-- The tree with first answers `0` and `2`, and second answers `0` and `1` below each. -/
def pairs : Selected (subsetsOfCard (P := P) fun _ => 2) (fun _ => PUnit.{1}) askTwice :=
  ⟨⟨{0, 2}, by decide⟩, fun _ _ => ⟨⟨{0, 1}, by decide⟩, fun _ _ => ⟨⟨⟩⟩⟩⟩

/-- Every leaf of `pairs` returns a first answer other than `1` and a second other than `2`. -/
example (l : Selected.Leaf _ _ askTwice pairs) :
    (output askTwice (Selected.Leaf.path _ _ askTwice pairs l)).1 ≠ 1 ∧
      (output askTwice (Selected.Leaf.path _ _ askTwice pairs l)).2 ≠ 2 := by
  obtain ⟨b, ⟨hb⟩, b', ⟨hb'⟩, _⟩ := l
  refine ⟨fun (h : b = 1) => ?_, fun (h : b' = 2) => ?_⟩
  · subst h
    exact absurd hb (by decide)
  · subst h
    exact absurd hb' (by decide)

/-- The leaf at the answers `2` and `1` follows the path `2`, `1`. -/
example :
    Selected.Leaf.path _ _ askTwice pairs ⟨2, ⟨by decide⟩, 1, ⟨by decide⟩, ⟨⟩⟩ =
      (⟨(2 : Fin 3), ⟨(1 : Fin 3), ⟨⟩⟩⟩ : Path askTwice) :=
  rfl

/-! ## One mark at every node -/

/-- The tree that marks `2` and then `1`. -/
def one : Selected (single P) (fun _ => PUnit.{1}) askTwice :=
  ⟨(2 : Fin 3), fun _ _ => ⟨(1 : Fin 3), fun _ _ => ⟨⟨⟩⟩⟩⟩

example : Selected.pathEquiv askTwice one = (⟨(2 : Fin 3), ⟨(1 : Fin 3), ⟨⟩⟩⟩ : Path askTwice) :=
  rfl

/-! ## At most one mark at every node -/

/-- The tree that marks `2` and then stops. -/
def stopAfterOne : Selected (atMostOne P) (fun _ => PUnit.{1}) askTwice :=
  ⟨some (2 : Fin 3), fun _ _ => ⟨none, fun _ h => nomatch h.down⟩⟩

example : (Selected.cursorEquiv askTwice stopAfterOne).length = 1 :=
  rfl

example : (Selected.cursorEquiv askTwice stopAfterOne).residual = askSecond 2 :=
  rfl

/-- The root cursor is the tree with no mark. -/
example : ((Selected.cursorEquiv askTwice).symm (Cursor.root askTwice)).1 = none :=
  rfl

/-! ## Every direction marked -/

/-- The tree that holds the sum of the two answers at each leaf. -/
def sums : Selected (all P) (fun _ => ℕ) askTwice :=
  ⟨⟨⟩, fun b _ => ⟨⟨⟩, fun b' _ => ⟨b.val + b'.val⟩⟩⟩

example : Selected.allEquiv (fun _ => ℕ) askTwice sums ⟨(2 : Fin 3), ⟨(1 : Fin 3), ⟨⟩⟩⟩ = 3 :=
  rfl

/-! ## Programs in sequence -/

/-- `askTwice` as a bind: ask once, then ask again. -/
def askOnce : FreeM P (Fin 3) :=
  FreeM.liftBind () fun first => pure first

example : askOnce.bind askSecond = askTwice :=
  rfl

/-- Across the bind, `pairs` keeps its configuration at the root. -/
example :
    (Selected.bindEquiv (subsetsOfCard (P := P) fun _ => 2) (fun _ => PUnit.{1}) askSecond askOnce
      pairs).1 = pairs.1 :=
  rfl

/-- `askTwice` as an append whose second program reads the path of the first. -/
example : FreeM.append askOnce (fun p => askSecond (output askOnce p)) = askTwice :=
  rfl

example :
    (Selected.appendEquiv (subsetsOfCard (P := P) fun _ => 2) (fun _ => PUnit.{1}) askOnce
      (fun p => askSecond (output askOnce p)) pairs).1 = pairs.1 :=
  rfl

/-! ## The game reading -/

/-- A tree with two answers at every node exists whose leaves return two different answers. -/
example : askTwice.wpFold (subsetsOfCard (P := P) fun _ => 2).toOpSpec fun x => x.1 ≠ x.2 :=
  ⟨⟨{0, 1}, by decide⟩, fun b _ =>
    ⟨⟨Finset.univ.erase b, by simp⟩, fun _ ⟨⟨hb'⟩⟩ => (Finset.ne_of_mem_erase hb').symm⟩⟩

/-- No tree with three answers at every node has two different answers at every leaf. -/
example :
    ¬ askTwice.wpFold (subsetsOfCard (P := P) fun _ => 3).toOpSpec fun x => x.1 ≠ x.2 := by
  rintro ⟨⟨c, hc⟩, h⟩
  have hc' : c = Finset.univ := Finset.eq_univ_of_card c (by simpa using hc)
  obtain ⟨⟨c', hc'⟩, h'⟩ := h 0 ⟨⟨hc' ▸ Finset.mem_univ _⟩⟩
  have hc'' : c' = Finset.univ := Finset.eq_univ_of_card c' (by simpa using hc')
  exact h' 0 ⟨⟨hc'' ▸ Finset.mem_univ _⟩⟩ rfl

/-- The same statement through selected trees: `pairs` does not have different answers at every
leaf, since it has the leaf `0`, `0`. -/
example :
    ¬ ∀ l : Selected.Leaf _ _ askTwice pairs,
      (output askTwice (Selected.Leaf.path _ _ askTwice pairs l)).1 ≠
        (output askTwice (Selected.Leaf.path _ _ askTwice pairs l)).2 :=
  fun h => h ⟨0, ⟨by decide⟩, 0, ⟨by decide⟩, ⟨⟩⟩ rfl

/-- The demonic and angelic folds are the game readings of `all` and `single`. -/
example (post : Fin 3 × Fin 3 → Prop) :
    askTwice.wpFold (OpSpec.demonic P) post ↔
      Nonempty (Selected (all P) (fun x => PLift (post x)) askTwice) := by
  rw [← toOpSpec_all]
  exact wpFold_toOpSpec_iff _ _ _

example (post : Fin 3 × Fin 3 → Prop) :
    askTwice.wpFold (OpSpec.angelic P) post ↔
      Nonempty (Selected (single P) (fun x => PLift (post x)) askTwice) := by
  rw [← toOpSpec_single]
  exact wpFold_toOpSpec_iff _ _ _

end PFunctor.DisplaySelectedTest

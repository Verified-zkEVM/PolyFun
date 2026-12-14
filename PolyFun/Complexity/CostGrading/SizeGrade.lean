/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.Complexity.CostGrading.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Size-relative grades

A size-relative grade is a pair of a time function, with values in an ordered cost type `ω`, and
an output-size function of the input size, added by `(t, s) + (t', s') = (t + t' ∘ s, s' ∘ s)`, a
monoid. This is the sum by which the sized contracts `CostWithin.comp` and `OutputWithin.comp`
compose. The grades are ordered pointwise, and addition is monotone on both sides. They grade the
category of sized types. A constant grade does not grade an unbounded scan. On types of size at
most `B`, a size-relative grade `g` gives the constant grade `g.time B`. This change of model is
not oplax for any `B` and not lax for any `B + 1`.

## Main definitions

* `Complexity.SizeGrade`: a size-relative grade over a cost type, with its sum and its pointwise
  order.
* `Complexity.SizedTy`: types with a size of their elements, and functions with a step count.
* `Complexity.sizeGrading`, `Complexity.constGrading`: the size-relative and the constant
  grading of `SizedTy`.
* `Complexity.evalAt`: the change of model that evaluates a size-relative grade at a bound on
  the sizes.

## Main statements

* `Complexity.SizedTy.scan_sized`, `Complexity.SizedTy.scan_not_const`: reading a bit string
  has a size-relative grade and no constant grade.
* `Complexity.no_sizeToConst`: no change of model over the identity functor goes from the
  size-relative grading to the constant grading.

## Provenance

The declarations of this module are taken from CatCrypt-core
(https://github.com/spitters/CatCrypt-core),
`CatCryptCore/Crypto/CostDoubleSize.lean` at commit
`6055c8d3c9d950c2af7c9abadcd62f062d5e8a01`, Copyright (c) 2026 CatCrypt Contributors, released
under the MIT license; the notice is reproduced in `LICENSES/CatCrypt-MIT.txt`.
The instances `AddLeftMono` and `AddRightMono` are added, and over a partially ordered cost type
the order of grades is a partial order. CatCrypt-core's time bounds are
natural numbers; here they take values in an ordered cost type `ω`.
-/

@[expose] public section

namespace Complexity

open CategoryTheory

universe w

/-- A size-relative grade over the cost type `ω`: a bound on the time, with values in `ω`, and
a bound on the size of the output, both monotone functions of the size of the input. -/
@[ext]
structure SizeGrade (ω : Type w) [Preorder ω] where
  /-- The time bound at an input size. -/
  time : ℕ → ω
  /-- The bound on the output size at an input size. -/
  size : ℕ → ℕ
  /-- The time bound is monotone. -/
  time_mono : Monotone time
  /-- The size bound is monotone. -/
  size_mono : Monotone size

namespace SizeGrade

variable {ω : Type w}

section Add

variable [Preorder ω]

/-- The zero grade: no time, and the output size equal to the input size. -/
instance [Zero ω] : Zero (SizeGrade ω) := ⟨⟨fun _ => 0, _root_.id, monotone_const, monotone_id⟩⟩

/-- Sequencing: the second time bound is read at the output size of the first. -/
instance [Add ω] [AddLeftMono ω] [AddRightMono ω] : Add (SizeGrade ω) :=
  ⟨fun a b => ⟨fun n => a.time n + b.time (a.size n), fun n => b.size (a.size n),
    fun _ _ h => add_le_add (a.time_mono h) (b.time_mono (a.size_mono h)),
    fun _ _ h => b.size_mono (a.size_mono h)⟩⟩

/-- The zero grade takes no time. -/
@[simp]
theorem zero_time [Zero ω] (n : ℕ) : (0 : SizeGrade ω).time n = 0 :=
  rfl

/-- The zero grade keeps the size. -/
@[simp]
theorem zero_size [Zero ω] (n : ℕ) : (0 : SizeGrade ω).size n = n :=
  rfl

/-- The time of a sum: the second time bound is read at the output size of the first. -/
@[simp]
theorem add_time [Add ω] [AddLeftMono ω] [AddRightMono ω] (a b : SizeGrade ω) (n : ℕ) :
    (a + b).time n = a.time n + b.time (a.size n) :=
  rfl

/-- The output size of a sum is the composite of the output sizes. -/
@[simp]
theorem add_size [Add ω] [AddLeftMono ω] [AddRightMono ω] (a b : SizeGrade ω) (n : ℕ) :
    (a + b).size n = b.size (a.size n) :=
  rfl

/-- The size-relative grades under sequencing. -/
instance [AddMonoid ω] [AddLeftMono ω] [AddRightMono ω] : AddMonoid (SizeGrade ω) where
  add_assoc a b c := by
    ext n
    · simp [add_assoc]
    · simp
  zero_add a := by
    ext n
    · simp
    · simp
  add_zero a := by
    ext n
    · simp
    · simp
  nsmul := nsmulRec

end Add

section Order

variable [Preorder ω]

/-- The pointwise order, in the time and in the size. -/
instance : Preorder (SizeGrade ω) where
  le a b := (∀ n, a.time n ≤ b.time n) ∧ ∀ n, a.size n ≤ b.size n
  le_refl a := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans a b c h h' := ⟨fun n => (h.1 n).trans (h'.1 n), fun n => (h.2 n).trans (h'.2 n)⟩

/-- The order of grades is pointwise in the time and in the size. -/
theorem le_def {g g' : SizeGrade ω} :
    g ≤ g' ↔ (∀ n, g.time n ≤ g'.time n) ∧ ∀ n, g.size n ≤ g'.size n :=
  Iff.rfl

/-- Over a partially ordered cost type the pointwise order is a partial order. -/
instance {ω : Type w} [PartialOrder ω] : PartialOrder (SizeGrade ω) where
  le_antisymm _ _ h h' := SizeGrade.ext (funext fun n => le_antisymm (h.1 n) (h'.1 n))
    (funext fun n => le_antisymm (h.2 n) (h'.2 n))

variable [Add ω] [AddLeftMono ω] [AddRightMono ω]

/-- Adding a grade on the left is monotone. -/
instance : AddLeftMono (SizeGrade ω) :=
  ⟨fun g _ _ h => le_def.2 ⟨fun n => add_le_add le_rfl ((le_def.1 h).1 (g.size n)),
    fun n => (le_def.1 h).2 (g.size n)⟩⟩

/-- Adding a grade on the right is monotone: the time and size bounds of the right summand are
monotone. -/
instance : AddRightMono (SizeGrade ω) :=
  ⟨fun g _ _ h => le_def.2 ⟨fun n => add_le_add ((le_def.1 h).1 n)
    (g.time_mono ((le_def.1 h).2 n)), fun n => g.size_mono ((le_def.1 h).2 n)⟩⟩

end Order

end SizeGrade

/-- A type with a size of its elements. -/
structure SizedTy where
  /-- The elements. -/
  carrier : Type
  /-- The size of an element. -/
  size : carrier → ℕ

/-- Functions with a step count: the count of a composite is the sum of the counts. -/
instance : Category SizedTy where
  Hom X Y := X.carrier → ℕ × Y.carrier
  id _ := fun x => (0, x)
  comp f g := fun x => ((f x).1 + (g (f x).2).1, (g (f x).2).2)
  id_comp f := by
    funext x
    simp
  comp_id f := by
    funext x
    simp
  assoc f g h := by
    funext x
    simp [Nat.add_assoc]

/-- The size-relative grading: an arrow has the grade `g` when its step count at an input of
size `n` is at most `g.time n` and its output has size at most `g.size n`. The second clause is
the output-size bound; the composition law uses it to read the time bound of the second arrow. -/
def sizeGrading : CostGrading SizedTy (SizeGrade ℕ) where
  Costed {X Y} f g := ∀ x, (f x).1 ≤ g.time (X.size x) ∧ Y.size (f x).2 ≤ g.size (X.size x)
  unit := 0
  overhead := 0
  mono h hle x := ⟨(h x).1.trans (hle.1 _), (h x).2.trans (hle.2 _)⟩
  id_mem X x := ⟨Nat.zero_le _, le_rfl⟩
  comp_mem {X Y Z f f' g g'} hf hg x := by
    obtain ⟨h1, h2⟩ := hf x
    obtain ⟨h3, h4⟩ := hg (f x).2
    have h5 := g'.time_mono h2
    have h6 := g'.size_mono h2
    constructor
    · change (f x).1 + (f' (f x).2).1 ≤ g.time (X.size x) + g'.time (g.size (X.size x)) + 0
      omega
    · exact h4.trans h6

/-- The constant grading: an arrow has the grade `n` when its step count is at most `n` at
every input. -/
def constGrading : CostGrading SizedTy ℕ where
  Costed f n := ∀ x, (f x).1 ≤ n
  unit := 0
  overhead := 0
  mono h hle x := (h x).trans hle
  id_mem _ _ := le_rfl
  comp_mem {X Y Z f f' g g'} hf hg x := by
    have h1 := hf x
    have h2 := hg (f x).2
    change (f x).1 + (f' (f x).2).1 ≤ g + g' + 0
    omega

namespace SizedTy

/-- The bit strings with their length. -/
def bitStrings : SizedTy := ⟨List Bool, List.length⟩

/-- Reading a bit string: the identity at a step count equal to the length. -/
def scan : bitStrings ⟶ bitStrings := fun l => (l.length, l)

/-- Reading a bit string has the size-relative grade (identity, identity). -/
theorem scan_sized : sizeGrading.Costed scan ⟨_root_.id, _root_.id, monotone_id, monotone_id⟩ :=
  fun _ => ⟨le_rfl, le_rfl⟩

/-- Reading a bit string has no constant grade. -/
theorem scan_not_const : ¬ constGrading.wide scan := by
  rintro ⟨n, h⟩
  have := h (List.replicate (n + 1) true)
  simp [scan] at this

end SizedTy

/-- No change of model over the identity functor goes from the size-relative grading to the
constant grading. -/
theorem no_sizeToConst (Φ : GradingHom sizeGrading constGrading) : Φ.F ≠ 𝟭 SizedTy := by
  intro h
  have h1 := Φ.map_costed SizedTy.scan_sized
  rw [h] at h1
  exact SizedTy.scan_not_const ⟨_, h1⟩

/-- The types whose elements have size at most `B`. -/
def SizedTy.bdd (B : ℕ) : ObjectProperty SizedTy := fun X => ∀ x, X.size x ≤ B

/-- **Evaluation at a bound on the sizes.** On the types of size at most `B`, a size-relative
grade `g` gives the constant grade `g.time B`.

It is not oplax for any `B`: a first grade with output size `B + 1` followed by a linear time
costs `B + 1` in the second step after evaluation of the composite and `B` after evaluation of
the steps. It is not lax for any `B + 1`: a first grade with output size `0` followed by a linear
time costs `0` in the second step after evaluation of the composite and `B + 1` after evaluation
of the steps. -/
def evalAt (B : ℕ) : GradingHom (sizeGrading.comap (SizedTy.bdd B).ι) constGrading where
  F := (SizedTy.bdd B).ι
  φ g := g.time B
  mono _ _ h := h.1 B
  map_costed {X _ _ g} h x := ((h x).1).trans (g.time_mono (X.property x))

end Complexity

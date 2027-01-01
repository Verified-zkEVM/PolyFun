/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Context
public import PolyFunTest.PFunctor.FreeContext

/-!
# The fold through a one-hole context: regression tests

The fixture is the program and the cursor of `PolyFunTest/PFunctor/FreeContext.lean`. The cursor
takes answer `one` and then answer `true`, and the leaves beside it return `0`, `200` and `10`.

The first examples read its context under two specifications on `ℕ`. Under the sum of the
answers the reading adds the three leaves beside the cursor to the value at the hole. Under the
maximum of the answers the reading is not affine. The next examples run the context as a
program. The last examples take the answer measures of a handler with one fixed answer to each
request: the reach of the context is `1` when the handler follows the cursor and `0` when it
leaves it.

The values depend on the programs beside the hole as well as on the hole. The sum reading adds
their leaves, and `Context.withHole` returns their outputs. `Context.reach` multiplies the
masses of the answers taken, and of no others.
-/

@[expose] public section

namespace PFunctor.FreeM.ContextFoldExamples

open PFunctor.FreeM.ContextExamples MeasureTheory

/-- The sum of the continuation over the answers. -/
def sumSpec : OpSpec I ℕ
  | true, k => k .zero + k .one + k .two
  | false, k => k true + k false

/-- The maximum of the continuation over the answers. -/
def maxSpec : OpSpec I ℕ
  | true, k => max (k .zero) (max (k .one) (k .two))
  | false, k => max (k true) (k false)

/-! ## The reading of a context -/

/-! Under the sum, the context adds `0 + 10 + 200` to the value at the hole. -/

example : Context.wpFold sumSpec spine.toContext id 7 = 217 := by decide

example : Context.wpFold sumSpec spine.toContext id 0 = 210 := by decide

/-! The fold of the plugged program is the reading at the fold of the program at the hole. The
program at the hole asks `false` once more and returns `3` or `4`. -/

/-- A program to put at the hole. -/
def atHole : FreeM I ℕ :=
  .liftBind false fun b => .pure (if b then 3 else 4)

example : wpFold sumSpec atHole id = 7 := by decide

example : wpFold sumSpec (Context.plug spine.toContext atHole) id = 217 := by decide

example :
    wpFold sumSpec (Context.plug spine.toContext atHole) id =
      Context.wpFold sumSpec spine.toContext id (wpFold sumSpec atHole id) :=
  wpFold_plug sumSpec spine.toContext atHole id

/-! The fold of the fixture is the reading of the cursor's context at the leaf `11`. -/

example : wpFold sumSpec program id = 221 := by decide

example : Context.wpFold sumSpec spine.toContext id 11 = wpFold sumSpec program id :=
  Cursor.Spine.wpFold_toContext sumSpec spine id

/-! Under the maximum the reading is the larger of the value at the hole and `200`. -/

example : Context.wpFold maxSpec spine.toContext id 7 = 200 := by decide

example : Context.wpFold maxSpec spine.toContext id 500 = 500 := by decide

/-! ## A context as a program -/

/-- Run a program with a handler that gives one fixed answer to each request. -/
def runTo {β : Type} (pick : (a : I.A) → I.B a) : FreeM I β → β
  | .pure x => x
  | .liftBind a next => runTo pick (next (pick a))

/-! The run through both answers taken ends at the hole. A run that leaves the context returns
the leaf it reaches. -/

example : runTo (pick .one true) (Context.withHole spine.toContext) = none := by decide

example : runTo (pick .one false) (Context.withHole spine.toContext) = some 10 := by decide

example : runTo (pick .two true) (Context.withHole spine.toContext) = some 200 := by decide

/-! ## The reach of a context -/

instance : ∀ a, MeasurableSpace (I.B a) := fun _ => ⊤

/-- The answer measures of the handler `pick t b`: a point mass at its answer. -/
noncomputable def diracOf (t : Three) (b : Bool) : (a : I.A) → Measure (I.B a) :=
  fun a => Measure.dirac (pick t b a)

/-- The reach of the cursor's context is the mass of answer `one` at the first request times
the mass of answer `true` at the second. -/
theorem reach_spine (ν : (a : I.A) → Measure (I.B a)) :
    Context.reach ν spine.toContext = ν true {Three.one} * ν false {true} := by
  have h : spine.toContext =
      [⟨⟨true, Three.one⟩, fun b => rootNext b.val⟩, ⟨⟨false, true⟩, fun b => innerNext b.val⟩] :=
    rfl
  rw [h, Context.reach_cons (P := I), Context.reach_cons (P := I), Context.reach_nil (P := I),
    mul_one]
  rfl

/-! The handler that follows the cursor reaches the hole with mass `1`, and a handler that
leaves the cursor at either step reaches it with mass `0`. -/

example : Context.reach (diracOf .one true) spine.toContext = 1 := by
  simp [reach_spine, diracOf, pick, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]

example : Context.reach (diracOf .one false) spine.toContext = 0 := by
  simp [reach_spine, diracOf, pick, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]

example : Context.reach (diracOf .two true) spine.toContext = 0 := by
  simp [reach_spine, diracOf, pick, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]

end PFunctor.FreeM.ContextFoldExamples

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor.Stopping

/-!
# Stopping rules on closed programs

One program with two calls of the same operation and a call of another between them. The examples
run it to three rules, cut one of its paths at each, and check the results by evaluation.
-/

@[expose] public section

open PFunctor PFunctor.FreeM

namespace PolyFunTest.FreeCursorStopping

/-- Two operations whose answer types differ. -/
inductive Op
  | noise
  | target
  deriving DecidableEq

/-- `noise` answers with a tag and `target` with a bit. -/
abbrev Answer : Op → Type
  | .noise => Fin 2
  | .target => Bool

abbrev Query : PFunctor := ⟨Op, Answer⟩

/-- What is left after the first bit and the tag: ask `target` again and return the two bits. -/
def secondTarget (first : Bool) : FreeM Query (Bool × Bool) :=
  FreeM.liftBind Op.target fun second => pure (first, second)

/-- What is left after the first bit: ask `noise`, then `target` again. -/
def afterFirst (first : Bool) : FreeM Query (Bool × Bool) :=
  FreeM.liftBind Op.noise fun _ => secondTarget first

/-- Ask `target`, then `noise`, then `target` again, and return the two bits. -/
def twoTargets : FreeM Query (Bool × Bool) :=
  FreeM.liftBind Op.target afterFirst

/-- The run with answers `true`, `1`, `false`. -/
def path : Path twoTargets := ⟨true, ⟨(1 : Fin 2), ⟨false, ⟨⟩⟩⟩⟩

/-- The prefix `1` of what is left after the first bit `true`. -/
def afterTag : Cursor (afterFirst true) :=
  Cursor.down (P := Query) (a := Op.noise) (next := fun _ => secondTarget true) (1 : Fin 2)
    (Cursor.root (secondTarget true))

/-- The prefix `true`, `1` of `path`. -/
def beforeSecond : Cursor twoTargets :=
  Cursor.down (P := Query) (a := Op.target) (next := afterFirst) true afterTag

/-! ## Before a call of `target` -/

/-- Call `0` of `target` is the root: nothing is asked. -/
example : takeUntil twoTargets (Cursor.atCall Op.target 0) = pure (Cursor.root twoTargets) :=
  rfl

/-- `path` reaches call `1` of `target` after two answers, and the second bit is left. -/
example :
    Path.cut twoTargets (Cursor.atCall Op.target 1) path =
      ⟨beforeSecond, (⟨false, ⟨⟩⟩ : Path (secondTarget true))⟩ :=
  rfl

example : (Path.cut twoTargets (Cursor.atCall Op.target 1) path).1.length = 2 := by
  decide +kernel

/-- There is no call `2` of `target`: the path runs to its end. -/
example : (Path.cut twoTargets (Cursor.atCall Op.target 2) path).1.length = 3 := by
  decide +kernel

/-! ## A rule on the length of the prefix -/

/-- Stopping after one answer leaves the two other answers. -/
example :
    (Path.cut twoTargets (fun cursor => decide (cursor.length = 1)) path).1.length = 1 := by
  decide +kernel

/-! ## A rule that never holds -/

/-- A rule that never holds runs the program to its end. -/
example : (Path.cut twoTargets (fun _ => false) path).1.length = 3 :=
  rfl

/-- A rule that holds at the root asks nothing. -/
example : takeUntil twoTargets (fun _ => true) = pure (Cursor.root twoTargets) :=
  rfl

/-! ## Cutting loses nothing -/

example : (Path.cut twoTargets (Cursor.atCall Op.target 1) path).toPath = path :=
  Path.toPath_cut _ _ _

/-- Rerunning what is left after the cut keeps the prefix `true`, `1` in both paths. -/
example (second : Bool) :
    Path.Forked.snd (program := twoTargets)
        ⟨beforeSecond, (⟨false, ⟨⟩⟩ : Path (secondTarget true)),
          (⟨second, ⟨⟩⟩ : Path (secondTarget true))⟩ =
      (⟨true, ⟨(1 : Fin 2), ⟨second, ⟨⟩⟩⟩⟩ : Path twoTargets) :=
  rfl

end PolyFunTest.FreeCursorStopping

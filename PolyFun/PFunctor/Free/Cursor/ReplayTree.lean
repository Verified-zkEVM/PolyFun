/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Occurrence

/-!
# Finite replay trees with source execution paths

A replay tree records a finite family of runs of one program that share prefixes. A leaf holds
a complete path. A branch holds an occurrence context (`PFunctor.FreeM.Cursor.Occurrence`, defined
in `PolyFun/PFunctor/Free/Cursor/Occurrence.lean`), a list of answers to the call at that
occurrence, and one subtree for the rest of the program after each answer. A replay tree thus
describes a program run several times from the same points with different answers.

Each leaf address reconstructs a path of the original program. The definition does
not fix how answers are chosen, which runs are kept, or how many answers a branch has. A branch
may have no answers, and two leaf addresses may reconstruct the same path when their answers
coincide.

## Main definitions

* `PFunctor.FreeM.Cursor.ReplayTree`: a finite tree of runs of a program that share occurrence
  prefixes.
* `PFunctor.FreeM.Cursor.ReplayTree.Leaf`: the address of one leaf.
* `PFunctor.FreeM.Cursor.ReplayTree.Leaf.path`: the path of the original program that a leaf
  reconstructs, and `PFunctor.FreeM.Cursor.ReplayTree.Leaf.result` its output.

## Main statements

* `PFunctor.FreeM.Cursor.ReplayTree.Leaf.output_path`: the output of a reconstructed path is the
  result at the leaf.
* `PFunctor.FreeM.Cursor.ReplayTree.Leaf.trace_path_branch`: below a branch, the trace of a
  reconstructed path is the prefix before the occurrence, then the selected answer, then the
  trace of the subtree's path.
-/

public section

universe uA uB v

namespace PFunctor.FreeM.Cursor

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- A finite tree of runs of `program` that share occurrence prefixes. A branch answers one
occurrence with `arity` answers, given by `answers`, and continues with one subtree per answer. -/
inductive ReplayTree : (program : FreeM P α) → Type (max uA uB v) where
  /-- One complete run, given by its path. -/
  | leaf {program} (path : Path program) : ReplayTree program
  /-- Stop at `occurrence`, answer its call with each of `answers`, and continue in
  `children i` on the rest of the program after `answers i`. -/
  | branch {program} {target : P.A} {ordinal : Nat}
      (occurrence : Occurrence target program ordinal) (arity : Nat)
      (answers : Fin arity → P.B target)
      (children : (i : Fin arity) → ReplayTree (occurrence.resume (answers i))) :
      ReplayTree program

namespace ReplayTree

/-- An address selecting one realized leaf of a replay tree. -/
inductive Leaf : {program : FreeM P α} → ReplayTree program → Type (max uA uB v) where
  | leaf {program} {path : Path program} : Leaf (.leaf path)
  | branch {program} {target : P.A} {ordinal : Nat}
      {occurrence : Occurrence target program ordinal} {arity : Nat}
      {answers : Fin arity → P.B target}
      {children : (i : Fin arity) → ReplayTree (occurrence.resume (answers i))}
      (i : Fin arity) (tail : Leaf (children i)) :
      Leaf (.branch occurrence arity answers children)

/-- Reconstruct the source path of a selected replay leaf. -/
@[expose]
def Leaf.path : {program : FreeM P α} → {tree : ReplayTree program} →
    Leaf tree → Path program
  | _, .leaf path, .leaf => path
  | _, .branch occurrence _ answers _, .branch i tail =>
      occurrence.plug (answers i) tail.path

/-- The result stored at a leaf, before reconstructing its surrounding prefixes. -/
@[expose]
def Leaf.result : {program : FreeM P α} → {tree : ReplayTree program} → Leaf tree → α
  | program, .leaf path, .leaf => output program path
  | _, .branch _ _ _ _, .branch _ tail => tail.result

/-- Reconstructing prefixes preserves the selected leaf's output. -/
@[simp]
theorem Leaf.output_path {program : FreeM P α} {tree : ReplayTree program}
    (leaf : Leaf tree) : output program leaf.path = leaf.result := by
  induction leaf with
  | leaf => rfl
  | branch i tail ih => simpa only [Leaf.path, Occurrence.output_plug, Leaf.result] using ih

/-- Every branch keeps precisely the prefix preceding its selected occurrence. -/
theorem Leaf.trace_path_branch {program : FreeM P α} {target : P.A} {ordinal : Nat}
    (occurrence : Occurrence target program ordinal) (arity : Nat)
    (answers : Fin arity → P.B target)
    (children : (i : Fin arity) → ReplayTree (occurrence.resume (answers i)))
    (i : Fin arity) (tail : Leaf (children i)) :
    Path.trace program (Leaf.path (tree := .branch occurrence arity answers children)
      (.branch i tail)) = occurrence.before *
        (FreeMonoid.of (α := P.Idx) ⟨target, answers i⟩ * Path.trace _ tail.path) :=
  occurrence.trace_plug (answers i) tail.path

end ReplayTree
end PFunctor.FreeM.Cursor

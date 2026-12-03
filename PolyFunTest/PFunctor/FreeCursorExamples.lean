/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Free.Cursor

/-!
# Cursors into a dependent free program

The program's answer type depends on its command. The examples check that the cursor type keeps
three universes independent, that cursor operations compute on concrete cursors, and that `simp`
converts terminal cursors and paths both ways and normalizes composite cursors.
-/

@[expose] public section

universe uA uB v

namespace PFunctor.FreeM.CursorExamples

/-- Cursor construction keeps all three relevant universes independent. -/
example {P : PFunctor.{uA, uB}} {α : Type v} (program : FreeM P α) :
    Cursor program :=
  Cursor.root program

inductive Command
  | choose
  | select (wide : Bool)
  deriving DecidableEq, Repr

/-- The answer type genuinely depends on the command. -/
def Answer : Command → Type
  | .choose => Bool
  | .select true => Fin 2
  | .select false => PUnit

def Interface : PFunctor where
  A := Command
  B := Answer

def afterIndex (index : Fin 2) : FreeM Interface Nat :=
  .liftBind (.select false) fun _ => .pure (10 + index.val)

def afterChoice : Bool → FreeM Interface Nat
  | false => .pure 7
  | true => .liftBind (.select true) afterIndex

def program : FreeM Interface Nat :=
  .liftBind .choose afterChoice

def selectedIndex : Fin 2 := ⟨1, by omega⟩

/-- An internal cursor stops after choosing the nontrivial dependent branch. -/
def internal : Cursor program :=
  Cursor.down true (Cursor.root (afterChoice true))

/-- A second edge selects an answer within the `Fin 2` branch. -/
def indexEdge : Cursor.Edge internal.residual :=
  Cursor.Edge.down selectedIndex

def afterIndexCursor : Cursor program :=
  internal.comp indexEdge.toCursor

/-- The final edge has the distinct answer type `PUnit`. -/
def unitEdge : Cursor.Edge afterIndexCursor.residual :=
  Cursor.Edge.down PUnit.unit

def trueLeaf : Cursor program :=
  afterIndexCursor.comp unitEdge.toCursor

/- Lean 4.33: the examples below unfold this file's worked cursor data at
implicit transparency. -/
attribute [local implicit_reducible] Interface Answer afterIndex afterChoice program
  internal indexEdge afterIndexCursor unitEdge trueLeaf

def truePath : Path program :=
  ⟨true, selectedIndex, PUnit.unit, ⟨⟩⟩

def falsePath : Path program :=
  ⟨false, ⟨⟩⟩

def trueTerminal : Cursor.Terminal program :=
  Cursor.terminalOfPath program truePath

def falseTerminal : Cursor.Terminal program :=
  Cursor.terminalOfPath program falsePath

/-! `simp` turns a path into its terminal cursor and back, and unfolding `terminalEquivPath` gives
`pathOfTerminal`. These examples fail if `simp` can no longer make these conversions or the
equivalence gets another forward map. -/

/-- The two paths end at different leaves, so their terminal cursors return different values. -/
example : trueTerminal.output ≠ falseTerminal.output := by decide

example : Cursor.pathOfTerminal trueTerminal = truePath := by simp [trueTerminal]

example : Cursor.terminalOfPath program (Cursor.pathOfTerminal trueTerminal) =
    trueTerminal := by simp

example {P : PFunctor.{uA, uB}} {α : Type v} {x : FreeM P α} (t : Cursor.Terminal x) :
    Cursor.terminalEquivPath x t = Cursor.pathOfTerminal t := by
  simp [Cursor.terminalEquivPath]

/-! These witnesses elaborate only if `comp` and `Edge.toCursor` compute on concrete cursors, and
`Extends.refl` reduces to the root cursor by `rfl`. They fail if any of these stops reducing. -/

/-- The witness retains the continuation, rather than merely comparing lengths. -/
def extendsInternal : Cursor.Extends internal trueLeaf where
  continuation := indexEdge.toCursor.comp unitEdge.toCursor
  comp_eq := rfl

/-- A separate witness records that the extension is exactly one edge. -/
def extendsInternalByOne : Cursor.ExtendsByOne internal afterIndexCursor where
  edge := indexEdge
  comp_eq := rfl

/-- The final edge supplies a second one-edge extension witness. -/
def extendsAfterIndexByOne : Cursor.ExtendsByOne afterIndexCursor trueLeaf where
  edge := unitEdge
  comp_eq := rfl

/-- One-edge witnesses compose through the general extension relation. -/
def extendsInternalComposed : Cursor.Extends internal trueLeaf :=
  extendsInternalByOne.toExtends.trans extendsAfterIndexByOne.toExtends

example : (Cursor.Extends.refl internal).continuation =
    Cursor.root internal.residual := rfl

/-!
## Composite cursors under `simp`

`simp` alone reassociates a composite of abstract cursors and normalizes its length and trace.
Each example first checks that `simp` fails without the lemma it needs, then closes the goal.
-/

section CompositeCursors

variable {P : PFunctor.{uA, uB}} {α : Type v} {x : FreeM P α} (c : Cursor x)
  (d : Cursor c.residual) (e : Cursor d.residual)

example : (c.comp d).comp e = c.comp (d.comp e) := by
  fail_if_success simp [-Cursor.comp_assoc]
  simp

example : ((c.comp d).comp e).length = c.length + (d.length + e.length) := by
  fail_if_success (simp [-Cursor.length_comp]; done)
  simp

example : ((c.comp d).comp e).trace = c.trace * (d.trace * e.trace) := by
  fail_if_success (simp [-Cursor.trace_comp]; done)
  simp

end CompositeCursors

/-- The descent clause is needed: the root alone has length zero, but not every cursor. -/
example : ¬ ∀ cursor : Cursor program, cursor.length = 0 := fun h =>
  absurd ((Cursor.forall_liftBind_iff.1 h).2 true (Cursor.root _)) (by simp)

end PFunctor.FreeM.CursorExamples

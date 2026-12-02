/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Free.Cursor

/-! # Cursor examples for dependent free polynomial programs -/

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

def truePath : Path program :=
  ⟨true, selectedIndex, PUnit.unit, ⟨⟩⟩

def trueTerminal : Cursor.Terminal program :=
  Cursor.terminalOfPath program truePath

example : Cursor.pathOfTerminal trueTerminal = truePath := by simp [trueTerminal]

example : Cursor.terminalOfPath program (Cursor.pathOfTerminal trueTerminal) =
    trueTerminal := by simp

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

end PFunctor.FreeM.CursorExamples

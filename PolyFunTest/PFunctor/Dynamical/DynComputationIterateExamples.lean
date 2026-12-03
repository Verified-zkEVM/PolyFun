/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation.Charge
public import PolyFun.PFunctor.Dynamical.DynComputation.Iterate

/-! # Runs as iterations of one step: boundary cases -/

@[expose] public section

open PFunctor

namespace PFunctor.DynSystem.DynComputation.IterateExamples

abbrev branchP : PFunctor := Bool y^ Bool

/-- Answer `false` returns after one call; answer `true` makes a second call first. -/
def branchProgram (_ : Unit) : FreeM branchP Nat :=
  FreeM.liftBind false fun answer : Bool =>
    if answer then FreeM.liftBind false fun _ => pure 0 else pure 1

def branchMachine : DynComputation branchP Unit Nat :=
  ofFreeM branchProgram

def answerFalse : Handler Id branchP where
  toFun _ := false

def answerTrue : Handler Id branchP where
  toFun _ := true

/-- Only the answer `false` is allowed. -/
def onlyFalse (_ : branchP.A) (answer : branchP.B false) : Prop :=
  answer = false

/-! ## The hypotheses of `Implements.map_some_liftM_eq_iterateM`

Along the allowed answers the machine returns within one round, and with a handler that gives
only allowed answers one step gives the handled program. The other two examples show that each
hypothesis is needed. With zero steps (`n < k`) the run stops at the first call. With a handler
that gives the disallowed answer `true`, one step stops at the second call. In both cases the
iteration differs from the handled program. -/

example : branchMachine.ResolvesInUnder onlyFalse 1 (branchMachine.init ()) := by
  refine ((implements_ofFreeM branchProgram).resolvesInUnder_init_iff onlyFalse 1 ()).mpr ?_
  simp only [branchProgram, FreeM.costUnder_liftBind]
  simp [onlyFalse]

example : branchMachine.result? <$>
    Nat.iterateM 1 (branchMachine.stutterStep answerFalse) (branchMachine.init ()) =
      (some <$> (branchProgram ()).liftM answerFalse : Id (Option Nat)) := rfl

example : Id.run (branchMachine.result? <$>
    Nat.iterateM 0 (branchMachine.stutterStep answerFalse) (branchMachine.init ())) ≠
      Id.run (some <$> (branchProgram ()).liftM answerFalse) := by
  decide

example : Id.run (branchMachine.result? <$>
    Nat.iterateM 1 (branchMachine.stutterStep answerTrue) (branchMachine.init ())) ≠
      Id.run (some <$> (branchProgram ()).liftM answerTrue) := by
  decide

end PFunctor.DynSystem.DynComputation.IterateExamples

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle

public import PolyFunFrontier.Realizability.Adequacy.Oracle

/-!
# The converse of machine adequacy over a word oracle

`PolyRun.isOraclePPTOn`, in `PolyFunFrontier/Realizability/Adequacy/Oracle.lean`, gives
`IsOraclePPTOn` for the program that a polynomial run over cslib-frontier's word oracle interface
implements. The run reaches the oracle through `WordAccess`, draws only fair bits and reads a
bounded prefix of each reply. This module states the converse, `IsOraclePPTOn.exists_polyRun`:
every `IsOraclePPTOn` program has the same interaction law as a program implemented by such a run.

The converse is open: it is stated with `sorry`. Warnings are errors in this package, so this module
does not build until the converse is proved. It is kept apart from the proved direction so that
`PolyFunFrontier/Realizability/Adequacy/Oracle.lean` and the tests that import it build.
-/

public section

open Turing.MultiTapeTM

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {α β : Type} {Operation : Type} [DecidableEq Operation]

/-- Every strict oracle PPT program has the interaction law of a program implemented by a
polynomial run with standard oracle access, fair coins and bounded reply prefixes. -/
theorem _root_.Cslib.Probability.IsOraclePPTOn.exists_polyRun [Finite Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → WordOracleComp Operation β}
    (_h : IsOraclePPTOn input output program) :
    ∃ (bd : Boundary multiTapePolyTime (wordInterface Operation) α β)
      (run : PolyRun multiTapePolyTime bd fun _ _ => True) (_access : WordAccess bd)
      (limit : α → ℕ) (program' : α → WordOracleComp Operation β),
      bd.input = input ∧ bd.out = output ∧ run.UsesFairCoins ∧
      ComputableInPolyTime limit bd.input encUnary ∧ run.ReadsReplyPrefix limit ∧
      run.machine.Implements program' ∧
      ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (program' a) s =
          ProbOracleComp.runWith oracle (program a) s := by
  sorry

end PFunctor.DynSystem.DynComputation

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

public import PolyFunFrontier.Realizability.Adequacy
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Machine adequacy for polynomial runs over a word oracle

cslib-frontier's word oracle programs draw uniform numbers and call external operations on words.
This module states machine adequacy in both directions for `PolyRun`s over that interface,
`DynComputation.wordInterface`, at `StepClass.multiTapePolyTime`.

* `PolyRun.isOraclePPTOn`: a run over the word oracle interface that samples fair bits and reads a
  polynomially bounded prefix of each reply gives `IsOraclePPTOn` for the program it implements.
* `IsOraclePPTOn.exists_polyRun`: every `IsOraclePPTOn` program has the same interaction law as a
  program implemented by such a run.

The theorems are open: each is stated with `sorry`. The closed case, a run against a strict PPT
handler, is `PolyRun.isPPTOn` in `PolyFunFrontier/Realizability/Adequacy.lean`, which also lists
the failures that the hypotheses of `PolyRun` block.

The oracle hypotheses block two further failures:

* `WordAccess` excludes a position encoding from which the oracle request cannot be computed;
* `ReadsReplyPrefix` excludes reading an arbitrarily long reply.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {α β : Type}

/-- The interface of cslib-frontier's word oracle programs: `Sum.inl n` draws uniformly from
`Fin (n + 1)`, and `Sum.inr (op, w)` calls the external operation `op` on the word `w`. -/
abbrev wordInterface (Operation : Type) : PFunctor.{0, 0} :=
  ⟨ℕ ⊕ (Operation × List Bool), probOracleSpec fun _ : Operation × List Bool => List Bool⟩

variable {Operation : Type} [DecidableEq Operation]

/-- Standard access to the word oracle interface at a boundary: a position decodes in polynomial
time to cslib-frontier's request form, and a reply or a fair bit encodes back as an answer. -/
structure WordAccess (bd : Boundary multiTapePolyTime (wordInterface Operation) α β) where
  /-- The encoding of operations. -/
  operation : Operation ↪ List Bool
  /-- A position decodes to a draw size or a request. -/
  request : ComputableInPolyTime (fun position : (wordInterface Operation).A => position) bd.pos
    (encSum encUnary (encPair operation encBits))
  /-- A request with its reply encodes as an answer. -/
  reply : ComputableInPolyTime
    (fun call : (Operation × List Bool) × List Bool =>
      (⟨Sum.inr call.1, call.2⟩ : (wordInterface Operation).Idx))
    (encPair (encPair operation encBits) encBits) bd.idx
  /-- A fair bit encodes as the answer to a draw from `Fin 2`. -/
  coin : ComputableInPolyTime
    (fun bit : Bool => (⟨Sum.inl 1, cond bit 1 0⟩ : (wordInterface Operation).Idx))
    encBool bd.idx

variable {bd : Boundary multiTapePolyTime (wordInterface Operation) α β}

/-- Every draw on a run is a fair bit. -/
def PolyRun.UsesFairCoins (run : PolyRun multiTapePolyTime bd fun _ _ => True) : Prop :=
  ∀ input reached n, run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) reached →
    run.machine.head reached = Sum.inr (Sum.inl n) → n = 1

/-- Each transition on a run reads at most `limit input` bits of a reply: replies with the same
prefix of that length lead to the same state. -/
def PolyRun.ReadsReplyPrefix (run : PolyRun multiTapePolyTime bd fun _ _ => True)
    (limit : α → ℕ) : Prop :=
  ∀ input reached, run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) reached →
    ∀ (call : Operation × List Bool) (reply : List Bool),
      run.machine.update? (reached, ⟨Sum.inr call, reply⟩) =
        run.machine.update? (reached, ⟨Sum.inr call, reply.take (limit input)⟩)

/-- A polynomial run over the word oracle interface is strict oracle PPT. -/
theorem PolyRun.isOraclePPTOn [Finite Operation]
    (run : PolyRun multiTapePolyTime bd fun _ _ => True) (_access : WordAccess bd)
    (_hcoins : run.UsesFairCoins) {limit : α → ℕ}
    (_hlimit : ComputableInPolyTime limit bd.input encUnary)
    (_hprefix : run.ReadsReplyPrefix limit)
    {program : α → WordOracleComp Operation β} (_himplements : run.machine.Implements program) :
    IsOraclePPTOn bd.input bd.out program := by
  sorry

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
        ProbOracleComp.runWith oracle (program' a) s = ProbOracleComp.runWith oracle (program a) s := by
  sorry

end PFunctor.DynSystem.DynComputation

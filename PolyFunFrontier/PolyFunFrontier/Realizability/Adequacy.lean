/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module
-- frontier: CslibFrontier.Computability.Probabilistic.PPT
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.Realizability.PolyRun
public import PolyFunFrontier.Realizability.MultiTape
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

/-!
# Machine adequacy for polynomial runs

A `PolyRun` at `StepClass.multiTapePolyTime` is a machine whose step maps are computed in
polynomial time by deterministic multi-tape machines, whose allowed runs take polynomially many
rounds, and whose reachable states have polynomially bounded encodings. This module states that such
a machine, run against a certified handler or an external word oracle, is a uniform probabilistic
polynomial-time program in cslib-frontier's sense, and conversely.

* `PolyRun.isPPTOn`: a closed run whose handler is strict PPT at the boundary encodings gives
  `IsPPTOn` for the handled program it implements.
* `PolyRun.isOraclePPTOn`: a run over the word oracle interface that samples fair bits and reads a
  polynomially bounded prefix of each reply gives `IsOraclePPTOn` for the program it implements.
* `IsOraclePPTOn.exists_polyRun`: every `IsOraclePPTOn` program has the same interaction law as a
  program implemented by such a run.

The theorems are open: each is stated with `sorry`, and the step-class instances below leave their
admissibility proofs open.

Each hypothesis blocks a known failure:

* the realization pins `init`, so no advice enters the initial state;
* `rounds_poly` excludes a loop of exponentially many free steps;
* `space_le` excludes a value that doubles each round, which per-step admissibility allows;
* the handler certificate in `PolyRun.isPPTOn` excludes a non-dyadic sampler;
* `WordAccess` excludes a position encoding from which the oracle request cannot be computed;
* `ReadsReplyPrefix` excludes reading an arbitrarily long reply.
-/

@[expose] public section

open Turing.MultiTapeTM

universe u

namespace PFunctor.StepClass

/-! ## Sums, options and sizes of encoded values -/

/-- Sum representations use Frontier's tagged encoding. -/
instance multiTapePolyTime.instHasSum : multiTapePolyTime.{0}.HasSum where
  sum := encSum
  inl_mem := ComputableInPolyTime.sumInl
  inr_mem := ComputableInPolyTime.sumInr
  elim_mem := sorry

/-- Optional values use Frontier's option encoding. -/
instance multiTapePolyTime.instHasOption : multiTapePolyTime.{0}.HasOption where
  option := encOption
  omap_mem := sorry
  none_mem := sorry
  obindCtx_mem := sorry
  some_mem := sorry

/-- The size of a value is the length of its encoding, the measure in Frontier's clocks. -/
instance multiTapePolyTime.instHasSize : multiTapePolyTime.{u}.HasSize where
  size encode value := (encode value).length

end PFunctor.StepClass

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

/-! ## Closed runs -/

variable {p : PFunctor.{0, 0}} [DecidableEq p.A] {α β : Type}

/-- A polynomial run against a strict PPT handler is strict PPT.

The answers a run must cover are those the handler can return. The handler is certified at the
boundary's position and index encodings, which is what the machine writes and reads. -/
theorem PolyRun.isPPTOn {bd : Boundary multiTapePolyTime p α β}
    (handler : Handler ProbComp p)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position)
    (run : PolyRun multiTapePolyTime bd fun position answer =>
      answer ∈ (ProbComp.eval (handler position)).support)
    {program : α → FreeM p β} (himplements : run.machine.Implements program) :
    IsPPTOn bd.input bd.out fun input => (program input).liftM handler := by
  sorry

/-! ## Runs against an external word oracle -/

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

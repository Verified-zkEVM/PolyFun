/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.OracleDerivation
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle adequacy for a derived hash chain

The program `chain` follows a hash chain through the word oracle with one operation: from a start
word it calls the oracle `count` times, each time on the current word, and keeps as many bits of
the reply as the word has. The count is in unary and the program makes no draws.

Its derivation is the counted loop rule `IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime`
over the call rule, under the replies that are at most as long as the word of their call
(`replyBounded`). `IsPolyRealizableWithSilentOn.isOraclePPTOn_of_replyBounded` then makes the
program strict oracle PPT: the loop's silent calls become discarded fair bits, and each reply is
cut to the length of its word, which the program does anyway (`chain_mapLens_truncLens`). No
machine, encoding of a state or space bound appears.

The example fails if the oracle adequacy of derivations comes to need a hypothesis that a loop
over oracle calls cannot meet, or if its conclusion stops naming the program with its replies cut.
-/

public section

namespace PolyFunFrontierTest.OracleDerivation

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-- The word oracle interface with one operation. -/
abbrev Word := wordOracle Unit

/-- One link: call the oracle on the word and keep as many bits of the reply as the word has. -/
@[expose] def link (word : List Bool) : Word.FreeM (List Bool) := do
  let reply ← FreeM.lift (P := Word) (Sum.inr ((), word))
  return reply.take word.length

/-- `count` links from the start word. -/
@[expose] def chain (input : ℕ × List Bool) : FunctionOracleComp Unit (List Bool) :=
  Nat.iterateM input.1 link input.2

/-- A reply is bounded by the length of the word of its call. -/
def bound (call : Unit × List Bool) : ℕ := call.2.length

/-- The standard boundary, with the count in unary and the start word as input. -/
abbrev boundary : Boundary StepClass.multiTapePolyTime Word (ℕ × List Bool) (List Bool) :=
  wordBoundary encUnit (encProd encUnary encBits) encBits

theorem hfst : ComputableInPolyTime (fun index : Word.Idx => index.1) boundary.idx boundary.pos :=
  wordBoundary.computableInPolyTime_fst encUnit (encProd encUnary encBits) encBits

/-- The answer of a link, read from its index: the reply to a call, cut to the length of the
word. -/
def linkAnswer (pair : List Bool × Word.Idx) : List Bool :=
  (wordIndex pair.2).elim (fun _ => []) fun reply => reply.2.take pair.1.length

/-- One link, derived by the call rule under bounded replies. -/
theorem link_isPolyRealizableOn :
    IsPolyRealizableOn StepClass.multiTapePolyTime (boundary.withInput encBits)
      (replyBounded bound) Set.univ link := by
  have hanswer : ComputableInPolyTime linkAnswer (encProd encBits (wordIndexEncoding encUnit))
      encBits := by
    have hflat : ComputableInPolyTime
        (fun pair : List Bool × ((ℕ × ℕ) ⊕ ((Unit × List Bool) × List Bool)) =>
          pair.2.elim (fun _ => []) fun reply => reply.2.take pair.1.length)
        (encProd encBits (wordIndexWordEncoding encUnit)) encBits := by
      polytime
    exact hflat.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.of_eq (f := wordIndex) fun _ => rfl).comp
        (ComputableInPolyTime.snd _ _)))
  have hquery : ComputableInPolyTime (fun word : List Bool => (Sum.inr ((), word) : Word.A))
      encBits (encSum encUnary (encProd encUnit encBits)) := by
    polytime
  exact isPolyRealizableOn_call (bd := boundary.withInput encBits) (allows := replyBounded bound)
    (s := Set.univ) (query := fun word => Sum.inr ((), word)) (answer := linkAnswer)
    hquery hanswer (Lens.isAdmissible_id_multiTapePolyTime _ hfst)
    ⟨fun word => word.length, (StepClass.isPolyBounded_size (C := StepClass.multiTapePolyTime)
      encBits), fun word _ reply _ => List.length_take_le _ _⟩

/-- The chain, derived by the counted loop rule over the link. The invariant keeps the current
word no longer than the start word. -/
theorem chain_isPolyRealizableWithSilentOn :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime boundary.withSilent
      (replyBounded bound) Set.univ chain := by
  refine IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime hfst
    (step := fun _ word => link word)
    ((link_isPolyRealizableOn.withSilent hfst).precomp
      (StepClass.HasProd.snd_mem (C := StepClass.multiTapePolyTime) (encProd encUnary encBits)
        encBits))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (fun input word _ => word.length ≤ input.2.length) (fun _ _ => le_rfl)
    (fun _ _ _ _ _ _ => Set.mem_univ _) ?_
    ⟨fun input => input.2.length, StepClass.Hom.isPolyBounded_size
      (C := StepClass.multiTapePolyTime) (ComputableInPolyTime.snd encUnary encBits),
      fun _ _ _ _ _ hword => hword⟩
  intro input _ word _ _ hword
  simp only [link, FreeM.wpFold_bind, FreeM.wpFold_lift, FreeM.wpFold_pure]
  exact fun reply _ => (List.length_take_le _ _).trans hword

/-- The chain makes no draws. -/
theorem chain_callsIn (input : ℕ × List Bool) : (chain input).CallsIn fairPositions := by
  obtain ⟨count, word⟩ := input
  change (Nat.iterateM count link word).CallsIn fairPositions
  induction count generalizing word with
  | zero => trivial
  | succ count ih =>
      rw [Nat.iterateM_succ_bind]
      exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ => ih _⟩

/-- Cutting each reply to the length of its word changes nothing: each link does it already. -/
theorem chain_mapLens_truncLens (input : ℕ × List Bool) :
    (chain input).mapLens (truncLens bound) = chain input := by
  obtain ⟨count, word⟩ := input
  change (Nat.iterateM count link word).mapLens (truncLens bound) = Nat.iterateM count link word
  induction count generalizing word with
  | zero => rfl
  | succ count ih =>
      rw [Nat.iterateM_succ_bind, FreeM.mapLens_bind']
      change FreeM.liftBind (P := Word) (Sum.inr ((), word)) (fun reply : List Bool =>
          ((FreeM.pure ((reply.take word.length).take word.length)).bind fun next =>
            (Nat.iterateM count link next).mapLens (truncLens bound))) =
        FreeM.liftBind (P := Word) (Sum.inr ((), word)) fun reply : List Bool =>
          Nat.iterateM count link (reply.take word.length)
      simp only [List.take_take, min_self]
      exact congrArg _ (funext fun reply => ih _)

/-- The chain is strict oracle PPT, from its derivation. -/
theorem chain_isOraclePPTOn : IsOraclePPTOn (encProd encUnary encBits) encBits chain := by
  have h := chain_isPolyRealizableWithSilentOn.isOraclePPTOn_of_replyBounded
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)) chain_callsIn
  simpa only [chain_mapLens_truncLens] using h

end PolyFunFrontierTest.OracleDerivation

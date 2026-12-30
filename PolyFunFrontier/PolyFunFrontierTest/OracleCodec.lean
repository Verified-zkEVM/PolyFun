/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.OracleCodec
public import PolyFunFrontierTest.OracleDerivation
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle adequacy for a typed hash chain

The program `chain` follows a hash chain through a typed oracle: a query is a word, and the reply
to a word is a word no longer than it (`Reply`). The reply type depends on the query, and bounds
each reply, so the derivation needs no bound on the answers: it runs under every answer of the
typed interface.

A codec presents the typed oracle to cslib-frontier's word oracle: the request of a word is the
word on the one operation, and a word reply decodes to its prefix of the query's length.
`IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec` makes the lowered program strict oracle PPT,
from the derivation over the typed interface and three polynomial-time facts about the codec. The
lowered program is the word-oracle chain of `PolyFunFrontierTest.OracleDerivation`
(`chain_mapLens_ofCodec`), and against the word oracle the codec presents for a typed oracle it
runs as the typed chain (`runWith_wordOracle_chain`).

The example fails if typed oracle adequacy comes to need a bound on the typed answers, if the lens
of a codec stops lowering a typed program to the word program it describes, or if the lowered
program stops running as the typed one.
-/

public section

namespace PolyFunFrontierTest.OracleCodec

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-- The reply to a word: a word no longer than it. -/
abbrev Reply (word : List Bool) : Type := {reply : List Bool // reply.length ≤ word.length}

/-- The typed interface: draws, and a call on a word that replies with a `Reply`. -/
abbrev Typed := probOracle Reply

/-- The codec of the typed oracle on the one operation: the request of a word is the word, and a
reply is encoded as itself. -/
def codec : OracleCodec Unit (List Bool) Reply where
  encodeQuery word := ((), word)
  decodeQuery request := some request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, request⟩ word
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := ⟨Subtype.val, Subtype.val_injective⟩

/-- A word reply is read up to the length of its query. -/
def cap (word : List Bool) : ℕ := word.length

/-- A word reply decodes to its prefix of the query's length. -/
def dec (word : List Bool) (reply : List Bool) : Reply word :=
  ⟨reply.take word.length, List.length_take_le _ _⟩

/-- One link: call the oracle on the word and keep its reply. -/
def link (word : List Bool) : Typed.FreeM (List Bool) := do
  let reply ← FreeM.lift (P := Typed) (Sum.inr word)
  return reply.val

/-- `count` links from the start word. -/
def chain (input : ℕ × List Bool) : ProbOracleComp Reply (List Bool) :=
  Nat.iterateM input.1 link input.2

/-- The typed boundary, with the count in unary and the start word as input. -/
abbrev boundary : Boundary StepClass.multiTapePolyTime Typed (ℕ × List Bool) (List Bool) :=
  typedBoundary codec encBits (encProd encUnary encBits) encBits

theorem hfst : ComputableInPolyTime (fun index : Typed.Idx => index.1) boundary.idx
    boundary.pos :=
  typedBoundary.computableInPolyTime_fst codec encBits (encProd encUnary encBits) encBits

/-- The answer of a link, read from its index: the encoded reply to a call. -/
def linkAnswer (pair : List Bool × Typed.Idx) : List Bool :=
  (typedIndex codec pair.2).elim (fun _ => []) fun reply => reply.2

/-- One link, derived by the call rule under every answer. -/
theorem link_isPolyRealizableOn :
    IsPolyRealizableOn StepClass.multiTapePolyTime (boundary.withInput encBits)
      (fun _ _ => True) Set.univ link := by
  have hanswer : ComputableInPolyTime linkAnswer
      (encProd encBits (typedIndexEncoding codec encBits)) encBits := by
    have hflat : ComputableInPolyTime
        (fun pair : List Bool × ((ℕ × ℕ) ⊕ (List Bool × List Bool)) =>
          pair.2.elim (fun _ => []) fun reply => reply.2)
        (encProd encBits (typedIndexWordEncoding encBits)) encBits := by
      polytime
    exact hflat.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.of_eq (f := typedIndex codec) fun _ => rfl).comp
        (ComputableInPolyTime.snd _ _)))
  have hquery : ComputableInPolyTime (fun word : List Bool => (Sum.inr word : Typed.A))
      encBits (encSum encUnary encBits) := by
    polytime
  exact isPolyRealizableOn_call (bd := boundary.withInput encBits) (allows := fun _ _ => True)
    (s := Set.univ) (query := fun word => Sum.inr word) (answer := linkAnswer)
    hquery hanswer (Lens.isAdmissible_id_multiTapePolyTime _ hfst)
    ⟨fun word => word.length, (StepClass.isPolyBounded_size (C := StepClass.multiTapePolyTime)
      encBits), fun word _ reply _ => reply.property⟩

/-- The chain, derived by the counted loop rule over the link. The invariant keeps the current
word no longer than the start word, which holds for every typed answer. -/
theorem chain_isPolyRealizableWithSilentOn :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime boundary.withSilent
      (fun _ _ => True) Set.univ chain := by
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
  exact fun reply _ => reply.property.trans hword

/-- The chain makes no draws. -/
theorem chain_callsIn (input : ℕ × List Bool) : (chain input).CallsIn fairPositions := by
  obtain ⟨count, word⟩ := input
  change (Nat.iterateM count link word).CallsIn fairPositions
  induction count generalizing word with
  | zero => trivial
  | succ count ih =>
      rw [Nat.iterateM_succ_bind]
      exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ => ih _⟩

/-- The re-encoded decoded reply is computed in polynomial time. -/
theorem reencode_computableInPolyTime :
    ComputableInPolyTime (reencode codec cap dec) (encProd encBits encBits) encBits := by
  have hflat : ComputableInPolyTime
      (fun x : List Bool × List Bool => (x.2.take x.1.length).take x.1.length)
      (encProd encBits encBits) encBits := by
    polytime
  exact hflat.of_enc_eq fun _ => rfl

/-- The chain, lowered along the codec, is strict oracle PPT, from its derivation over the typed
interface. -/
theorem chain_isOraclePPTOn :
    IsOraclePPTOn (encProd encUnary encBits) encBits fun input =>
      (chain input).mapLens (Lens.ofCodec codec cap dec) :=
  chain_isPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec (operation := encUnit)
    ((by polytime : ComputableInPolyTime (fun word : List Bool => ((), word)) encBits
      (encProd encUnit encBits)).of_enc_eq fun _ => rfl)
    ComputableInPolyTime.length_bits reencode_computableInPolyTime (fun _ _ => trivial)
    chain_callsIn

/-- Lowered along the codec, the typed chain is the word-oracle chain. -/
theorem chain_mapLens_ofCodec (input : ℕ × List Bool) :
    (chain input).mapLens (Lens.ofCodec codec cap dec) = OracleDerivation.chain input := by
  obtain ⟨count, word⟩ := input
  change (Nat.iterateM count link word).mapLens (Lens.ofCodec codec cap dec) =
    Nat.iterateM count OracleDerivation.link word
  induction count generalizing word with
  | zero => rfl
  | succ count ih =>
      rw [Nat.iterateM_succ_bind, Nat.iterateM_succ_bind, FreeM.mapLens_bind']
      refine congrArg (FreeM.liftBind (P := OracleDerivation.Word) (Sum.inr ((), word)))
        (funext fun (reply : List Bool) => ?_)
      change (Nat.iterateM count link ((reply.take word.length).take word.length)).mapLens
          (Lens.ofCodec codec cap dec) = Nat.iterateM count OracleDerivation.link
            (reply.take word.length)
      simp only [List.take_take, min_self]
      exact ih _

/-- Against the word oracle that the codec presents for a typed oracle, the lowered chain runs as
the typed chain. -/
theorem runWith_wordOracle_chain {State : Type}
    (oracle : (word : List Bool) → StateT State PMF (Reply word)) (input : ℕ × List Bool)
    (s : State) :
    ProbOracleComp.runWith (codec.functionOracle oracle)
        (((chain input).mapLens (Lens.ofCodec codec cap dec) :
          FunctionOracleComp Unit (List Bool))) s =
      ProbOracleComp.runWith oracle (chain input) s :=
  runWith_wordOracle_mapLens_ofCodec oracle (fun _ answer => answer.property)
    (fun _ answer => Subtype.ext (List.take_of_length_le answer.property)) (chain input) s

end PolyFunFrontierTest.OracleCodec

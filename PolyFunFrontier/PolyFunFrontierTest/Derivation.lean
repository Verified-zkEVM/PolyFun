/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontierTest.Adequacy
public import PolyFunFrontierTest.Loop
import CslibFrontier.Tactic.PPT

/-!
# Derivations that follow the program

The interface `Signature` has three requests written as an inductive type: a word request, a coin
and a second word request. `presentation` presents it by the three kinds of the indexed sum `Game`
of `PolyFunFrontierTest/Adequacy.lean`, and its handler answers each request with the procedure of
its kind. `SigmaAccess.of_equiv` carries what calls over `Game` need to `Signature`. The example
fails if it stops accepting an interface whose positions are an inductive type, or if its law
stops being the per-request law of the handler.

The program `source` asks the chooser at its input word, flips the coin, asks the guesser at the
chosen word and compares the guess with the coin. Its derivation follows the binds of the program:
one `IsPolyRealizableOn.bindWith` per bind, one `isPolyRealizableOn_handledCall` per call, each
given a polynomial-time payload map and a polynomial-time map on the input and the typed answer,
and `isPolyRealizableOn_ofFn` for the comparison. Each call after the first is derived on the
domain that `bindWith` asks for, which it unifies with. `IsPolyRealizableOn.isPPTOn` concludes
`IsPPTOn` of `source` handled by the handler. The example fails if the rules stop unifying with the
binds and calls of a program written in `do` notation, or if a rule comes to need a machine, an
encoding of the signature or a size bound.

The program `source` only binds and makes calls, so it also needs no derivation. Unfolding the
handler's fold (`FreeM.liftM_bind`, `FreeM.liftM_lift'`, `FreeM.liftM_pure`) and the handler's
equations (`runRequest`, the `change` step) leaves a program over the chooser, a fair bit and the
guesser, which cslib-frontier's `ppt` certifies from the two procedures' certificates. That example
fails if the unfolding stops reaching a plain program or `ppt` stops certifying it.

The program `search` walks a list of words and returns the first word at which the guesser answers
true. It is `List.findSomeM?` with a step that makes one call and no call between iterations.
`IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime` puts the calls between iterations on
the silent summand, and `IsPolyRealizableWithSilentOn.isPPTOn` concludes `IsPPTOn` of `search`
handled by the handler, with no silent call in sight. The example fails if the loop rule comes to
need a call in the program, or if the conclusion stops naming the program the user wrote.

The program `flips` flips the fair coin of `PolyFunFrontierTest/Adequacy.lean` `n` times, for a
count `n` in unary, and returns the parity of the flips. It is `Nat.iterateM` with a step that makes
one call and no call between iterations, the program of the counted loop of
`PolyFunFrontierTest/Loop.lean` without its ignored flips. The step is derived by
`isPolyRealizableOn_call`, moved to the silent summand by `IsPolyRealizableOn.withSilent` and given
the loop state by `IsPolyRealizableWithSilentOn.precomp`.
`IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime` takes a trivial invariant whose results
are single bits, and `IsPolyRealizableWithSilentOn.isPPTOn` concludes `IsPPTOn` of `flips` handled
by the fair coin. The example fails if the counted loop rule gains a hypothesis that these
encodings cannot meet together with the others.
-/

public section

namespace PolyFunFrontierTest.Derivation

open PolyFunFrontierTest.Adequacy
open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-! ## Requests written as an inductive type -/

/-- A request: choose at a word, flip the coin, or guess at a word. -/
inductive Request where
  | choose (word : List Bool)
  | coin
  | guess (word : List Bool)
  deriving DecidableEq

/-- `choose w` answers a word, `coin` answers a bit and `guess w` answers a bit. -/
abbrev Signature : PFunctor.{0, 0} := ⟨Request, fun
  | .choose _ => List Bool
  | .coin | .guess _ => Bool⟩

/-- The requests by kind and payload, with the same answers. -/
def presentation : Game ≃ₚ Signature where
  equivA :=
    { toFun := fun
        | ⟨.choose, word⟩ => .choose word
        | ⟨.coin, _⟩ => .coin
        | ⟨.guess, word⟩ => .guess word
      invFun := fun
        | .choose word => ⟨.choose, word⟩
        | .coin => ⟨.coin, ()⟩
        | .guess word => ⟨.guess, word⟩
      left_inv := by rintro ⟨_ | _ | _, _⟩ <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  equivB
    | ⟨.choose, _⟩ | ⟨.coin, _⟩ | ⟨.guess, _⟩ => Equiv.refl _

variable (chooser : List Bool → ProbComp (List Bool)) (guesser : List Bool → ProbComp Bool)

/-- The chooser answers `choose`, a fair bit answers `coin` and the guesser answers `guess`. -/
noncomputable def runRequest : Handler ProbComp Signature where
  toFun
    | .choose word => chooser word
    | .coin => ProbComp.uniform Bool
    | .guess word => guesser word

/-- Everything a call over `Signature` needs, once the chooser and the guesser are strict PPT. -/
theorem requestAccess (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    SigmaAccess presentation payloadEncoding answerEncoding (runRequest chooser guesser)
      (encOfEquiv presentation.equivA.symm positionEncoding)
      (encOfEquiv presentation.idxEquiv.symm indexEncoding) :=
  (sigmaAccess_gameHandler chooser guesser hchooser hguesser).of_equiv presentation _ fun
    | ⟨.choose, _⟩ | ⟨.coin, _⟩ | ⟨.guess, _⟩ => congrArg ProbComp.eval (id_map _).symm

/-- Words as input, and requests and answered requests through the presentation. -/
noncomputable abbrev boundary {β : Type} (out : β ↪ List Bool) :
    Boundary StepClass.multiTapePolyTime Signature (List Bool) β :=
  ⟨encBits, out, encOfEquiv presentation.equivA.symm positionEncoding,
    encOfEquiv presentation.idxEquiv.symm indexEncoding⟩

/-! ## Three calls -/

/-- Choose at the input word, flip the coin, guess at the chosen word, and compare the guess with
the coin. -/
def source (word : List Bool) : Signature.FreeM Bool := do
  let chosen ← FreeM.lift (P := Signature) (.choose word)
  let bit ← FreeM.lift (P := Signature) .coin
  let guess ← FreeM.lift (P := Signature) (.guess chosen)
  return bit == guess

/-- The program, handled by the handler, is strict PPT. The derivation makes one step per bind and
per call of the program. -/
theorem source_isPPTOn (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    IsPPTOn encBits encBool fun word => (source word).liftM (runRequest chooser guesser) := by
  have access := requestAccess chooser guesser hchooser hguesser
  refine IsPolyRealizableOn.isPPTOn (bd := boundary encBool) _ access.isPPTOn ?_
  -- Choose at the input word.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall (bd := boundary encBits)
    access Kind.choose (payload := id) .id' (ComputableInPolyTime.snd _ _)) ?_
  -- Flip the coin, beside the chosen word and the input word.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := (boundary encBits).strongMid encBool) access Kind.coin (.const ())
    (ComputableInPolyTime.snd _ _)) ?_
  -- Guess at the chosen word, beside the coin.
  refine IsPolyRealizableOn.bindWith (isPolyRealizableOn_handledCall
    (bd := ((boundary encBits).strongMid encBool).strongMid encBool) access Kind.guess
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    (ComputableInPolyTime.snd _ _)) ?_
  -- Compare the guess with the coin.
  exact isPolyRealizableOn_ofFn (((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _)).beq (ComputableInPolyTime.fst _ _))

/-- The same statement with no derivation: unfold the handler's fold and `runRequest`, then
`ppt`. -/
example (hchooser : IsPPTOn encBits encBits chooser) (hguesser : IsPPTOn encBits encBool guesser) :
    IsPPTOn encBits encBool fun word => (source word).liftM (runRequest chooser guesser) := by
  simp only [source, FreeM.liftM_bind, FreeM.liftM_lift', FreeM.liftM_pure]
  change IsPPTOn encBits encBool fun word => chooser word >>= fun chosen =>
    ProbComp.uniform Bool >>= fun bit => guesser chosen >>= fun guess => pure (bit == guess)
  ppt

/-! ## A search with no calls between iterations -/

/-- The first word of the list at which the guesser answers true. -/
def search (words : List (List Bool)) : Signature.FreeM (Option (List Bool)) :=
  words.findSomeM? fun word => do
    let found ← FreeM.lift (P := Signature) (.guess word)
    return if found then some word else none

/-- The search, handled by the handler, is strict PPT. The step is one call, and the loop rule puts
the calls between iterations on the silent summand. -/
theorem search_isPPTOn (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    IsPPTOn (encList encBits) (encOption encBits) fun words =>
      (search words).liftM (runRequest chooser guesser) := by
  have access := requestAccess chooser guesser hchooser hguesser
  let bd : Boundary StepClass.multiTapePolyTime Signature (List (List Bool)) (List Bool) :=
    ⟨encList encBits, encBits, encOfEquiv presentation.equivA.symm positionEncoding,
      encOfEquiv presentation.idxEquiv.symm indexEncoding⟩
  refine IsPolyRealizableWithSilentOn.isPPTOn (bd := bd.withOut (encOption encBits)) _
    access.isPPTOn ?_
  refine IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime (bd := bd) access.position ?_
    (list := id) .id' fun _ _ _ _ => Set.mem_univ _
  -- Guess at the word, and keep it if the guess is true.
  have hkeep : ComputableInPolyTime
      (fun pair : (List (List Bool) × List Bool) × Bool => if pair.2 then some pair.1.2 else none)
      (encPair (encPair (encList encBits) encBits) encBool) (encOption encBits) :=
    ComputableInPolyTime.ite (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))) (.const none)
  exact isPolyRealizableWithSilentOn_handledCall
    (bd := (bd.withInput (encPair bd.input encBits)).withOut (encOption bd.out)) access Kind.guess
    (ComputableInPolyTime.snd _ _) hkeep

/-! ## A counted loop with no calls between iterations -/

/-- `n` fair flips from `false`, each xored into the parity. -/
def flips (count : ℕ) : Coin.FreeM Bool :=
  Nat.iterateM count (fun parity => do
    let flip ← FreeM.lift (P := Coin) ()
    return xor parity flip) false

/-- The counted loop, handled by the fair coin, is strict PPT. The step is one call, and the loop
rule puts the calls between iterations on the silent summand. -/
theorem flips_isPPTOn : IsPPTOn encUnary encBool fun count => (flips count).liftM fair := by
  let bd : Boundary StepClass.multiTapePolyTime Coin ℕ Bool :=
    ⟨encUnary, encBool, encUnit, coinIndex⟩
  refine IsPolyRealizableWithSilentOn.isPPTOn (bd := bd) fair fair_isPPTOn ?_
  refine IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime Loop.hposition ?_
    (count := id) .id'
    (.const false) (fun _ _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => Set.mem_univ _)
    (fun _ _ _ _ _ _ => FreeM.wpFold_demonicUnder_of_forall _ (fun _ => trivial) _)
    ⟨fun _ => 1, StepClass.isPolyBounded_const _ 1, fun _ _ parity _ _ _ => by
      change (encBool parity).length ≤ 1
      simp⟩
  -- One flip xored into the parity, which the step reads from the loop state.
  exact ((isPolyRealizableOn_call (bd := bd.withInput encBool) (s := Set.univ)
    (query := fun _ => ()) (.const ()) Loop.hanswer
    (Lens.isAdmissible_id_multiTapePolyTime _ Loop.hposition)
    (PolyRun.exists_size_answer_le_of_isPPTOn _ _ fair_isPPTOn (.const ()) Loop.hanswer)).withSilent
      Loop.hposition).precomp (StepClass.HasProd.snd_mem (C := StepClass.multiTapePolyTime)
        encUnary encBool)

end PolyFunFrontierTest.Derivation

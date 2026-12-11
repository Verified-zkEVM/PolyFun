/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFunFrontier.IPFunctor.Scoped.PolyTime
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import PolyFunFrontierTest.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PPT

/-!
# Handler substitution and fair words, derived

A branching source runs with both a one-bit port and a two-read implementation. A concrete tape
distinguishes those installations. Under the fair coin of `PolyFunFrontierTest/Adequacy.lean`, the
installed program is derived by `IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime`: the
source by `isPolyRealizableOn_call`, `IsPolyRealizableOn.bindWith` and `IsPolyRealizableOn.branch`
over the answers the two-read implementation can give, and the implementation family, which makes
two calls, by `isPolyRealizableOn_call` and `IsPolyRealizableOn.bindWith`.
`IsPolyRealizableWithSilentOn.isPPTOn` concludes `IsPPTOn` of the installed program handled by the
fair coin, and one finite fair-coin machine realizes it, with the output law of the source run
through the composite handler. The example fails if the substitution rule gains a hypothesis that
these encodings cannot meet together with the others, or stops accepting an implementation of more
than one call.

On a concrete tape, `FreeM.sampleBits` draws as many bits as asked, in order, and drawing one bit
is not `pure []`; these fail if the coin is not called once per bit. A word of a variable number of
fair bits is derived by `IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime`, from the call
that flips the coin (`isPolyRealizableOn_call`) and a polynomial-time length. The example fails if
the word rule gains a hypothesis that the coin call cannot meet.

A nested binary expression over two words, built from Boolean truth tables, is computable in
polynomial time by `wordTerm_polyTime`; it fails if the expression's denotation stops unfolding to
the pointwise map.
-/

public section

namespace PolyFunFrontierTest.Realization

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open PolyFunFrontierTest.Adequacy PolyFunFrontierTest.Loop Cslib.Probability

@[expose] def flip : Coin.FreeM Bool := FreeM.lift ()

/-- Read the next bit of a concrete tape, with false as the exhausted-tape default. -/
@[expose] def readBit : Handler (StateM (List Bool)) Coin where
  toFun _ tape := (tape.headD false, tape.tail)

/-- Implement one request by consuming two target bits and returning the second. -/
@[expose] def secondBit : Handler (FreeM Coin) Coin where
  toFun _ := do
    let _ ← flip
    flip

/-- A single open program branches on its first answer and may ask for another. -/
@[expose] def consecutive : Coin.FreeM Bool := do
  if ← flip then flip else pure false

/-- The one-bit handler stops on the first false and leaves the remaining tape untouched. -/
theorem consecutive_direct :
    (consecutive.liftM readBit).run [false, true, false, true] =
      (false, [true, false, true]) := rfl

/-- Installing the two-read implementation changes both the result and the consumed tape.
Running through the composite handler and folding the installed program agree. -/
theorem consecutive_installed :
    (consecutive.liftM (readBit.comp secondBit)).run [false, true, false, true] = (true, []) := by
  rw [Handler.liftM_comp]
  rfl

/-! ## The coin call -/

/-- A boundary over the coin, with the input and result encodings given. -/
abbrev coinBd {α β : Type} (input : α ↪ List Bool) (out : β ↪ List Bool) :
    Boundary StepClass.multiTapePolyTime Coin α β :=
  ⟨input, out, encUnit, coinIndex⟩

/-- The flip of the coin, at any input encoding, returns its answer. -/
theorem flip_call {α : Type} (input : α ↪ List Bool) {allows : ∀ position, Coin.B position → Prop}
    {s : Set α} :
    IsPolyRealizableOn StepClass.multiTapePolyTime (coinBd input encBool) allows s fun _ => flip :=
  (isPolyRealizableOn_call (bd := coinBd input encBool) (query := fun _ => ())
    (answer := fun x => x.2.2) (.const ()) ((ComputableInPolyTime.of_finite _).comp
      (ComputableInPolyTime.snd _ _))
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition)
    ⟨fun _ => 1, StepClass.isPolyBounded_const _ 1, fun _ _ bit _ => by
      change (encBool bit).length ≤ 1
      simp⟩).congr fun _ => rfl

/-! ## A two-read implementation substituted into a branching source -/

/-- The source, over the answers that the two-read implementation can give. It flips, and on true
flips again. -/
theorem consecutive_derivation :
    IsPolyRealizableOn StepClass.multiTapePolyTime (coinBd encBits encBool)
      (secondBit.answersUnder allowsFair) Set.univ fun _ => consecutive := by
  refine ((flip_call encBits (allows := secondBit.answersUnder allowsFair) (s := Set.univ)).bindWith
    (outRep := encBool)
    (next := fun _ bit => if bit then flip else pure false) ?_).congr fun _ => rfl
  -- On true flip again, and on false return false, each from no input.
  have htest : ComputableInPolyTime
      (fun pair : Bool × List Bool => if pair.1 then (.inl () : Unit ⊕ Unit) else .inr ())
      (encPair encBool encBits) (encSum encUnit encUnit) :=
    ComputableInPolyTime.ite (ComputableInPolyTime.fst _ _) (.const _) (.const _)
  refine (((flip_call encUnit (s := Set.univ)).branch (isPolyRealizableOn_ofFn (s := Set.univ)
    (bd := coinBd encUnit encBool) (.const false)) htest).mono fun pair _ => ?_).congr ?_
  · rcases pair with ⟨_ | _, _⟩ <;> exact Set.mem_univ (α := Unit) ()
  · rintro ⟨_ | _, _⟩ <;> rfl

/-- The second answer, as the answer index at the request. -/
theorem hsecond :
    ComputableInPolyTime (fun x : (Bool × Unit) × Coin.Idx => (⟨x.1.2, x.2.2⟩ : Coin.Idx))
      (encPair (encPair encBool encUnit) coinIndex) coinIndex :=
  .of_finite _

/-- The two-read implementation returns the answer index at each request. -/
theorem secondBit_derivation :
    IsPolyRealizableOn StepClass.multiTapePolyTime ((coinBd encBits encBool).implementation encUnit
      coinIndex) allowsFair Set.univ fun position =>
        (fun direction => (⟨position, direction⟩ : Coin.Idx)) <$> secondBit position := by
  -- Flip, then flip again and return the second answer at the request.
  refine ((flip_call encUnit (allows := allowsFair) (s := Set.univ)).bindWith
    (outRep := coinIndex) (next := fun position _ => FreeM.lift (P := Coin) () >>= fun direction =>
      pure (⟨position, direction⟩ : Coin.Idx))
    (isPolyRealizableOn_call (bd := (coinBd encUnit encBool).strongMid coinIndex)
      (query := fun _ => ()) (.const ()) hsecond
      (Lens.isAdmissible_id_multiTapePolyTime _ hposition)
      (PolyRun.exists_size_answer_le_of_isPPTOn ((coinBd encUnit encBool).strongMid coinIndex) fair
        fair_isPPTOn (.const ()) hsecond))).congr fun position => ?_
  change _ = _ <$> (flip >>= fun _ => flip)
  simp only [map_bind]
  rfl

/-- The installed program, handled by the fair coin, is strict PPT. The derivation substitutes the
derived implementation into the derived source. -/
theorem consecutive_isPPTOn :
    IsPPTOn encBits encBool fun _ : List Bool => (consecutive.liftM secondBit).liftM fair :=
  IsPolyRealizableWithSilentOn.isPPTOn (bd := coinBd encBits encBool) fair fair_isPPTOn
    (IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime hposition consecutive_derivation
      secondBit_derivation fun _ _ => FreeM.callsIn_univ _)

/-- One finite machine implements every input to the installed program. -/
noncomputable def consecutiveMachine :
    FreeM.MachineRealization fair encBits encBool
      (fun _ : List Bool => consecutive.liftM secondBit) :=
  .ofIsPPTOn consecutive_isPPTOn

/-- Running the machine gives the output law of the original program with the composite handler. -/
theorem consecutiveMachine_output (w : List Bool) :
    consecutiveMachine.output w =
      (Cslib.ProbComp.eval (consecutive.liftM (fair.comp secondBit))).map encBool := by
  simpa only [FreeM.MachineRealization.output, Handler.liftM_comp] using
    consecutiveMachine.encoded_law w

/-! ## Words of fair bits -/

example : ((FreeM.sampleBits flip 0).liftM readBit).run [true] = ([], [true]) := rfl

example : ((FreeM.sampleBits flip 2).liftM readBit).run [true, false] = ([true, false], []) := rfl

example : FreeM.sampleBits flip 1 ≠ pure [] := by
  intro h
  cases h

/-- As many fair bits as the input word has, handled by the fair coin, are strict PPT. -/
theorem word_isPPTOn :
    IsPPTOn encBits encBits fun word => (FreeM.sampleBits flip word.length).liftM fair :=
  IsPolyRealizableWithSilentOn.isPPTOn (bd := coinBd encBits encBits) fair fair_isPPTOn
    (IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime hposition
      ((flip_call encUnit).withSilent hposition) (count := List.length) (by polytime))

/-! ## Binary expressions over words -/

open IPFunctor.ScopedSignature in
example : ComputableInPolyTime
    (fun p : List Bool × List Bool => p.2.zipWith Bool.and (p.1.zipWith Bool.or p.2))
    (encPair encBits encBits) encBits := by
  simpa only [Binary.denote_app, Binary.denote_fst, Binary.denote_snd] using
    wordTerm_polyTime (Binary.app Bool.and Binary.snd (Binary.app Bool.or Binary.fst Binary.snd))

end PolyFunFrontierTest.Realization

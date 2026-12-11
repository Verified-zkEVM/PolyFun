/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy
public import PolyFunFrontierTest.Adequacy
public import PolyFunFrontier.Realizability.MultiTape.Loop
import PolyFun.Realizability.PolyRunClosure

/-!
# Loops of coin flips at polynomial time

A run built with `PolyRun.iterateM` flips the fair coin `n` times, for a count `n` written in unary,
and returns the parity of the flips. After each flip the loop flips once more and ignores the
result: this is the call that `PolyRun.iterateM` makes after each step. Unary counts satisfy
`StepClass.IsNatRep` by `StepClass.isNatRep_encUnary`, and the flips left, at most the count, are
the loop's rank.

A run built with `PolyRun.findSomeM?` goes through a framed list of bits, flips the fair coin at
each bit, and returns the first bit whose flip is true. After each flip that is false the loop
flips once more and ignores the result. Framed lists satisfy `StepClass.IsListRep` by
`StepClass.isListRep_encList`, and `StepClass.optionCases_mem_multiTapePolyTime` is the search's
case analysis of an optional result.

The tag tests of the flips and of the loops come from `Lens.isAdmissible_id_multiTapePolyTime`, and
the bounds on the results of a flip come from `PolyRun.exists_size_answer_le_of_isPPTOn`. The steps
ignore the input, so they are runs on the value or the bit, precomposed with the second projection.
`PolyRun.isPPTOn` then certifies both looped programs against the fair coin.

The examples fail if `PolyRun.iterateM` or `PolyRun.findSomeM?` gains a hypothesis that
polynomial-time multi-tape machines cannot meet, if the Frontier representations stop matching the
hypotheses they are stated for, or if a run stops being a `PolyRun` that `PolyRun.isPPTOn` accepts.
-/

public section

namespace PolyFunFrontierTest.Loop

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation PFunctor.StepClass
open Turing.MultiTapeTM Cslib Cslib.Probability PolyFunFrontierTest.Adequacy

/-- A count is written in unary, and the result is a bit. -/
def countBoundary : Boundary multiTapePolyTime Coin ℕ Bool :=
  ⟨encUnary, encBool, encUnit, coinIndex⟩

/-- The answers the fair coin can give. -/
abbrev allowsFair : ∀ position, Coin.B position → Prop := fun position answer =>
  answer ∈ (ProbComp.eval (fair position)).support

/-- The position of an index is read off in polynomial time, since there is only one. -/
theorem hposition : ComputableInPolyTime (fun index : Coin.Idx => index.1) coinIndex encUnit :=
  .of_finite _

/-- The parity so far, xor the flip. -/
theorem hanswer : ComputableInPolyTime (fun x : Bool × Coin.Idx => xor x.1 x.2.2)
    (encPair encBool coinIndex) encBool :=
  .of_finite _

/-- One flip, xored into the parity so far. -/
noncomputable def flipRun :
    PolyRun multiTapePolyTime (countBoundary.withInput countBoundary.out) allowsFair Set.univ :=
  PolyRun.call (query := fun _ => ()) (.const ()) hanswer
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition)
    (PolyRun.exists_size_answer_le_of_isPPTOn (countBoundary.withInput countBoundary.out) _
      fair_isPPTOn (.const ()) hanswer)

theorem implements_flipRun : flipRun.machine.Implements fun parity =>
    (FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (xor parity flip) :=
  PolyRun.implements_call _ _ _ _

/-- `n` flips from `false`, with one ignored flip after each. -/
noncomputable def flipsRun : PolyRun multiTapePolyTime countBoundary allowsFair Set.univ :=
  PolyRun.iterateM (tick := ()) isNatRep_encUnary
    (flipRun.precomp (HasProd.snd_mem (C := multiTapePolyTime) encUnary encBool))
    (PolyRun.implements_precomp _ _ implements_flipRun) (.const ())
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition) .id' (.const false)
    (fun _ _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    ⟨fun _ => 1, isPolyBounded_const _ 1, fun _ _ parity _ _ _ => by
      change (encBool parity).length ≤ 1
      simp⟩
    (fun _ _ left => left)
    (fun _ _ _ _ _ _ => FreeM.wpFold_demonicUnder_of_forall _ (fun _ => Nat.lt_succ_self _) _)
    ⟨fun count => count, (isPolyBounded_size (C := multiTapePolyTime) encUnary).mono
      fun count => (size_encUnary count).ge, fun _ _ => le_rfl⟩

theorem implements_flipsRun : flipsRun.machine.Implements fun count =>
    Nat.iterateM count (fun parity =>
      ((FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (xor parity flip)).bind
        fun parity' => (FreeM.lift (P := Coin) ()).bind fun _ => FreeM.pure parity') false := by
  unfold flipsRun
  exact PolyRun.implements_iterateM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The looped program, handled by the fair coin, is strict PPT by machine adequacy. -/
theorem flips_isPPTOn :
    IsPPTOn encUnary encBool fun count =>
      (Nat.iterateM count (fun parity =>
        ((FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (xor parity flip)).bind
          fun parity' => (FreeM.lift (P := Coin) ()).bind fun _ => FreeM.pure parity')
        false).liftM fair :=
  PolyRun.isPPTOn (bd := countBoundary) fair fair_isPPTOn flipsRun implements_flipsRun

/-! ## A search over a framed list -/

/-- A list of bits is framed, and the result is a bit. -/
def listBoundary : Boundary multiTapePolyTime Coin (List Bool) Bool :=
  ⟨encList encBool, encBool, encUnit, coinIndex⟩

/-- The bit, when the flip is true. -/
theorem hfoundAnswer :
    ComputableInPolyTime (fun x : Bool × Coin.Idx => if x.2.2 then some x.1 else none)
      (encPair encBool coinIndex) (encOption encBool) :=
  .of_finite _

/-- One flip at a bit, finding the bit when the flip is true. -/
noncomputable def findRun :
    PolyRun multiTapePolyTime ((listBoundary.withInput encBool).withOut (encOption encBool))
      allowsFair Set.univ :=
  PolyRun.call (query := fun _ => ()) (.const ()) hfoundAnswer
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition)
    (PolyRun.exists_size_answer_le_of_isPPTOn
      ((listBoundary.withInput encBool).withOut (encOption encBool)) _ fair_isPPTOn (.const ())
      hfoundAnswer)

theorem implements_findRun : findRun.machine.Implements fun bit =>
    (FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (if flip then some bit else none) :=
  PolyRun.implements_call _ _ _ _

/-- The first bit of the list whose flip is true, with one ignored flip after each false flip. -/
noncomputable def searchRun :
    PolyRun multiTapePolyTime (listBoundary.withOut (encOption encBool)) allowsFair Set.univ :=
  PolyRun.findSomeM? (tick := ()) (isListRep_encList encBool)
    (optionCases_mem_multiTapePolyTime encBool)
    (findRun.precomp (HasProd.snd_mem (C := multiTapePolyTime) (encList encBool) encBool))
    (PolyRun.implements_precomp _ _ implements_findRun) (.const ())
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition) .id' fun _ _ _ _ => trivial

theorem implements_searchRun : searchRun.machine.Implements fun list =>
    list.findSomeM? fun bit =>
      ((FreeM.lift (P := Coin) ()).bind fun flip =>
        FreeM.pure (if flip then some bit else none)).bind fun found =>
          found.elim ((FreeM.lift (P := Coin) ()).bind fun _ => FreeM.pure none) fun value =>
            FreeM.pure (some value) := by
  unfold searchRun
  exact PolyRun.implements_findSomeM? _ _ _ _ _ _ _ _

/-- The searched program, handled by the fair coin, is strict PPT by machine adequacy. -/
theorem search_isPPTOn :
    IsPPTOn (encList encBool) (encOption encBool) fun list =>
      (list.findSomeM? fun bit =>
        ((FreeM.lift (P := Coin) ()).bind fun flip =>
          FreeM.pure (if flip then some bit else none)).bind fun found =>
            found.elim ((FreeM.lift (P := Coin) ()).bind fun _ => FreeM.pure none) fun value =>
              FreeM.pure (some value)).liftM fair :=
  PolyRun.isPPTOn (bd := listBoundary.withOut (encOption encBool)) fair fair_isPPTOn searchRun
    implements_searchRun

end PolyFunFrontierTest.Loop

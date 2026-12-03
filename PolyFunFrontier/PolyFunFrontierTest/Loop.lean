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
# A counted loop of coin flips at polynomial time

A run built with `PolyRun.iterate` flips the fair coin `n` times, for a count `n` written in unary,
and returns the parity of the flips. After each flip the loop flips once more and ignores the
result: this is the call that `PolyRun.iterate` makes after each step. Unary counts satisfy
`StepClass.IsNatRep` by `StepClass.isNatRep_encUnary`. The tag tests of the flip and of the loop
come from `Lens.isAdmissible_id_multiTapePolyTime`, and the bound on the result of a flip comes from
`PolyRun.exists_size_answer_le_of_isPPTOn`. The flip ignores the input, so it is a run on the
parity, precomposed with the second projection. `PolyRun.isPPTOn` then certifies the looped program
against the fair coin.

The example fails if `PolyRun.iterate` gains a hypothesis that polynomial-time multi-tape machines
cannot meet, or if its run stops being a `PolyRun` that `PolyRun.isPPTOn` accepts.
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
    PolyRun multiTapePolyTime (countBoundary.withInput countBoundary.out) allowsFair :=
  PolyRun.call (query := fun _ => ()) (.const ()) hanswer
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition)
    (PolyRun.exists_size_answer_le_of_isPPTOn (countBoundary.withInput countBoundary.out) _
      fair_isPPTOn (.const ()) hanswer)

theorem implements_flipRun : flipRun.machine.Implements fun parity =>
    (FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (xor parity flip) :=
  PolyRun.implements_call _ _ _ _

/-- `n` flips from `false`, with one ignored flip after each. -/
noncomputable def flipsRun : PolyRun multiTapePolyTime countBoundary allowsFair :=
  PolyRun.iterate (tick := ()) isNatRep_encUnary
    (flipRun.precomp (HasProd.snd_mem (C := multiTapePolyTime) encUnary encBool))
    (PolyRun.implements_precomp _ _ implements_flipRun) (.const ())
    (Lens.isAdmissible_id_multiTapePolyTime _ hposition) .id' (.const false)
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    ⟨fun _ => 1, isPolyBounded_const _ 1, fun _ parity _ _ _ => by
      change (encBool parity).length ≤ 1
      simp⟩

theorem implements_flipsRun : flipsRun.machine.Implements fun count =>
    Nat.iterateM count (fun parity =>
      ((FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (xor parity flip)).bind
        fun parity' => (FreeM.lift (P := Coin) ()).bind fun _ => FreeM.pure parity') false := by
  unfold flipsRun
  exact PolyRun.implements_iterate _ _ _ _ _ _ _ _ _ _ _

/-- The looped program, handled by the fair coin, is strict PPT by machine adequacy. -/
theorem flips_isPPTOn :
    IsPPTOn encUnary encBool fun count =>
      (Nat.iterateM count (fun parity =>
        ((FreeM.lift (P := Coin) ()).bind fun flip => FreeM.pure (xor parity flip)).bind
          fun parity' => (FreeM.lift (P := Coin) ()).bind fun _ => FreeM.pure parity')
        false).liftM fair :=
  PolyRun.isPPTOn (bd := countBoundary) fair fair_isPPTOn flipsRun implements_flipsRun

end PolyFunFrontierTest.Loop

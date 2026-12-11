/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Sampling
-- frontier: CslibFrontier.Computability.Probabilistic.PPT.Capture

public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import PolyFun.PFunctor.Free.SampleBits
import PolyFun.PFunctor.Handler.Sum

/-!
# Uniform machine realizations of typed free programs

`MachineRealization.ofIsPPTOn` chooses a finite fair-coin machine and one polynomial clock for
the whole family from an `IsPPTOn` proof of the handler fold, such as one from `PolyRun.isPPTOn`,
from a derivation, or from cslib-frontier's `ppt` once the handler fold is unfolded. Its encoded
output law agrees with the fold of the source program under the specified handler, and every
supported machine run halts within the clock.

Against a handler that answers `coin` with a fair bit, the word of bits `FreeM.sampleBits coin n`
is the frontier's fair-word sampler (`FreeM.liftM_sampleBits`).

## Handled programs by unfolding

When a handler answers each call with a procedure that has an `IsPPTOn` certificate, a program
that only binds, maps and makes calls needs no derivation. Unfolding the handler fold
(`FreeM.liftM_bind`, `FreeM.liftM_map`, `FreeM.liftM_pure`, `FreeM.liftM_lift`) and the handler's
equations leaves a plain cslib-frontier program, which `ppt` or cslib-frontier's own certificates
close. A word of fair bits unfolds by `FreeM.liftM_sampleBits` and is certified by
`ComputableInPolyTime.sampleList`, a substitution by `Handler.liftM_comp`, and a program over one
summand of a sum handler by `Handler.liftM_mapLens` with `Handler.sum_comapLens_inl` or
`Handler.sum_comapLens_inr`. Loops, searches whose step makes a call, and statements for any step
class use the derivations of `IsPolyRealizableOn` and `IsPolyRealizableWithSilentOn`, whose
`isPPTOn` concludes `IsPPTOn` of the handled program.
-/

@[expose] public section

namespace PFunctor.FreeM

open Turing.MultiTapeTM
open Cslib.Probability (IsPPTOn)

/-- Handling a fair bit at each draw gives the frontier's fair-word program. -/
theorem liftM_sampleBits {P : PFunctor} {H : Handler Cslib.ProbComp P} {coin : P.FreeM Bool}
    (hcoin : coin.liftM H = Cslib.ProbComp.uniform Bool) (n : Nat) :
    (sampleBits coin n).liftM H = Cslib.BitString.sampleList n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sampleBits, Cslib.BitString.sampleList, liftM_bind, liftM_pure, hcoin, ih]

variable {P : PFunctor} {α β : Type}

/-- A finite fair-coin machine implementing the handler fold at the given boundary encodings. -/
structure MachineRealization (H : Handler Cslib.ProbComp P)
    (input : α ↪ List Bool) (encoding : β ↪ List Bool) (program : α → P.FreeM β) where
  tapes : ℕ
  State : Type
  [finiteState : Finite State]
  machine : Turing.MultiTapePTM tapes Bool State
  coefficient : ℕ
  degree : ℕ
  encoded_law (a : α) :
    Cslib.ProbComp.eval (machine.runClosed (coefficient * ((input a).length + 1) ^ degree)
      (input a)) = (Cslib.ProbComp.eval ((program a).liftM H)).map encoding
  halts (w : List Bool) :
    ∀ cfg ∈ (Cslib.ProbComp.eval (machine.runConfigFrom (Cslib.ProbComp.uniform Bool)
      Empty.elim (coefficient * (w.length + 1) ^ degree) (machine.initialConfig w))).support,
      cfg.tapes.state = none

namespace MachineRealization

variable {H : Handler Cslib.ProbComp P} {input : α ↪ List Bool} {encoding : β ↪ List Bool}
  {program : α → P.FreeM β}

/-- Choose the uniform machine and clock that an `IsPPTOn` proof of
`fun a => (program a).liftM H` supplies. -/
noncomputable def ofIsPPTOn (h : IsPPTOn input encoding fun a => (program a).liftM H) :
    MachineRealization H input encoding program := by
  apply Classical.choice
  obtain ⟨k, σ, hσ, m, c, d, law, halt⟩ := h.exists_halting_machine
  exact ⟨⟨k, σ, m, c, d, fun a => (law a).symm, halt⟩⟩

/-- The machine's output distribution at its certified clock. -/
noncomputable def output (M : MachineRealization H input encoding program) (a : α) :
    PMF (List Bool) :=
  Cslib.ProbComp.eval (M.machine.runClosed (M.coefficient * ((input a).length + 1) ^ M.degree)
    (input a))

end MachineRealization

end PFunctor.FreeM

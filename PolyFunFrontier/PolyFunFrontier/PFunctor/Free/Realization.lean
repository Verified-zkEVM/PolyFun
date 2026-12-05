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
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Sum
public import PolyFunFrontier.Realizability.MultiTape
public import ToCslib.Control.Monad.Iterate

/-!
# Uniform machine realizations of typed free programs

`MachineRealization.ofIsPPTOn` chooses a finite fair-coin machine and one polynomial clock for
the whole family from an `IsPPTOn` proof of the handler fold, such as one from `PolyRun.isPPTOn` or
from a derivation (`IsPolyRealizableOn.machineRealization`,
`IsPolyRealizableWithSilentOn.machineRealization`). Its encoded output law agrees with the fold of
the source program under the specified handler, and every supported machine run halts within the
clock.

`FreeM.sampleBits coin n` draws `n` bits, each with the program `coin`. Against a handler that
answers `coin` with a fair bit, it is the frontier's fair-word sampler (`FreeM.liftM_sampleBits`).
It is the counted loop from the empty word whose step draws a bit and appends it
(`FreeM.sampleBits_eq_iterateM`), which is how
`IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime` derives it. Substituting a free handler
into it substitutes into the coin (`FreeM.liftM_sampleBits_eq_sampleBits_liftM`).

## Deprecated certificate

`PPTProgram handler input output program` certifies a family of free programs at fixed input and
output encodings, and `PPTProgram.isPPTOn` gives the `IsPPTOn` proof of its handler fold. Each of
its rules has a counterpart among the derivation rules of `IsPolyRealizableOn` and
`IsPolyRealizableWithSilentOn`, whose `isPPTOn` concludes `IsPPTOn` of the handled program. A
derivation's `isPPTOn` asks for one certificate of the handler on every position, at the encodings
of the positions and answer indices, and the derivation is checked on the program's own steps.
Some counterparts therefore ask for more than their rule:

* `PPTProgram.localMap`: `isPolyRealizableOn_ofFn`.
* `PPTProgram.call`: `isPolyRealizableOn_call`, `isPolyRealizableOn_handledCall` for a handler
  given by kinds of request, or `isPolyRealizableOn_monomialCall` for a handler of
  `monomial X Y`. The rule asks only for an `IsPPTOn` proof of the handled call at its own
  encodings.
* `PPTProgram.bindWith`: `IsPolyRealizableOn.bindWith`.
* `PPTProgram.mapWith`: `IsPolyRealizableOn.mapWith`.
* `PPTProgram.branch`: `IsPolyRealizableOn.branch`.
* `PPTProgram.preprocess`: `IsPolyRealizableOn.precomp`.
* `PPTProgram.sampleBits`: `IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime`. The rule
  asks only that the handler answer `coin` with a fair bit, whatever `coin` costs. The counterpart
  also asks for a derivation of `coin`.
* `PPTProgram.substitute`: `IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime`. The rule
  asks nothing of the implementation and accepts any certified program. The counterpart asks for a
  derivation of the implementation family and a derivation of the program without silent calls. A
  program derived with silent calls, such as a word of bits, takes the substitution in its step
  first: `FreeM.liftM_sampleBits_eq_sampleBits_liftM` turns a word of bits into a word of bits drawn
  by the substituted coin.
* `PPTProgram.sumLeft`, `PPTProgram.sumRight`: `IsPolyRealizableOn.wrap` along `Lens.inl` or
  `Lens.inr`, whose `isPPTOn` asks for a certificate of the sum handler. The rules ask nothing of
  the handler of the other summand.

Where a rule asks for less, the lemmas that `PPTProgram.isPPTOn` uses at that rule turn an
`IsPPTOn` proof of the premise into one of the handled program: `FreeM.liftM_map` with
`FreeM.liftM_lift` for a call, `FreeM.liftM_sampleBits` with `ComputableInPolyTime.sampleList` for a
word of fair bits, `Handler.liftM_comp` for a substitution, and `Handler.liftM_mapLens` with
`Handler.sum_comapLens_inl` or `Handler.sum_comapLens_inr` for a summand. `PPTProgram`, its rules
and the lemmas about it, `PPTProgram.isPPTOn` and `MachineRealization.ofPPTProgram` are deprecated.
-/

@[expose] public section

namespace PFunctor.FreeM

open Turing.MultiTapeTM
open Cslib.Probability (IsPPTOn)

/-- Draw a word in sampling order, running the given bit program once per output bit. -/
def sampleBits {P : PFunctor} (coin : P.FreeM Bool) : Nat → P.FreeM (List Bool)
  | 0 => pure []
  | n + 1 => do
    let bit ← coin
    return bit :: (← sampleBits coin n)

/-- Handling a fair bit at each draw gives the frontier's fair-word program. -/
theorem liftM_sampleBits {P : PFunctor} {H : Handler Cslib.ProbComp P} {coin : P.FreeM Bool}
    (hcoin : coin.liftM H = Cslib.ProbComp.uniform Bool) (n : Nat) :
    (sampleBits coin n).liftM H = Cslib.BitString.sampleList n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sampleBits, Cslib.BitString.sampleList, liftM_bind, liftM_pure, hcoin, ih]

/-- Substituting a free handler into a word of bits draws each bit with the substituted coin. -/
theorem liftM_sampleBits_eq_sampleBits_liftM {P Q : PFunctor} (impl : Handler (FreeM Q) P)
    (coin : P.FreeM Bool) (n : Nat) :
    (sampleBits coin n).liftM impl = sampleBits (coin.liftM impl) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sampleBits, liftM_bind, liftM_pure, ih]

/-- Drawing `n` more bits after the word `acc` is the counted loop from `acc` whose step draws a
bit with `coin` and appends it. -/
private theorem iterateM_append_eq_map_sampleBits {P : PFunctor} (coin : P.FreeM Bool) (n : Nat)
    (acc : List Bool) :
    Nat.iterateM n (fun word => (fun bit => word ++ [bit]) <$> coin) acc =
      (acc ++ ·) <$> sampleBits coin n := by
  induction n generalizing acc with
  | zero => simp [sampleBits]
  | succ n ih =>
    simp [Nat.iterateM_succ_bind, sampleBits, ih, bind_map_left]

/-- Drawing `n` bits is the counted loop from the empty word whose step draws a bit with `coin`
and appends it. -/
theorem sampleBits_eq_iterateM {P : PFunctor} (coin : P.FreeM Bool) (n : Nat) :
    sampleBits coin n = Nat.iterateM n (fun word => (fun bit => word ++ [bit]) <$> coin) [] := by
  rw [iterateM_append_eq_map_sampleBits]
  exact (id_map _).symm

/-- A compositional certificate for an input-indexed free program and its probabilistic handler.
The encodings belong to the family and are fixed across all inputs. -/
inductive PPTProgram : {P : PFunctor.{0, 0}} → Handler Cslib.ProbComp P → {α β : Type} →
    (α ↪ List Bool) → (β ↪ List Bool) → (α → P.FreeM β) → Prop where
  /-- Return an efficiently computed value. -/
  | localMap {P : PFunctor} {H : Handler Cslib.ProbComp P} {α β : Type}
      {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
      (hf : StepClass.multiTapePolyTime.Hom input output f) :
      PPTProgram H input output (fun a => pure (f a))
  /-- Make one request and read its dependent response at the chosen output type. -/
  | call {P : PFunctor} {H : Handler Cslib.ProbComp P} {α β : Type}
      {input : α ↪ List Bool} {output : β ↪ List Bool} {query : α → P.A}
      {answer : (a : α) → P.B (query a) → β}
      (h : IsPPTOn input output (fun a => answer a <$> H (query a))) :
      PPTProgram H input output (fun a => answer a <$> FreeM.lift (query a))
  /-- Retain the typed input across a probabilistic first stage. -/
  | bindWith {P : PFunctor} {H : Handler Cslib.ProbComp P} {α β γ : Type}
      {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
      {first : α → P.FreeM β} {next : α → β → P.FreeM γ}
      (hfirst : PPTProgram H input middle first)
      (hnext : PPTProgram H (encPair input middle) output (fun p => next p.1 p.2)) :
      PPTProgram H input output (fun a => first a >>= next a)
  /-- Choose between two source programs by an efficient Boolean test on the input. -/
  | branch {P : PFunctor} {H : Handler Cslib.ProbComp P} {α β : Type}
      {input : α ↪ List Bool} {output : β ↪ List Bool} {condition : α → Bool}
      {yes no : α → P.FreeM β}
      (hc : StepClass.multiTapePolyTime.Hom input encBool condition)
      (hy : PPTProgram H input output yes) (hn : PPTProgram H input output no) :
      PPTProgram H input output (fun a => if condition a then yes a else no a)
  /-- Prepare an argument with an encoded polynomial-time function. -/
  | preprocess {P : PFunctor} {H : Handler Cslib.ProbComp P} {α β γ : Type}
      {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
      {program : β → P.FreeM γ} {f : α → β}
      (h : PPTProgram H middle output program)
      (hf : StepClass.multiTapePolyTime.Hom input middle f) :
      PPTProgram H input output (fun a => program (f a))
  /-- Draw an efficiently computed unary number of fair bits. -/
  | sampleBits {P : PFunctor} {H : Handler Cslib.ProbComp P} {α : Type}
      {input : α ↪ List Bool} {count : α → Nat} {coin : P.FreeM Bool}
      (hcoin : coin.liftM H = Cslib.ProbComp.uniform Bool)
      (hcount : ComputableInPolyTime count input encUnary) :
      PPTProgram H input encBits (fun a => FreeM.sampleBits coin (count a))
  /-- Substitute a free program for each request. The original certificate reads requests
  through the composite of that implementation and the final handler. -/
  | substitute {P Q : PFunctor} {H : Handler Cslib.ProbComp Q} {α β : Type}
      {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → P.FreeM β}
      (impl : Handler (FreeM Q) P) (h : PPTProgram (H.comp impl) input output program) :
      PPTProgram H input output (fun a => (program a).liftM impl)

namespace PPTProgram

variable {P Q : PFunctor} {H : Handler Cslib.ProbComp P} {G : Handler Cslib.ProbComp Q}
  {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}

/-- Transport a certificate along an equation of source programs at every input. -/
theorem congr {first second : α → P.FreeM β} (h : PPTProgram H input middle first)
    (heq : ∀ a, first a = second a) : PPTProgram H input middle second :=
  funext heq ▸ h

/-- Relabel the source interface along a lens, using its backward map on responses. -/
theorem mapLens {program : α → P.FreeM β} (l : Lens P Q)
    (h : PPTProgram (G.comapLens l) input middle program) :
    PPTProgram G input middle (fun a => (program a).mapLens l) := by
  have h' : PPTProgram (G.comp (Handler.ofLens l)) input middle program :=
    by simpa only [Handler.comp_ofLens] using h
  exact (substitute (Handler.ofLens l) h').congr (fun a => Handler.liftM_ofLens l (program a))

/-- Apply an efficient deterministic map to the original input and a sampled result. -/
theorem mapWith {program : α → P.FreeM β} {f : α → β → γ}
    (h : PPTProgram H input middle program)
    (hf : StepClass.multiTapePolyTime.Hom (encPair input middle) output
      (fun p : α × β => f p.1 p.2)) :
    PPTProgram H input output (fun a => f a <$> program a) := by
  apply (h.bindWith (next := fun a b => pure (f a b)) (.localMap hf)).congr
  exact fun a => bind_pure_comp (f a) (program a)

/-- Use a program over the left component of a sum handler. -/
theorem sumLeft {program : α → P.FreeM β} (h : PPTProgram H input middle program)
    (right : Handler Cslib.ProbComp Q) :
    PPTProgram (H.sum right) input middle (fun a => (program a).mapLens Lens.inl) :=
  .mapLens Lens.inl (by simpa only [Handler.sum_comapLens_inl] using h)

/-- Use a program over the right component of a sum handler. -/
theorem sumRight {program : α → Q.FreeM β} (h : PPTProgram G input middle program)
    (left : Handler Cslib.ProbComp P) :
    PPTProgram (left.sum G) input middle (fun a => (program a).mapLens Lens.inr) :=
  .mapLens Lens.inr (by simpa only [Handler.sum_comapLens_inr] using h)

/-- The handler fold of a certified source is strict uniform probabilistic polynomial time. -/
theorem isPPTOn {program : α → P.FreeM β} (h : PPTProgram H input middle program) :
    IsPPTOn input middle (fun a => (program a).liftM H) := by
  induction h with
  | localMap hf => simpa only [liftM_pure] using ComputableInPolyTime.isPPTOn hf
  | call h => simpa only [liftM_map, liftM_lift] using h
  | bindWith _ _ ihFirst ihNext =>
    simpa only [liftM_bind] using ihFirst.bind_with ihNext
  | branch hc _ _ ihYes ihNo => simpa only [apply_ite] using IsPPTOn.cond hc ihYes ihNo
  | preprocess _ hf ih => exact ih.preprocess hf
  | sampleBits hcoin hcount =>
    simpa only [liftM_sampleBits hcoin] using hcount.sampleList
  | substitute impl _ ih => simpa only [Handler.liftM_comp] using ih

end PPTProgram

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

/-- Choose the uniform machine and clock supplied by a certificate for the source program. -/
noncomputable def ofPPTProgram (h : PPTProgram H input encoding program) :
    MachineRealization H input encoding program :=
  ofIsPPTOn h.isPPTOn

/-- The machine's output distribution at its certified clock. -/
noncomputable def output (M : MachineRealization H input encoding program) (a : α) :
    PMF (List Bool) :=
  Cslib.ProbComp.eval (M.machine.runClosed (M.coefficient * ((input a).length + 1) ^ M.degree)
    (input a))

end MachineRealization

/-! ## Deprecations -/

-- The attributes follow the last declaration that uses the deprecated names, so that the file
-- itself raises no deprecation warning.
attribute [deprecated "Derive `IsPolyRealizableOn` or `IsPolyRealizableWithSilentOn` and conclude \
  with its `isPPTOn`" (since := "2026-12-03")] PPTProgram
attribute [deprecated "Use `isPolyRealizableOn_ofFn` or `isPolyRealizableWithSilentOn_ofFn`"
  (since := "2026-12-03")] PPTProgram.localMap
attribute [deprecated "Use `isPolyRealizableOn_call`, `isPolyRealizableOn_handledCall` or \
  `isPolyRealizableOn_monomialCall`" (since := "2026-12-03")] PPTProgram.call
attribute [deprecated "Use `IsPolyRealizableOn.bindWith` or \
  `IsPolyRealizableWithSilentOn.bindWith`" (since := "2026-12-03")] PPTProgram.bindWith
attribute [deprecated "Use `IsPolyRealizableOn.branch` or `IsPolyRealizableWithSilentOn.branch`"
  (since := "2026-12-03")] PPTProgram.branch
attribute [deprecated "Use `IsPolyRealizableOn.precomp` or `IsPolyRealizableWithSilentOn.precomp`"
  (since := "2026-12-03")] PPTProgram.preprocess
attribute [deprecated "Use `IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime`"
  (since := "2026-12-03")] PPTProgram.sampleBits
attribute [deprecated "Use `IsPolyRealizableWithSilentOn.substitute_multiTapePolyTime`"
  (since := "2026-12-03")] PPTProgram.substitute
attribute [deprecated "Use `IsPolyRealizableOn.congr` or `IsPolyRealizableWithSilentOn.congr`"
  (since := "2026-12-03")] PPTProgram.congr
attribute [deprecated "Use `IsPolyRealizableOn.wrap`" (since := "2026-12-03")] PPTProgram.mapLens
attribute [deprecated "Use `IsPolyRealizableOn.mapWith` or `IsPolyRealizableWithSilentOn.mapWith`"
  (since := "2026-12-03")] PPTProgram.mapWith
attribute [deprecated "Use `IsPolyRealizableOn.wrap` along `Lens.inl`, or rewrite the handled \
  program with `Handler.liftM_mapLens` and `Handler.sum_comapLens_inl`" (since := "2026-12-03")]
  PPTProgram.sumLeft
attribute [deprecated "Use `IsPolyRealizableOn.wrap` along `Lens.inr`, or rewrite the handled \
  program with `Handler.liftM_mapLens` and `Handler.sum_comapLens_inr`" (since := "2026-12-03")]
  PPTProgram.sumRight
attribute [deprecated "Use `IsPolyRealizableOn.isPPTOn` or `IsPolyRealizableWithSilentOn.isPPTOn`"
  (since := "2026-12-03")] PPTProgram.isPPTOn
attribute [deprecated "Use `IsPolyRealizableOn.machineRealization` or \
  `IsPolyRealizableWithSilentOn.machineRealization`" (since := "2026-12-03")]
  MachineRealization.ofPPTProgram

end PFunctor.FreeM

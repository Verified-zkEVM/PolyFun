/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFunFrontier.Realizability.MultiTape

/-!
# Sums and options at the multi-tape polynomial-time step class

The generic sum, distributivity and option rules of `StepClass` give, at
`StepClass.multiTapePolyTime` and through an ordinary import, Frontier's polynomial-time statements
on its own encodings. The examples fail if instance search stops finding the sum, distributivity or
option structure at `Type`. They also fail if the representations stop unfolding to `encSum`,
`encOption` and `encPair` outside the defining module.
-/

namespace PolyFunFrontierTest.MultiTape

open PFunctor Turing.MultiTapeTM

variable {α β α' β' ε : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
  {ea' : α' ↪ List Bool} {eb' : β' ↪ List Bool} {ee : ε ↪ List Bool}

/-- Summandwise maps, from `HasSum.map_mem`, which uses all three sum fields. -/
example {f : α → α'} {g : β → β'} (hf : ComputableInPolyTime f ea ea')
    (hg : ComputableInPolyTime g eb eb') :
    ComputableInPolyTime (Sum.map f g) (encSum ea eb) (encSum ea' eb') :=
  StepClass.HasSum.map_mem (C := StepClass.multiTapePolyTime) hf hg

/-- Case analysis on the sum component of a pair that reads the other component, from
`IsDistributive.elimCtx_mem`, which uses `distrib_mem` and `elim_mem`. -/
example {δ : Type} {ed : δ ↪ List Bool} {f : α × ε → δ} {g : β × ε → δ}
    (hf : ComputableInPolyTime f (encPair ea ee) ed)
    (hg : ComputableInPolyTime g (encPair eb ee) ed) :
    ComputableInPolyTime
      (fun x : (α ⊕ β) × ε => Sum.elim (fun l => f (l, x.2)) (fun r => g (r, x.2)) x.1)
      (encPair (encSum ea eb) ee) ed :=
  StepClass.IsDistributive.elimCtx_mem (C := StepClass.multiTapePolyTime) hf hg

/-- Mapping the present branch of an option while reading a retained context, from
`HasOption.omapCtx_mem`, which uses `obindCtx_mem` and `some_mem`. -/
example {f : α × ε → β} (hf : ComputableInPolyTime f (encPair ea ee) eb) :
    ComputableInPolyTime (fun y : Option α × ε => y.1.map fun a => f (a, y.2))
      (encPair (encOption ea) ee) (encOption eb) :=
  StepClass.HasOption.omapCtx_mem (C := StepClass.multiTapePolyTime) hf

end PolyFunFrontierTest.MultiTape

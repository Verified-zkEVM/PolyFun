/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Dependent pairs at a fixed index in polynomial time

Under `encSigma encI enc`, the word of `⟨i, b⟩` is the framed word of the index followed by the
word of `b`. At a fixed index `i`, both directions run in polynomial time, for every encoding of
the index and of each second component. Pairing a value with `i` writes a fixed frame before its
word (`ComputableInPolyTime.sigmaMk`). Reading the second component compares the index with `i` and
keeps the rest of the word (`ComputableInPolyTime.untag`). The reading is the optional value
`untag i x`, present exactly when the index of `x` is `i`. A reading with a default value follows
from `ComputableInPolyTime.optionGetDWithInput`.

## Main definitions

* `Turing.MultiTapeTM.untag`: the second component of a dependent pair, if its index is a given
  one.

## Main statements

* `Turing.MultiTapeTM.ComputableInPolyTime.sigmaMk`: pairing a value with a fixed index.
* `Turing.MultiTapeTM.ComputableInPolyTime.untag`: reading the second component at a fixed index.

## Implementation notes

This module stages results for
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma`, beside
`Turing.MultiTapeTM.ComputableInPolyTime.sigmaView` and
`Turing.MultiTapeTM.ComputableInPolyTime.sigmaFst`.
-/

public section

namespace Turing.MultiTapeTM

variable {κ : Type} {Z : κ → Type}

-- frontier: `untag` and `untag_mk` are Christian Reitwiessner's, stated as in cslib-frontier's
-- `Complexity/InSpace/FiniteSigma`. That module does not expose the body of `untag`, and
-- `untag_mk` is its only equation for it, while `ComputableInPolyTime.untag` below also needs the
-- value at another index. Delete both here at a pin where that module states that value.
open Classical in
/-- The value of a tagged value, if it has the type `k`. -/
noncomputable def untag (k : κ) (x : Σ k, Z k) : Option (Z k) :=
  if h : x.1 = k then some (h ▸ x.2) else none

theorem untag_mk (k : κ) (z : Z k) : untag k ⟨k, z⟩ = some z := by simp [untag]

namespace ComputableInPolyTime

variable {ι : Type} {β : ι → Type} (encI : ι ↪ List Bool) (enc : ∀ i, β i ↪ List Bool)

/-- Pair a value with a fixed index, under any family of encodings. The word of `⟨i, b⟩` is the
fixed frame of `i` followed by the word of `b`. -/
@[fun_prop]
theorem sigmaMk (i : ι) :
    ComputableInPolyTime (Sigma.mk i : β i → Σ i, β i) (enc i) (encSigma encI enc) :=
  ((const i).prod id').of_enc_eq fun _ => rfl

/-- Read the second component of a dependent pair at a fixed index, under any family of
encodings: the value if the index is `i`, and `none` otherwise. The machine compares the encoded
index with that of `i` and keeps the word after its frame. -/
@[fun_prop]
theorem untag (i : ι) :
    ComputableInPolyTime (MultiTapeTM.untag i : (Σ i, β i) → Option (β i)) (encSigma encI enc)
      (encOption (enc i)) := by
  classical
  have hword := (sigmaView encI encBits (fun i b => enc i b) fun _ _ => rfl).snd'
  refine (ite ((sigmaFst encI enc).decide_eq' (const i)) ((optionSome encBits).comp hword)
    (const none)).of_enc_eq ?_
  rintro ⟨j, b⟩
  by_cases h : j = i
  · subst h
    simp [untag_mk]
  · simp [MultiTapeTM.untag, h]

end ComputableInPolyTime

end Turing.MultiTapeTM

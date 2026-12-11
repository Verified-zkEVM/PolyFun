/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Free
public import ToCslib.Control.Monad.Iterate

/-!
# Words of bits drawn by a bit program

`FreeM.sampleBits coin n` draws a word of `n` bits in order, running the program `coin` once per
bit. It is the counted loop from the empty word whose step draws a bit and appends it
(`FreeM.sampleBits_eq_iterateM`), and substituting a free handler into it substitutes into the coin
(`FreeM.liftM_sampleBits_eq_sampleBits_liftM`). Against a handler that answers the coin with a
fair bit, PolyFunFrontier identifies it with cslib-frontier's fair-word sampler.

## Main definitions

* `PFunctor.FreeM.sampleBits`: a word of bits, one run of the bit program per bit.

## Main statements

* `PFunctor.FreeM.sampleBits_eq_iterateM`: the word is a counted loop that appends one bit per
  round.
* `PFunctor.FreeM.liftM_sampleBits_eq_sampleBits_liftM`: substituting a free handler substitutes
  into the coin.
-/

public section

namespace PFunctor.FreeM

/-- Draw a word in sampling order, running the given bit program once per output bit. -/
@[expose] def sampleBits {P : PFunctor} (coin : P.FreeM Bool) : Nat → P.FreeM (List Bool)
  | 0 => pure []
  | n + 1 => do
    let bit ← coin
    return bit :: (← sampleBits coin n)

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

end PFunctor.FreeM

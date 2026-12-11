/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Control.Monad.Iterate

/-!
# Canaries for monadic iteration

`Nat.map_iterateM_of_leftInverse` moves a map with a left inverse through a loop. The test moves
the embedding of the natural numbers into the integers through a counting loop in `Option`, and
checks both sides on a concrete count. The test fails if the lemma comes to need more than a left
inverse, or if `Nat.iterateM` stops counting `n` steps.
-/

public section

namespace PolyFunTest.ToCslib.Iterate

/-- Add one, in `Option`. -/
def succOpt (a : Nat) : Option Nat := some (a + 1)

example : Int.ofNat <$> Nat.iterateM 3 succOpt 0 =
    Nat.iterateM 3 (fun b : Int => Int.ofNat <$> succOpt b.toNat) (Int.ofNat 0) :=
  Nat.map_iterateM_of_leftInverse (fun _ => rfl) 3 0

example : Nat.iterateM 3 (fun b : Int => Int.ofNat <$> succOpt b.toNat) (Int.ofNat 0) = some 3 :=
  rfl

end PolyFunTest.ToCslib.Iterate

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Parity
import Mathlib.Data.Fintype.Pi

/-!
# A three-bit function that forces three reads

Changing one bit at a time can witness sensitivity to at most two bits at any given input.
Every program computing the function must still read all three bits on some accepting input.
For a function accepting four inputs, a single read can suffice.
-/

public section

open PFunctor FreeM Path

namespace PolyFunTest.Parity

/-- Three requests, each answered by one bit. -/
abbrev bits : PFunctor.{0, 0} := ⟨Fin 3, fun _ => Bool⟩

private def accept (x : Fin 3 → Bool) : Bool := x 0 && (x 1 || x 2)

-- One program realizing the specification stops as soon as the first bit is false.
private def readBits : FreeM bits Bool :=
  .liftBind 0 fun x =>
    if x then .liftBind 1 fun y => if y then pure true else FreeM.lift (P := bits) 2
    else pure false

example : ∀ x : Fin 3 → Bool, output readBits (ofHandler x readBits) = accept x := by
  decide +kernel

-- At every input there is a bit that can change without affecting the output.
example (x : Fin 3 → Bool) : ∃ i, accept (Function.update x i (!(x i))) = accept x := by
  by_cases h₁ : x 1 = true
  · exact ⟨2, by simp [accept, h₁]⟩
  by_cases h₂ : x 2 = true
  · exact ⟨1, by simp [accept, h₂]⟩
  exact ⟨0, by simp [accept, Bool.eq_false_iff.mpr h₁, Bool.eq_false_iff.mpr h₂]⟩

-- Three of the eight inputs are accepted. The program can choose its order of reads
-- adaptively, repeat reads or stop as soon as its answer is determined.
example (p : FreeM bits Bool) (correct : ∀ x, output p (ofHandler x p) = accept x) :
    ∃ x, accept x = true ∧ ∀ i, i ∈ positions p (ofHandler x p) := by
  refine exists_forall_mem_positions_of_odd_card (P := bits) id (fun x => x)
    p (fun x => accept x = true) (fun _ _ _ h => h) ?_ ?_
  · intro x y h
    rw [← correct, ← correct y, h]
    exact id
  · rw [Nat.card_eq_fintype_card, show Fintype.card {x // accept x = true} = 3 by decide +kernel]
    decide

-- Accepting an even number of inputs need not force a full visit.
example : Fintype.card {x : Fin 3 → Bool // x 0 = true} = 4 ∧
    ∃ p : FreeM bits Bool, ∀ x : Fin 3 → Bool,
      output p (ofHandler x p) = x 0 ∧ positions p (ofHandler x p) = [0] :=
  ⟨by decide +kernel, FreeM.lift (P := bits) 0, fun _ => ⟨rfl, rfl⟩⟩

end PolyFunTest.Parity

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

public import PolyFun.Realizability.Loop.Iterate
public import PolyFun.Realizability.Loop.List
public import PolyFunFrontier.Realizability.MultiTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Lists and counts for loops at polynomial time

The loops over lists and counts, `PolyRun.foldlM`, `PolyRun.findSomeM?` and `PolyRun.iterateM` in
`PolyFun/Realizability/Loop/List.lean` and `PolyFun/Realizability/Loop/Iterate.lean`, ask for a
representation of lists or of counts with an admissible case analysis, and sizes that grow with each
element of a list or are monotone in a count. At `StepClass.multiTapePolyTime`, Frontier's framed
lists, unary numbers and binary numbers are such representations: the case analyses come from
Frontier's rules for the optional head and the tail of a framed list, for equality and subtraction
of unary numbers, and for comparison and subtraction of binary numbers. A unary count is its own
size, so the steps left bound the steps of `PolyRun.iterateM` by a polynomial in the size of the
input. A binary count is not, so a loop over it needs another rank. A search also dispatches on an
optional value, which Frontier's option elimination makes admissible.

## Main statements

* `PFunctor.StepClass.isListRep_encList`: framed lists represent lists for loops.
* `PFunctor.StepClass.isNatRep_encUnary`: unary numbers represent counts for loops.
* `PFunctor.StepClass.size_encUnary`: a unary count is its own size.
* `PFunctor.StepClass.isNatRep_encNat`: binary numbers represent counts for loops.
* `PFunctor.StepClass.optionCases_mem_multiTapePolyTime`: the case analysis of an optional value
  that `PolyRun.findSomeM?` takes is admissible.
-/

public section

namespace PFunctor.StepClass

open Turing.MultiTapeTM

/-- Framed lists represent lists for loops: the case analysis into the empty list or a head and a
tail reads the optional head and drops it, and each element adds its framed encoding to the size
of the list. -/
theorem isListRep_encList {α : Type} (enc : α ↪ List Bool) :
    IsListRep (C := multiTapePolyTime) enc (encList enc) where
  cases_mem := by
    refine ComputableInPolyTime.optionElimWithInput (encB := enc) (value := List.head?)
      (fallback := fun list ↦ Sum.inl list)
      (body := fun list head ↦ (Sum.inr (head, list.tail) : List α ⊕ (α × List α))) ?_ ?_ ?_
    · exact ComputableInPolyTime.listHead?WithInput .id'
    · exact (ComputableInPolyTime.sumInl _ _).comp .id'
    · exact (ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.snd _ _).prod
        ((ComputableInPolyTime.listTail enc).comp (ComputableInPolyTime.fst _ _)))
  size_lt_size_cons head tail := by
    change (encList enc tail).length < (encList enc (head :: tail)).length
    simp only [length_encList, List.map_cons, List.sum_cons]
    omega

/-- A unary count is its own size. -/
@[simp]
theorem size_encUnary (count : ℕ) : HasSize.size (C := multiTapePolyTime) encUnary count = count :=
  List.length_replicate

/-- Unary numbers represent counts for loops: the test for zero and the predecessor are Frontier's
equality and subtraction of unary numbers, and each step adds one bit. -/
theorem isNatRep_encUnary : IsNatRep (C := multiTapePolyTime) encUnary where
  cases_mem :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.unary_decide_eq .id' (.const 0))
      ((ComputableInPolyTime.sumInl _ _).comp .id')
      ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.unary_sub' .id' (.const 1)))).of_enc_eq fun count ↦
      congrArg _ (by by_cases h : count = 0 <;> simp [h])
  size_mono _ _ hle := by
    simpa only [size_encUnary] using hle

/-- Binary numbers represent counts for loops: the test for zero and the predecessor are Frontier's
comparison and subtraction of binary numbers, and a larger number has at least as many digits. -/
theorem isNatRep_encNat : IsNatRep (C := multiTapePolyTime) encNat where
  cases_mem :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' (.const 0) .id')
      ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.binary_sub' .id' (.const 1)))
      ((ComputableInPolyTime.sumInl _ _).comp .id')).of_enc_eq fun count ↦
      congrArg _ (by by_cases h : count = 0 <;> simp [h, Nat.pos_iff_ne_zero])
  size_mono _ _ hle := by
    change (encNat _).length ≤ (encNat _).length
    simp only [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hle

/-- The case analysis of an optional value into itself, when absent, or its value, when present,
is admissible. This is the hypothesis `hfound` of `PolyRun.findSomeM?`. -/
theorem optionCases_mem_multiTapePolyTime {β : Type} (enc : β ↪ List Bool) :
    ComputableInPolyTime (fun found : Option β ↦ found.elim (Sum.inl found) Sum.inr)
      (encOption enc) (encSum (encOption enc) enc) :=
  ComputableInPolyTime.optionElimWithInput (encB := enc) (body := fun _ value ↦
      (Sum.inr value : Option β ⊕ β))
    .id' ((ComputableInPolyTime.sumInl _ _).comp .id')
    ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.snd _ _))

end PFunctor.StepClass

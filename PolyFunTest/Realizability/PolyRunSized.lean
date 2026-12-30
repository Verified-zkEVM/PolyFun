/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.PolyRunSized
public import PolyFunTest.Realizability.PolyRunInvariance

/-!
# Polynomial runs and sized cost contracts

On the `polySize` fixture of `PolyFunTest.Realizability.PolyRunClosure`, the run `callRun` of the
call `n`, answered by some `b ≤ n`, gives the unit-price contract of its measured program, answered
by `0`. That contract, with the run's realization and space and the progress that the allowed answer
`0` gives, gives the run back. These checks fail if either direction gains a hypothesis that this
call cannot meet.

The last section is the counterexample to the converse without progress, in `zeroSizes`, where
every function is admissible and every size is zero. The program `chain n` makes `n` calls whose one
answer is allowed, then a call whose one answer is not. It has no completed path along allowed
answers, so it meets the contract with envelope `0`; its canonical machine is admissible, and its
reachable states have size `0`. Its unit-charge cost is `n + 1`, which no bound in a size that is
always zero covers, so it has no polynomial run. Every hypothesis of
`isPolyRealizableOn_of_polyCostUnder` but progress holds and its conclusion fails, so the theorem
cannot drop progress.
-/

@[expose] public section

namespace PFunctor.PolyRunSizedTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest PolyRunInvarianceTest

/-! ## Both directions on one call -/

/-- The run of the call gives the unit-price contract of its measured program. -/
theorem call_polyCostUnder :
    ((FreeM.MeasuredProgram.ofFamily (fun n => (FreeM.lift (P := counter) n).bind
      fun direction => FreeM.pure (n + direction)) (fun _ _ => 0) fun _ => 1).contramap
        (Subtype.val : ↥(Set.univ : Set ℕ) → ℕ)).PolyCostUnder (fun _ => allows)
          fun input => HasSize.size bd.input input.val :=
  callRun.polyCostUnder (PolyRun.implements_call hquery hanswer htag _) _

/-- The contract, with progress, the run's realization and its space, gives a polynomial run. -/
example : IsPolyRealizableOn polySize bd allows Set.univ fun n =>
    (FreeM.lift (P := counter) n).bind fun direction => FreeM.pure (n + direction) :=
  isPolyRealizableOn_of_polyCostUnder callRun.toRealization
    (PolyRun.implements_call hquery hanswer htag _) _ call_polyCostUnder
    (fun _ _ => FreeM.programProgress_restrict_of_forall_exists fun n => ⟨0, Nat.zero_le n⟩)
    ⟨callRun.space, callRun.space_poly, callRun.space_le⟩

/-! ## Without progress -/

/-- Two calls with one answer each. -/
abbrev deadEnd : PFunctor.{0, 0} := ⟨Bool, fun _ => Unit⟩

/-- Only the call `true` has an allowed answer. -/
def allowsTrue : ∀ position, deadEnd.B position → Prop := fun position _ => position = true

/-- `n` calls `true`, then the call `false`. -/
def chain : ℕ → FreeM deadEnd Unit
  | 0 => FreeM.liftBind false fun _ => FreeM.pure ()
  | n + 1 => FreeM.liftBind true fun _ => chain n

/-- The boundary of `chain` in `zeroSizes`. -/
def bdZero : Boundary zeroSizes deadEnd ℕ Unit :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- Along allowed answers, `chain n` has no completed path. -/
theorem isEmpty_path_chain (n : ℕ) : IsEmpty (FreeM.Path ((chain n).restrict allowsTrue)) := by
  induction n with
  | zero => exact ⟨fun path => Bool.false_ne_true path.1.property⟩
  | succ n ih => exact ⟨fun path => ih.false path.2⟩

/-- The unit-charge cost of `chain n` along allowed answers is `n + 1`: the dead end counts. -/
theorem costUnder_chain (n : ℕ) :
    FreeM.costUnder (fun _ => (1 : ℕ∞)) allowsTrue (chain n) = n + 1 := by
  induction n with
  | zero =>
    rw [chain, FreeM.costUnder_liftBind]
    simp [allowsTrue]
  | succ n ih =>
    rw [chain, FreeM.costUnder_liftBind]
    simp [allowsTrue, ih, add_comm]

/-- `chain` meets the contract with envelope `0`, its canonical machine is admissible with
reachable states of size `0`, and its restricted programs lack progress, but it has no polynomial
run. -/
example :
    ((FreeM.MeasuredProgram.ofFamily chain (fun _ _ => ()) fun _ => 1).contramap
        (Subtype.val : ↥(Set.univ : Set ℕ) → ℕ)).PolyCostUnder (fun _ => allowsTrue)
          (fun input => HasSize.size bdZero.input input.val) ∧
      (ofFreeM chain).Implements chain ∧
      ¬ ((chain 0).restrict allowsTrue).ProgramProgress ∧
      ¬ IsPolyRealizableOn zeroSizes bdZero allowsTrue Set.univ chain := by
  refine ⟨⟨0, fun input path => ((isEmpty_path_chain input.val).false path).elim⟩,
    implements_ofFreeM chain,
    fun h => (isEmpty_path_chain 0).false h.nonempty_path.some, ?_⟩
  rintro ⟨R, hR⟩
  obtain ⟨c, d, hc⟩ := R.rounds_poly
  have hle := (R.costUnder_le_rounds hR (Set.mem_univ c)).trans
    (Nat.cast_le.2 ((hc c).trans_eq (show c * (HasSize.size bdZero.input c + 1) ^ d = c by
      change c * (0 + 1) ^ d = c
      simp)))
  rw [costUnder_chain] at hle
  exact absurd (by exact_mod_cast hle : c + 1 ≤ c) (Nat.not_succ_le_self c)

/-- The canonical machine of `chain` is admissible in `zeroSizes`, and its reachable states have
size at most `0`: the hypotheses of `isPolyRealizableOn_of_polyCostUnder` other than progress. -/
example : ∃ realization : Realization zeroSizes bdZero, realization.machine.Implements chain ∧
    ∃ bound : ℕ → ℕ, IsPolyBounded bdZero.input bound ∧ ∀ input ∈ (Set.univ : Set ℕ), ∀ reached,
      realization.machine.ReachableUnder allowsTrue (realization.machine.init input) reached →
        HasSize.size realization.state reached ≤ bound input :=
  ⟨⟨ofFreeM chain, fun _ => 0, trivial, trivial, trivial⟩, implements_ofFreeM chain,
    fun _ => 0, isPolyBounded_const _ 0, fun _ _ _ _ => le_rfl⟩

end PFunctor.PolyRunSizedTest

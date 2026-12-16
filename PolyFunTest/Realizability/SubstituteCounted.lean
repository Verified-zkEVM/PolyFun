/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Substitute.Counted
public import PolyFunTest.Realizability.Substitute

/-!
# Substitution with rounds from a demand certificate

On the fixture of `PolyFunTest/Realizability/Substitute.lean`, `twoStep` makes two calls at each
request: a demand of two units of one resource. The program `n ↦ lift n >>= pure (n + ·)` makes
one call. `PolyRun.substituteDemand` takes all its hypotheses on this pair, and its rounds are
`2 * 1 + 1 = 3`. The composite makes three calls along an allowed branch, so these rounds are tight:
the first check fails if the rounds grow, and no correct rounds can drop the calls `tick`.

The last check fails if `PolyRun.substituteDemand` drops unit domination of the source (`hc`). An
implementation that answers without calls, at price zero, meets every other hypothesis with the
budget zero, but the composite still makes the call `tick`.
-/

@[expose] public section

namespace PFunctor.SubstituteCountedTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest PolyRunLoopTest
  DerivationTest SubstituteTest

/-- One resource, at one unit per call. -/
abbrev unitPrice : counter.A → Unit → ℕ := fun _ _ => 1

/-- `twoStep` demands two units of the target resource per unit of the source resource. -/
theorem twoStep_isChargeBoundUnder (position : counter.A) :
    (twoStep position).IsChargeBoundUnder unitPrice allows
      (∑ i, unitPrice position i • fun _ : Unit => (2 : ℕ)) :=
  ⟨fun _ => by simp, fun _ _ => ⟨fun _ => by simp, fun _ _ => fun _ => by simp⟩⟩

/-- The program makes one call along every branch. -/
theorem program_isChargeBoundUnder (n : ℕ) :
    (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)).IsChargeBoundUnder
      unitPrice (twoStep.answersUnder allows) fun _ => 1 :=
  ⟨fun _ => by simp, fun _ _ => fun _ => by simp⟩

/-! `PolyRun.substituteDemand_rounds` rewrites only a run whose proof arguments have the types the
lemma expects, up to reducible unfolding. `simp` and `rw` check the type of each proof argument when
they match it. `hzero` states the tick map at `id` rather than `bd.pos`, `htag` states the tag test
at `bd` rather than `bd.withInterface bd.pos bd.idx`, and `le_rfl` proves `1 ≤ 1` rather than
`1 ≤ ∑ i, unitPrice position i`. Each agrees with the expected type only after unfolding `bd`,
`Boundary.withInterface` or the sum, so the run below is built from these restatements. -/

/-- The tick map `0` into `bd.pos`. -/
theorem hzeroPos {α : Type} (inputRep : polySize.Str α) :
    polySize.Hom inputRep bd.pos fun _ => (0 : ℕ) :=
  hzero inputRep

/-- The tag test of `bd`, at the boundary of the substituted run. -/
theorem htagSelf :
    (Lens.id counter).IsAdmissible polySize (bd.withInterface bd.pos bd.idx) bd.pos bd.idx :=
  htag

/-- Every call costs one unit under `unitPrice`. -/
theorem one_le_sum_unitPrice (position : counter.A) : 1 ≤ ∑ i, unitPrice position i :=
  le_rfl

/-- The substituted program has a run with `3` rounds, from the demand of `twoStep`. -/
example : ∃ R : PolyRun polySize (bd.withInterface bd.pos bd.idx) allows Set.univ,
    R.machine.Implements (fun n => (FreeM.lift (P := counter) n >>= fun direction =>
      pure (n + direction)).liftM (twoStep.thenTick 0)) ∧ ∀ n, R.rounds n = 3 := by
  obtain ⟨R, hR⟩ := hprogram
  obtain ⟨RN, hRN⟩ := himpl
  have hcalls : ∀ input ∈ (Set.univ : Set ℕ), ((FreeM.lift (P := counter) input >>=
      fun direction => pure (input + direction)).restrict (twoStep.answersUnder allows)).CallsIn
        (Set.univ : Set counter.A) := fun _ _ => FreeM.callsIn_univ _
  refine ⟨R.substituteDemand hR RN hRN hcalls (hzeroPos _) htagSelf
      (fun _ _ => 2) twoStep_isChargeBoundUnder one_le_sum_unitPrice one_le_sum_unitPrice
      (fun _ _ => 1) (fun n _ => program_isChargeBoundUnder n)
      (fun _ => isPolyBounded_const _ 1),
    R.implements_substitute hR RN hRN hcalls (hzeroPos _) htagSelf,
    fun _ => by simp [PolyRun.substituteDemand_rounds, Matrix.vecMul, dotProduct]⟩

/-- Along an allowed branch the substituted program makes three calls, so the rounds `3` are
tight. -/
example : ¬ ((FreeM.lift (P := counter) 0 >>= fun direction => pure (0 + direction)).liftM
    (twoStep.thenTick 0)).IsChargeBoundUnder (fun _ => (1 : ℕ)) allows 2 := by
  rintro ⟨-, h⟩
  obtain ⟨-, h⟩ := h 0 le_rfl
  obtain ⟨h, -⟩ := h 0 le_rfl
  exact absurd h (by decide)

/-- Answer every request with `0`, without calls. -/
def answerZero : Handler (FreeM counter) counter where
  toFun _ := pure 0

/-- At price zero, a call answered by `answerZero` meets the budget zero, but the composite still
makes the call `tick`. -/
example : (answerZero 0).IsChargeBoundUnder unitPrice allows
      (∑ i, (fun _ _ => 0 : counter.A → Unit → ℕ) 0 i • fun _ : Unit => 0) ∧
    (FreeM.lift (P := counter) 0).IsChargeBoundUnder (fun _ _ => (0 : ℕ))
      (answerZero.answersUnder allows) (fun _ : Unit => 0) ∧
    ¬ ((FreeM.lift (P := counter) 0).liftM (answerZero.thenTick 0)).IsChargeBoundUnder
      (fun _ => (1 : ℕ)) allows 0 := by
  refine ⟨fun _ => by simp, ⟨fun _ => by simp, fun _ _ => fun _ => by simp⟩, ?_⟩
  rintro ⟨h, -⟩
  exact absurd h (by decide)

end PFunctor.SubstituteCountedTest

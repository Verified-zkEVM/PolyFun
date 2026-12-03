/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Loop
public import PolyFun.Realizability.PolyRunClosure
public import ToCslib.Control.Monad.Iterate

/-!
# Loops a counted number of times

This file gives the polynomial run of a monadic step repeated a number of times computed from the
input, `Nat.iterateM`, defined in `ToCslib/Control/Monad/Iterate.lean`. The step is a polynomial
run that may make calls. The run is `PolyRun.loop`, in `PolyFun/Realizability/Loop.lean`, on a
body built from `PolyRun.branch`, `PolyRun.ofFn`, `PolyRun.precomp`, `PolyRun.withInput` and
`PolyRun.mapResult`, defined in `PolyFun/Realizability/PolyRunClosure.lean`. Its loop state is the
number of steps left and the current value.

The number of steps is a loop measure, so the rounds are polynomial only when the count is
polynomial in the size of the input, as it is for a count written in unary.
`StepClass.IsNatRep natRep` states what the loop needs of a representation of counts: an
admissible test for zero with the predecessor, and a size that grows with the count. The count is
then at most its size.

The loop makes the call `tick` after each step, so the program that the run implements is
`Nat.iterateM` of the step followed by that call. Counts and the loop states that hold them are
values in `Type`, so the file works at universe `0`.

## Main definitions

* `PFunctor.StepClass.IsNatRep`: a representation of counts with an admissible test for zero and
  sizes that grow with the count.
* `PFunctor.DynSystem.DynComputation.PolyRun.iterate`: the polynomial run of a step repeated a
  counted number of times.

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.implements_iterate`: the run implements
  `Nat.iterateM` of the step followed by a call to `tick`.
-/

@[expose] public section

universe v

namespace PFunctor

namespace StepClass

variable {C : StepClass.{0, v}} [S : C.HasSum] [C.HasSize]

/-- `natRep` represents counts, for loops that run a counted number of times. The test that
returns zero on the left and the predecessor of a positive count on the right is admissible, and
the size grows with the count. -/
structure IsNatRep (natRep : C.Str ℕ) : Prop where
  /-- The test for zero, with the predecessor of a positive count, is admissible. -/
  cases_mem : C.Hom natRep (S.sum natRep natRep)
    fun count ↦ if count = 0 then Sum.inl count else Sum.inr (count - 1)
  /-- A count is smaller than its successor. -/
  size_lt_size_succ : ∀ count, HasSize.size natRep count < HasSize.size natRep (count + 1)

namespace IsNatRep

variable {natRep : C.Str ℕ}

/-- The size of a count is monotone in the count. -/
theorem size_le_size (h : IsNatRep natRep) {count count' : ℕ} (hle : count ≤ count') :
    HasSize.size natRep count ≤ HasSize.size natRep count' :=
  (strictMono_nat_of_lt_succ h.size_lt_size_succ).monotone hle

/-- A count is at most its size. -/
theorem le_size (h : IsNatRep natRep) (count : ℕ) : count ≤ HasSize.size natRep count :=
  (strictMono_nat_of_lt_succ h.size_lt_size_succ).id_le count

end IsNatRep

end StepClass

namespace DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{0, 0}} {α β : Type} {C : StepClass.{0, v}} [P : C.HasProd]
  [S : C.HasSum] [C.HasSize] {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop}
  {tick : p.A} {natRep : C.Str ℕ}

namespace PolyRun

/-- Each iteration that continues keeps the count below the starting count and the value in the
invariant at the count left, and lowers the count. -/
theorem wpFold_iterateBody {count : α → ℕ} {invariant : α → β → ℕ → Prop} {step : β → FreeM p β}
    (invariant_step : ∀ input value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step value) fun value' ↦
          invariant input value' left)
    (input : α) (state : ℕ × β) (hstate : state.1 ≤ count input ∧ invariant input state.2 state.1) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (if state.1 = 0 then FreeM.pure (Sum.inr state.2)
        else FreeM.map (fun value ↦ Sum.inl (state.1 - 1, value)) (step state.2))
      (Sum.elim (fun next ↦ (next.1 ≤ count input ∧ invariant input next.2 next.1) ∧
        next.1 < state.1) fun _ ↦ True) := by
  rcases state with ⟨_ | left, value⟩
  · trivial
  · refine (FreeM.wpFold_map _ _ _ _).mpr (FreeM.wpFold_mono (OpSpec.demonicUnder_mono allows) _
      (fun value' hvalue' ↦ ⟨⟨by dsimp only at hstate ⊢; omega, hvalue'⟩, by dsimp only; omega⟩)
      (invariant_step input value left hstate.1 hstate.2))

/-! ## Case analyses of the loop state -/

omit [C.HasSize] in
/-- The step of an iteration hands back the count left with the new value. -/
theorem iterateNext_mem :
    C.Hom (P.prod bd.out (P.prod natRep bd.out)) (S.sum (P.prod natRep bd.out) bd.out)
      fun result ↦ Sum.inl (result.2.1, result.1) :=
  C.comp_mem
    (P.pair_mem
      (C.comp_mem (P.snd_mem bd.out (P.prod natRep bd.out)) (P.fst_mem natRep bd.out))
      (P.fst_mem bd.out (P.prod natRep bd.out)))
    (S.inl_mem (P.prod natRep bd.out) bd.out)

variable [C.IsDistributive]

/-- The case analysis of an iteration's loop state: the value when no step is left, and the count
left after one more step, with the value, otherwise. -/
theorem iterateTest_mem (hrep : IsNatRep natRep) :
    C.Hom (P.prod natRep bd.out) (S.sum bd.out (P.prod natRep bd.out))
      fun state ↦ if state.1 = 0 then Sum.inl state.2 else Sum.inr (state.1 - 1, state.2) :=
  (C.comp_mem
    (IsDistributive.withInput_mem (C.comp_mem (P.fst_mem natRep bd.out) hrep.cases_mem))
    (S.elim_mem
      (C.comp_mem
        (C.comp_mem (P.snd_mem natRep (P.prod natRep bd.out)) (P.snd_mem natRep bd.out))
        (S.inl_mem bd.out (P.prod natRep bd.out)))
      (C.comp_mem
        (P.pair_mem (P.fst_mem natRep (P.prod natRep bd.out))
          (C.comp_mem (P.snd_mem natRep (P.prod natRep bd.out)) (P.snd_mem natRep bd.out)))
        (S.inr_mem bd.out (P.prod natRep bd.out))))).congr
    fun state ↦ by by_cases h : state.1 = 0 <;> simp [h]

variable [O : C.HasOption] [C.IsPolySize]

omit [C.IsDistributive] in
/-- The loop states of an iteration have size polynomial in the input. -/
theorem exists_size_iterate_state_le (hrep : IsNatRep natRep) {count : α → ℕ}
    (hcount : C.Hom bd.input natRep count) (invariant : α → β → ℕ → Prop)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input value left, invariant input value left → HasSize.size bd.out value ≤ bound input) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input (state : ℕ × β), state.1 ≤ count input ∧ invariant input state.2 state.1 →
        HasSize.size (P.prod natRep bd.out) state ≤ bound input := by
  obtain ⟨valueBound, hvaluePoly, hvalue⟩ := invariant_le
  obtain ⟨c, d, hpair⟩ := IsPolySize.size_prod_le natRep bd.out
  refine ⟨fun input ↦ c * (HasSize.size natRep (count input) + valueBound input + 1) ^ d,
    (hcount.isPolyBounded_size.add hvaluePoly).mul_succ_pow c d, fun input state hstate ↦ ?_⟩
  refine (hpair state.1 state.2).trans ?_
  dsimp only
  gcongr
  · exact hrep.size_le_size hstate.1
  · exact hvalue input state.2 state.1 hstate.2

variable [DecidableEq p.A]

/-- The body of an iteration, on the loop state of the count left and the current value. With no
step left it returns the value. Otherwise it runs the step `R` on the value, and hands back the
new value with one step fewer. -/
noncomputable def iterateBody (hrep : IsNatRep natRep)
    (R : PolyRun C (bd.withInput bd.out) allows) :
    PolyRun C ((bd.withInput (P.prod natRep bd.out)).withOut
      (S.sum (P.prod natRep bd.out) bd.out)) allows :=
  (ofFn (bd := (bd.withInput bd.out).withOut (S.sum (P.prod natRep bd.out) bd.out))
    (S.inr_mem (P.prod natRep bd.out) bd.out)).branch (inputRep := P.prod natRep bd.out)
    ((R.precomp (P.snd_mem natRep bd.out)).withInput.mapResult iterateNext_mem)
    (iterateTest_mem hrep)

/-- The body of an iteration returns the value when no step is left, and otherwise runs the step
on the value and hands back its result with one step fewer. -/
theorem implements_iterateBody (hrep : IsNatRep natRep)
    (R : PolyRun C (bd.withInput bd.out) allows) {step : β → FreeM p β}
    (hstep : R.machine.Implements step) :
    (iterateBody hrep R).machine.Implements fun state ↦
      if state.1 = 0 then FreeM.pure (Sum.inr state.2)
        else FreeM.map (fun value ↦ Sum.inl (state.1 - 1, value)) (step state.2) := by
  have h := implements_branch (allows := allows)
    (ofFn (bd := (bd.withInput bd.out).withOut (S.sum (P.prod natRep bd.out) bd.out))
      (S.inr_mem (P.prod natRep bd.out) bd.out))
    ((R.precomp (P.snd_mem natRep bd.out)).withInput.mapResult iterateNext_mem)
    (iterateTest_mem hrep) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hstep)))
  intro state
  refine (h state).trans ?_
  by_cases hzero : state.1 = 0
  · simp only [hzero, ↓reduceIte]
    rfl
  · simp only [hzero, ↓reduceIte]
    exact congrArg FreeM.toResumption (FreeM.map_map _ _ _)

variable (hrep : IsNatRep natRep) (R : PolyRun C (bd.withInput bd.out) allows)
  {step : β → FreeM p β} (hstep : R.machine.Implements step)
  (htick : C.Hom (P.prod natRep bd.out) bd.pos fun _ ↦ tick)
  (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) {count : α → ℕ}
  (hcount : C.Hom bd.input natRep count) {init : α → β} (hinit : C.Hom bd.input bd.out init)
  (invariant : α → β → ℕ → Prop)
  (invariant_init : ∀ input, invariant input (init input) (count input))
  (invariant_step : ∀ input value left, left + 1 ≤ count input → invariant input value (left + 1) →
    FreeM.wpFold (OpSpec.demonicUnder allows) (step value) fun value' ↦ invariant input value' left)
  (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
    ∀ input value left, invariant input value left → HasSize.size bd.out value ≤ bound input)

/-- The polynomial run of the step run `R`, which implements `step`, repeated `count input` times
from `init input`. The run is `PolyRun.loop` on `iterateBody`, whose loop state is the count left
and the current value, and it makes the call `tick` after each step.

`invariant input value left` relates the value to the number of steps left, and bounds it. It holds
of `init input` and `count input`. A step from a value in it with `left + 1` steps left returns,
along allowed answers, only values in it with `left` steps left. It bounds the size of a value by a
polynomial in the size of the input. -/
noncomputable def iterate : PolyRun C bd allows :=
  loop (implements_iterateBody hrep R hstep) htick htag (P.pair_mem hcount hinit)
    (fun input state ↦ state.1 ≤ count input ∧ invariant input state.2 state.1)
    (fun input ↦ ⟨le_rfl, invariant_init input⟩) Prod.fst (wpFold_iterateBody invariant_step)
    (exists_size_iterate_state_le hrep hcount invariant invariant_le)
    (hcount.isPolyBounded_size.mono fun input ↦ hrep.le_size (count input))

/-- The run of an iteration implements `Nat.iterateM` of the step followed by a call to `tick`,
`count input` times from `init input`. -/
theorem implements_iterate :
    (iterate hrep R hstep htick htag hcount hinit invariant invariant_init invariant_step
      invariant_le).machine.Implements fun input ↦
        Nat.iterateM (count input) (fun value ↦ (step value).bind fun value' ↦
          (FreeM.lift tick).bind fun _ ↦ FreeM.pure value') (init input) := by
  refine implements_loop (implements_iterateBody hrep R hstep) htick htag
    (P.pair_mem hcount hinit) _ _ _ (wpFold_iterateBody invariant_step)
    (exists_size_iterate_state_le hrep hcount invariant invariant_le) _
    (program := fun state ↦ Nat.iterateM state.1 (fun value ↦ (step value).bind fun value' ↦
      (FreeM.lift tick).bind fun _ ↦ FreeM.pure value') state.2) ?_
  rintro ⟨_ | count', value⟩
  · rfl
  · rw [Nat.iterateM_succ_bind]
    change ((step value).bind _).bind _ = (FreeM.map _ (step value)).bind _
    rw [FreeM.bind_map, FreeM.bind_assoc]
    refine congrArg (FreeM.bind (step value)) (funext fun value' ↦ ?_)
    exact FreeM.liftBind_bind tick _ _

end PolyRun

end DynSystem.DynComputation

end PFunctor

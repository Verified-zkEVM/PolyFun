/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.PolyRun
public import PolyFun.PFunctor.Free.Cost.Sized
import ToCslib.Algebra.PolynomialGrowth

/-!
# Polynomial runs and sized cost contracts

A family `program : α → FreeM p β` is a measured program through `MeasuredProgram.ofFamily`, with
the input as its view and unit prices. A polynomial run on a domain `dom` bounds the program only
at the inputs in `dom`, so the measured program reads its inputs from the subtype of `dom`
(`MeasuredProgram.contramap Subtype.val`), and their size is the encoded size `bd.input`. Over the
answers `allows` admits, at every view, this file relates the two certificates.

A polynomial run that implements the program gives the unit-price contract `PolyCostUnder`
(`PolyRun.polyCostUnder`). The rounds bound the unit-charge cost of the program
(`PolyRun.costUnder_le_rounds`), that cost bounds the charge of every completed path
(`FreeM.Path.charge_le_of_isChargeBound`), and the polynomial bound on the rounds is a
natural-number polynomial in the size.

The converse needs progress (`isPolyRealizableOn_of_polyCostUnder`). A contract bounds the charge
of completed paths, and a call with no allowed answer ends no completed path, so a contract ignores
it and every call before it on the same branch. A run counts these calls as rounds. When every
reachable call of the restricted program has an allowed answer (`FreeM.ProgramProgress`), the
completed paths bound the unit-charge cost (`FreeM.Path.isChargeBound_of_forall_charge_le`). With
an admissible realization that implements the program and a polynomial bound on its reachable
states, `isPolyRealizableOn_iff_exists_realization` then gives a polynomial run. A sufficient
condition for progress is that `allows` admits the answers of the measured program,
`allows a (answer input a)`. Without progress the converse fails: a chain of `n` calls ending in a
call with no allowed answer has no completed path, so it meets the contract with envelope `0`, and
its unit-charge cost `n + 1` has no polynomial bound in a size that does not grow with `n`
(`PolyFunTest/Realizability/PolyRunSized.lean`).

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.polyCostUnder`: a polynomial run gives the
  unit-price polynomial contract over allowed answers.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableOn_of_polyCostUnder`: the contract, with
  progress, an implementing realization and polynomially sized reachable states, gives a
  polynomial run.
-/

public section

universe u v

namespace PFunctor.DynSystem.DynComputation

open StepClass FreeM

variable {p : PFunctor.{u, u}} {α β : Type u} {C : StepClass.{u, v}}
  [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] {bd : Boundary C p α β}
  {allows : ∀ position, p.B position → Prop} {dom : Set α} {program : α → FreeM p β}

/-- A unit-charge cost in `ℕ∞` at most a natural number is the natural-number charge bound with
unit charges. -/
private theorem isChargeBoundUnder_one_iff_costUnder_le {x : FreeM p β} {n : ℕ} :
    x.IsChargeBoundUnder (fun _ => 1) allows n ↔
      FreeM.costUnder (fun _ => (1 : ℕ∞)) allows x ≤ n := by
  rw [← FreeM.isChargeBoundUnder_natCast_iff (R := ℕ∞), Nat.cast_zero]
  exact FreeM.isChargeBoundUnder_iff_costUnder_le

/-- **Runs give sized contracts.** A polynomial run on `dom` that implements `program` gives the
unit-price polynomial contract over allowed answers of the measured program of `program`, on the
inputs in `dom` and in the encoded size of the input. `answer` is any deterministic answer, which
the contract does not read. -/
theorem PolyRun.polyCostUnder [DecidableEq p.A] (R : PolyRun C bd allows dom)
    (hR : R.machine.Implements program) (answer : α → (a : p.A) → p.B a) :
    ((MeasuredProgram.ofFamily program answer fun _ => 1).contramap
      (Subtype.val : dom → α)).PolyCostUnder (fun _ => allows)
        fun input => HasSize.size bd.input input.1 := by
  obtain ⟨c, d, hrounds⟩ := R.rounds_poly
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun input path => ?_⟩
  have hcharge := isChargeBoundUnder_one_iff_costUnder_le.2 (R.costUnder_le_rounds hR input.2)
  have hpath := Path.charge_le_of_isChargeBound
    ((FreeM.isChargeBoundUnder_iff_restrict _).1 hcharge) path
  rw [zero_add] at hpath
  exact hpath.trans ((hrounds input.1).trans_eq (by simp))

/-- **Sized contracts give runs, with progress.** Suppose an admissible realization implements
`program`, every state it reaches along allowed answers from an input in `dom` has size at most a
polynomial `bound` in the input, and the measured program of `program` on the inputs in `dom` has
the unit-price polynomial contract over allowed answers, in the encoded size of the input. If
every reachable call of the restricted program at each input in `dom` has an allowed answer
(`hprogress`), then `program` has a polynomial run on `dom`. -/
theorem isPolyRealizableOn_of_polyCostUnder [DecidableEq p.A] (realization : Realization C bd)
    (hR : realization.machine.Implements program) (answer : α → (a : p.A) → p.B a)
    (hcost : ((MeasuredProgram.ofFamily program answer fun _ => 1).contramap
      (Subtype.val : dom → α)).PolyCostUnder (fun _ => allows)
        fun input => HasSize.size bd.input input.1)
    (hprogress : ∀ input ∈ dom, ((program input).restrict allows).ProgramProgress)
    (hspace : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧ ∀ input ∈ dom, ∀ reached,
      realization.machine.ReachableUnder allows (realization.machine.init input) reached →
        HasSize.size realization.state reached ≤ bound input) :
    IsPolyRealizableOn C bd allows dom program := by
  obtain ⟨q, hq⟩ := hcost
  obtain ⟨c, k, hck⟩ := q.exists_eval_le_mul_add_one_pow
  refine isPolyRealizableOn_iff_exists_realization.2 ⟨realization, hR,
    ⟨fun input => q.eval (HasSize.size bd.input input), ⟨c, k, fun _ => hck _⟩,
      fun input hinput => ?_⟩, hspace⟩
  refine isChargeBoundUnder_one_iff_costUnder_le.1
    ((FreeM.isChargeBoundUnder_iff_restrict _).2 ?_)
  exact Path.isChargeBound_of_forall_charge_le (hprogress input hinput) fun path => by
    rw [zero_add]
    exact hq ⟨input, hinput⟩ path

/-- Every reachable call of a restricted program has an allowed answer when `allows` admits an
answer at every position, such as the answer of a measured program. -/
theorem programProgress_restrict_of_forall_exists {x : FreeM p β}
    (h : ∀ position, ∃ direction, allows position direction) :
    (x.restrict allows).ProgramProgress :=
  @programProgress_of_nonempty (p.restrict allows) β (fun position =>
    let ⟨direction, hdirection⟩ := h position
    ⟨(⟨direction, hdirection⟩ : {direction // allows position direction})⟩) (x.restrict allows)

end PFunctor.DynSystem.DynComputation

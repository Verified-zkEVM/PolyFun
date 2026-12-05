/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.BoundedClosure
public import PolyFun.Realizability.Closure
public import PolyFun.Realizability.PolyRun

/-!
# Combinators for polynomial runs

Each combinator builds a `PolyRun` on the realization that `PolyFun.Realizability.Closure` gives
for the same construction, and an `implements_` theorem names the free program that its machine
implements. The rounds and the space bound come from those of the parts:

* `PolyRun.ofFn` runs an admissible map in no rounds. Its only state is the result.
* `PolyRun.mapResult` postcomposes an admissible map on results. The rounds and the space bound
  are unchanged.
* `PolyRun.precomp` precomposes an admissible map on inputs. The rounds and the space bound are
  those of the run at the mapped input.
* `PolyRun.call` makes one call computed from the input, then applies an admissible answer map. It
  takes one round. Its space bound needs a polynomial bound on the size of the result at every
  allowed answer. `PolyRun.exists_size_answer_le_of_size_idx_le` derives one from a polynomial
  bound on the size of the allowed answer indices.
* `PolyRun.withInput` carries the input beside the state and returns it with the result, in the
  same rounds.
* `PolyRun.seqComp` runs a second run at the result of a first. The second run's rounds and space
  are polynomial in the size of that result, which `PolyRun.exists_result_le` bounds by a
  polynomial in the input. `PolyRun.seqCompWithInput` is `seqComp` after `withInput`: the second
  run reads the result paired with the input.
* `PolyRun.sumElim` runs one of two runs on the payload of a sum input, and `PolyRun.branch`
  precomposes it with an admissible sum-valued test. The payload of a sum has size polynomial in
  the size of the sum, so the rounds and the space stay polynomial.
* `PolyRun.wrap` relabels a run along an admissible lens. A contract pulls every allowed answer
  back to an allowed answer of the source run. The rounds and the space bound are unchanged.
  `PolyRun.inl` and `PolyRun.inr` embed a run into a sum of interfaces.

## Main definitions

* `PFunctor.DynSystem.DynComputation.PolyRun.ofFn`: the run of an admissible map.
* `PFunctor.DynSystem.DynComputation.PolyRun.mapResult`: postcomposition on results.
* `PFunctor.DynSystem.DynComputation.PolyRun.precomp`: precomposition on inputs.
* `PFunctor.DynSystem.DynComputation.PolyRun.call`: the run of a single call.
* `PFunctor.DynSystem.DynComputation.PolyRun.withInput`: the run that keeps its input.
* `PFunctor.DynSystem.DynComputation.PolyRun.seqComp`,
  `PFunctor.DynSystem.DynComputation.PolyRun.seqCompWithInput`: sequential composition, and
  sequential composition whose second run also reads the input.
* `PFunctor.DynSystem.DynComputation.PolyRun.sumElim`,
  `PFunctor.DynSystem.DynComputation.PolyRun.branch`: case analysis on a sum input and on a test
  of the input.
* `PFunctor.DynSystem.DynComputation.PolyRun.wrap`, `PFunctor.DynSystem.DynComputation.PolyRun.inl`,
  `PFunctor.DynSystem.DynComputation.PolyRun.inr`: relabelling along a lens.

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.implements_ofFn`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_mapResult`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_precomp`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_call`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_withInput`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_seqComp`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_seqCompWithInput`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_sumElim`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_branch`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_wrap`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_inl`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_inr`: the programs the combinators run.
* `PFunctor.DynSystem.DynComputation.PolyRun.exists_size_answer_le_of_size_idx_le`: a polynomial
  bound on the size of the allowed answer indices bounds the results of an admissible answer map.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableBy_ofFn`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.mapResult`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.precomp`,
  `PFunctor.DynSystem.DynComputation.isPolyRealizableBy_call`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.bindWith`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.branch`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableBy.wrap`: the closure rules of
  `IsPolyRealizableBy`, one for each program form: a pure value, a map, a precomposition, a call, a
  bind that reads the input, a branch and a relabelling.
-/

@[expose] public section

universe u v

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β : Type u}
  {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption] [C.HasSize]
  {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop}

namespace PolyRun

/-! ## Bounds on the results of a call -/

/-- A polynomial bound on the size of the allowed answer indices bounds the results of an
admissible answer map at the allowed answers. The conclusion is the hypothesis `out_le` of
`PolyRun.call`. -/
theorem exists_size_answer_le_of_size_idx_le [C.IsPolySize] {query : α → p.A}
    {answer : α × p.Idx → β} (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (idx_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.idx ⟨query input, direction⟩ ≤ bound input) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input := by
  obtain ⟨idxBound, hidxPoly, hidx⟩ := idx_le
  obtain ⟨c₁, d₁, h₁⟩ := hanswer.isPolyBounded_size
  obtain ⟨c₂, d₂, h₂⟩ := IsPolySize.size_prod_le bd.input bd.idx
  refine ⟨fun input => c₁ * (c₂ * (HasSize.size bd.input input + idxBound input + 1) ^ d₂ + 1) ^ d₁,
    (((isPolyBounded_size bd.input).add hidxPoly).mul_succ_pow c₂ d₂).mul_succ_pow c₁ d₁,
    fun input direction hallows => (h₁ _).trans ?_⟩
  dsimp only
  gcongr
  refine (h₂ _ _).trans ?_
  gcongr
  exact hidx input direction hallows

variable [DecidableEq p.A]

/-! ## Admissible maps -/

/-- The polynomial run of an admissible map, on `Realization.ofFn`. The machine returns
`f input` at once, so the run takes no rounds and its only state is the result. -/
@[simps rounds space]
def ofFn [C.IsPolySize] {f : α → β} (hf : C.Hom bd.input bd.out f) : PolyRun C bd allows where
  toRealization := Realization.ofFn hf
  rounds _ := 0
  resolves input := resolvesInUnder_return _ allows 0 _ (f input) (view_init_ofFn f input)
  rounds_poly := isPolyBounded_const bd.input 0
  space input := HasSize.size bd.out (f input)
  space_le input reached hreach := by
    rw [hreach.eq_of_view_eq_inl (view_init_ofFn f input)]
    rfl
  space_poly := hf.isPolyBounded_size

/-- The run of an admissible map implements the program that returns its value. -/
theorem implements_ofFn [C.IsPolySize] {f : α → β} (hf : C.Hom bd.input bd.out f) :
    (ofFn (allows := allows) hf).machine.Implements fun input => FreeM.pure (f input) :=
  DynComputation.implements_ofFn f

/-! ## Result postcomposition -/

/-- Postcomposition of a polynomial run with an admissible map on results, on
`Realization.mapResult`. The machine has the same states and the same queries, so the rounds and
the space bound are unchanged. -/
@[simps rounds space]
def mapResult (R : PolyRun C bd allows) {γ : Type u} {outRep : C.Str γ} {g : β → γ}
    (hg : C.Hom bd.out outRep g) : PolyRun C (bd.withOut outRep) allows where
  toRealization := R.toRealization.mapResult hg
  rounds := R.rounds
  resolves input := (resolvesInUnder_mapResult_iff R.machine allows _ _).mpr (R.resolves input)
  rounds_poly := R.rounds_poly
  space := R.space
  space_le input reached hreach :=
    R.space_le input reached ((reachableUnder_mapResult_iff R.machine allows _ _).mp hreach)
  space_poly := R.space_poly

/-- Postcomposition maps the result of the implemented program. -/
theorem implements_mapResult (R : PolyRun C bd allows) {γ : Type u} {outRep : C.Str γ}
    {g : β → γ} (hg : C.Hom bd.out outRep g) {program : α → FreeM p β}
    (h : R.machine.Implements program) :
    (R.mapResult hg).machine.Implements fun input => FreeM.map g (program input) :=
  h.mapResult g

/-! ## Input precomposition -/

/-- Precomposition of a polynomial run with an admissible map on inputs, on
`Realization.precomp`. The machine starts where `R` starts at `f input`, so the rounds and the space
bound are those of `R` at `f input`. They stay polynomial because an admissible map grows sizes
polynomially. -/
@[simps rounds space]
def precomp [C.IsPolySize] (R : PolyRun C bd allows) {γ : Type u} {inputRep : C.Str γ}
    {f : γ → α} (hf : C.Hom inputRep bd.input f) : PolyRun C (bd.withInput inputRep) allows where
  toRealization := R.toRealization.precomp hf
  rounds input := R.rounds (f input)
  resolves input :=
    (resolvesInUnder_setInit_iff R.machine allows (R.machine.init ∘ f) _ _).mpr
      (R.resolves (f input))
  rounds_poly := R.rounds_poly.comp hf
  space input := R.space (f input)
  space_le input reached hreach := R.space_le (f input) reached
    ((reachableUnder_setInit_iff R.machine allows (R.machine.init ∘ f) _ _).mp hreach)
  space_poly := R.space_poly.comp hf

/-- Precomposition on inputs precomposes the implemented program. -/
theorem implements_precomp [C.IsPolySize] (R : PolyRun C bd allows) {γ : Type u}
    {inputRep : C.Str γ} {f : γ → α} (hf : C.Hom inputRep bd.input f)
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.precomp hf).machine.Implements fun input => program (f input) :=
  h.contramapInput f

/-! ## A single call -/

section Call

variable [C.IsDistributive] [C.IsPolySize] {query : α → p.A} {answer : α × p.Idx → β}

/-- The polynomial run of a single call, on `Realization.call`: the call `query input`, then the
value `answer (input, index)` at the answer `index`. The run takes one round. Its states are the
input and the results at the allowed answers.

The hypothesis `out_le` bounds the size of the result at every allowed answer by a polynomial in
the input. The space bound needs it, because the states after the call hold those results and an
interface can allow answers of any size. `exists_size_answer_le_of_size_idx_le` derives it from a
polynomial bound on the size of the allowed answer indices. It can also hold when the answer indices
have no such bound, for an answer map that discards or truncates large answers. -/
@[simps! rounds]
noncomputable def call (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx)
    (out_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input) :
    PolyRun C bd allows :=
  ofReachableBound (Realization.call hquery hanswer htag) (fun _ => 1)
    (fun input => resolvesInUnder_call _ _ allows input) (isPolyBounded_const bd.input 1) (by
      obtain ⟨outBound, houtPoly, hout⟩ := out_le
      obtain ⟨c, d, hinr⟩ := isPolyBounded_size_inr bd.input bd.out
      refine ⟨fun input => HasSize.size (S.sum bd.input bd.out) (Sum.inl input) +
          c * (outBound input + 1) ^ d,
        (isPolyBounded_size_inl bd.input bd.out).add (houtPoly.mul_succ_pow c d),
        fun input reached hreach => ?_⟩
      rcases eq_inl_or_exists_of_reachableUnder_call hreach with rfl | ⟨direction, hallows, rfl⟩
      · exact Nat.le_add_right _ _
      · refine le_add_left ((hinr _).trans ?_)
        gcongr
        exact hout input direction hallows)

/-- The run of a single call implements the program that makes the call and returns the answer
map's value. -/
theorem implements_call (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx)
    (out_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input) :
    (call hquery hanswer htag out_le).machine.Implements fun input =>
      (FreeM.lift (query input)).bind fun direction =>
        FreeM.pure (answer (input, ⟨query input, direction⟩)) :=
  DynComputation.implements_call _ _

end Call

/-! ## Retaining the input and sequential composition -/

section SeqComp

variable [C.IsDistributive] [C.IsPolySize]

/-- Retaining the input in a polynomial run, on `Realization.withInput`. The machine carries the
input beside the state of `R` and returns it with the result, so the rounds are those of `R`. The
space is the largest size of a reachable pair of a state of `R` and the input. A pair has size
polynomial in the sizes of its components, so this space is polynomial. -/
@[simps! rounds]
noncomputable def withInput (R : PolyRun C bd allows) :
    PolyRun C (bd.withOut (P.prod bd.out bd.input)) allows :=
  ofReachableBound R.toRealization.withInput R.rounds
    (fun input => (resolvesInUnder_withInput_iff R.machine allows _ _).mpr (R.resolves input))
    R.rounds_poly (by
      obtain ⟨c, d, hpair⟩ := IsPolySize.size_prod_le R.state bd.input
      refine ⟨fun input => c * (R.space input + HasSize.size bd.input input + 1) ^ d,
        (R.space_poly.add (isPolyBounded_size bd.input)).mul_succ_pow c d,
        fun input reached hreach => ?_⟩
      obtain ⟨hR, hinput⟩ := (reachableUnder_withInput_iff R.machine allows _ _).mp hreach
      obtain ⟨state, carried⟩ := reached
      dsimp only at hR hinput
      subst hinput
      refine (hpair state carried).trans ?_
      dsimp only
      gcongr
      exact R.space_le carried state hR)

/-- Retaining the input pairs each result of the implemented program with the input. -/
theorem implements_withInput (R : PolyRun C bd allows) {program : α → FreeM p β}
    (h : R.machine.Implements program) :
    R.withInput.machine.Implements fun input =>
      FreeM.map (fun value => (value, input)) (program input) :=
  h.withInput

variable {γ : Type u} {outRep : C.Str γ}

/-- Sequential composition of polynomial runs, on `Realization.seqComp`. The second run starts at
a value that the first returns at a reachable state. Such a value has size polynomial in the input,
so the rounds and the space of the second run at it are polynomial in the input too
(`PolyRun.exists_result_le`). The rounds are those of the first run at the input plus the largest
rounds of the second at such a value. The space is the largest size of a reachable state. -/
@[simps! rounds]
noncomputable def seqComp (R₁ : PolyRun C bd allows) (R₂ : PolyRun C (bd.mid outRep) allows) :
    PolyRun C (bd.withOut outRep) allows :=
  ofReachableBound (R₁.toRealization.seqComp R₂.toRealization)
    (fun input => R₁.rounds input + ⨆ value : {value // ∃ reached,
        R₁.machine.ReachableUnder allows (R₁.machine.init input) reached ∧
          R₁.machine.view reached = Sum.inl value}, R₂.rounds value.1)
    (fun input => by
      obtain ⟨bound, -, hle⟩ := R₁.exists_result_le R₂.rounds_poly
      refine ResolvesInUnder.seqComp_inl (R₁.resolves input)
        fun reached value hreach hview => (R₂.resolves value).mono ?_
      refine le_ciSup (f := fun value : {value // ∃ reached,
          R₁.machine.ReachableUnder allows (R₁.machine.init input) reached ∧
            R₁.machine.view reached = Sum.inl value} => R₂.rounds value.1)
        ⟨bound input, ?_⟩ ⟨value, reached, hreach, hview⟩
      rintro _ ⟨⟨value, reached, hreach, hview⟩, rfl⟩
      exact hle input reached value hreach hview)
    (by
      obtain ⟨bound, hbound, hle⟩ := R₁.exists_result_le R₂.rounds_poly
      refine R₁.rounds_poly.add (hbound.mono fun input => ciSup_le' ?_)
      rintro ⟨value, reached, hreach, hview⟩
      exact hle input reached value hreach hview)
    (by
      obtain ⟨c₁, d₁, hinl⟩ := isPolyBounded_size_inl R₁.state R₂.state
      obtain ⟨c₂, d₂, hinr⟩ := isPolyBounded_size_inr R₁.state R₂.state
      obtain ⟨bound, hbound, hle⟩ := R₁.exists_result_le R₂.space_poly
      refine ⟨fun input => c₁ * (R₁.space input + 1) ^ d₁ + c₂ * (bound input + 1) ^ d₂,
        (R₁.space_poly.mul_succ_pow c₁ d₁).add (hbound.mul_succ_pow c₂ d₂),
        fun input target hreach => ?_⟩
      rcases exists_or_exists_of_reachableUnder_seqComp_inl hreach with
        ⟨reached, hreached, rfl⟩ | ⟨reached, value, reached₂, hreached, hview, hreached₂, rfl⟩
      · refine le_add_right ((hinl reached).trans ?_)
        gcongr
        exact R₁.space_le input reached hreached
      · refine le_add_left ((hinr reached₂).trans ?_)
        gcongr
        exact (R₂.space_le value reached₂ hreached₂).trans
          (hle input reached value hreached hview))

/-- Sequential composition implements the bind of the implemented programs. -/
theorem implements_seqComp (R₁ : PolyRun C bd allows) (R₂ : PolyRun C (bd.mid outRep) allows)
    {program₁ : α → FreeM p β} {program₂ : β → FreeM p γ} (h₁ : R₁.machine.Implements program₁)
    (h₂ : R₂.machine.Implements program₂) :
    (R₁.seqComp R₂).machine.Implements fun input => (program₁ input).bind program₂ :=
  h₁.seqComp h₂

/-- Sequential composition that keeps the input: the second run reads the first run's result
paired with the input, `(value, input)`, the pairing of `DynComputation.withInput` and of
`Boundary.strongMid`. It is `R₁.withInput.seqComp R₂`. -/
@[simps! rounds]
noncomputable def seqCompWithInput (R₁ : PolyRun C bd allows)
    (R₂ : PolyRun C (bd.strongMid outRep) allows) : PolyRun C (bd.withOut outRep) allows :=
  R₁.withInput.seqComp R₂

/-- Sequential composition that keeps the input implements the bind whose continuation reads the
input. -/
theorem implements_seqCompWithInput (R₁ : PolyRun C bd allows)
    (R₂ : PolyRun C (bd.strongMid outRep) allows) {program : α → FreeM p β}
    {next : β × α → FreeM p γ} (h₁ : R₁.machine.Implements program)
    (h₂ : R₂.machine.Implements next) :
    (R₁.seqCompWithInput R₂).machine.Implements fun input =>
      (program input).bind fun value => next (value, input) := by
  intro input
  refine (R₁.withInput.implements_seqComp R₂ (R₁.implements_withInput h₁) h₂ input).trans ?_
  dsimp only
  rw [FreeM.bind_map]
  rfl

end SeqComp

/-! ## Case analysis -/

section SumElim

variable [C.IsDistributive] [C.IsPolySize] {γ : Type u} {inputRep : C.Str γ}

/-- Case analysis on a sum input of two polynomial runs, on `Realization.sumElim`. A left input
runs `R₁` on its payload and a right input runs `R₂` on its payload. The rounds are those of the run
that runs. They are polynomial in the size of the sum because the payload of a sum has size
polynomial in the size of the sum. The space is the largest size of a reachable state. -/
@[simps! rounds]
noncomputable def sumElim (R₁ : PolyRun C bd allows)
    (R₂ : PolyRun C (bd.withInput inputRep) allows) :
    PolyRun C (bd.withInput (S.sum bd.input inputRep)) allows :=
  ofReachableBound (R₁.toRealization.sumElim R₂.toRealization) (Sum.elim R₁.rounds R₂.rounds)
    (by
      rintro (input | input)
      · exact (resolvesInUnder_sumElim_inl_iff _ _).mpr (R₁.resolves input)
      · exact (resolvesInUnder_sumElim_inr_iff _ _).mpr (R₂.resolves input))
    (R₁.rounds_poly.sumElim R₂.rounds_poly)
    (by
      obtain ⟨c₁, d₁, hinl⟩ := isPolyBounded_size_inl R₁.state R₂.state
      obtain ⟨c₂, d₂, hinr⟩ := isPolyBounded_size_inr R₁.state R₂.state
      refine ⟨Sum.elim (fun input => c₁ * (R₁.space input + 1) ^ d₁)
          (fun input => c₂ * (R₂.space input + 1) ^ d₂),
        (R₁.space_poly.mul_succ_pow c₁ d₁).sumElim (R₂.space_poly.mul_succ_pow c₂ d₂), ?_⟩
      rintro (input | input) target hreach
      · obtain ⟨reached, hreached, rfl⟩ := exists_of_reachableUnder_sumElim_inl hreach
        refine (hinl reached).trans ?_
        dsimp only [Sum.elim_inl]
        gcongr
        exact R₁.space_le input reached hreached
      · obtain ⟨reached, hreached, rfl⟩ := exists_of_reachableUnder_sumElim_inr hreach
        refine (hinr reached).trans ?_
        dsimp only [Sum.elim_inr]
        gcongr
        exact R₂.space_le input reached hreached)

/-- Case analysis on a sum input implements the case analysis of the implemented programs. -/
theorem implements_sumElim (R₁ : PolyRun C bd allows)
    (R₂ : PolyRun C (bd.withInput inputRep) allows) {program₁ : α → FreeM p β}
    {program₂ : γ → FreeM p β} (h₁ : R₁.machine.Implements program₁)
    (h₂ : R₂.machine.Implements program₂) :
    (R₁.sumElim R₂).machine.Implements (Sum.elim program₁ program₂) :=
  h₁.sumElim h₂

variable {δ : Type u} {testRep : C.Str δ} {test : δ → α ⊕ γ}

/-- Case analysis on an admissible sum-valued test of the input, `(R₁.sumElim R₂).precomp htest`.
At a left value of the test the run is `R₁` on its payload, at a right value `R₂` on its payload.
A branch that also reads the input takes the test that pairs each payload with the input, which
`IsDistributive.withInput_mem` makes admissible. -/
@[simps! rounds]
noncomputable def branch (R₁ : PolyRun C bd allows)
    (R₂ : PolyRun C (bd.withInput inputRep) allows)
    (htest : C.Hom testRep (S.sum bd.input inputRep) test) :
    PolyRun C (bd.withInput testRep) allows :=
  (R₁.sumElim R₂).precomp htest

/-- Case analysis on a test implements the case analysis of the implemented programs at the value
of the test. -/
theorem implements_branch (R₁ : PolyRun C bd allows)
    (R₂ : PolyRun C (bd.withInput inputRep) allows)
    (htest : C.Hom testRep (S.sum bd.input inputRep) test) {program₁ : α → FreeM p β}
    {program₂ : γ → FreeM p β} (h₁ : R₁.machine.Implements program₁)
    (h₂ : R₂.machine.Implements program₂) :
    (R₁.branch R₂ htest).machine.Implements fun input => Sum.elim program₁ program₂ (test input) :=
  (R₁.sumElim R₂).implements_precomp htest (R₁.implements_sumElim R₂ h₁ h₂)

end SumElim

/-! ## Interface transport -/

section Wrap

variable {q : PFunctor.{u, u}} [DecidableEq q.A] {allowsQ : ∀ position, q.B position → Prop}
  {posRep : C.Str q.A} {idxRep : C.Str q.Idx}

/-- Relabelling a polynomial run along an admissible lens, on `Realization.wrap`. The contract
says that every allowed answer to a relabelled query pulls back to an allowed answer to the source
query. The relabelled machine has the same states, so the rounds and the space bound carry
over. -/
@[simps rounds space]
def wrap (R : PolyRun C bd allows) {lens : Lens p q}
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allows position (lens.toFunB position direction)) :
    PolyRun C (bd.withInterface posRep idxRep) allowsQ where
  toRealization := R.toRealization.wrap hlens
  rounds := R.rounds
  resolves input := (R.resolves input).wrap contract
  rounds_poly := R.rounds_poly
  space := R.space
  space_le input reached hreach := R.space_le input reached (hreach.of_wrap contract)
  space_poly := R.space_poly

/-- Relabelling along a lens relabels the implemented program. -/
theorem implements_wrap (R : PolyRun C bd allows) {lens : Lens p q}
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allows position (lens.toFunB position direction))
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.wrap hlens contract).machine.Implements fun input => (program input).mapLens lens :=
  h.wrap lens

end Wrap

section Inl

variable {q : PFunctor.{u, u}} [DecidableEq (p + q).A]
  {allowsPQ : ∀ position, (p + q).B position → Prop}
  {posRep : C.Str (p + q).A} {idxRep : C.Str (p + q).Idx}

/-- A polynomial run over `p` as a run over the left summand of `p + q`, along `Lens.inl`. The run
covers the answers that the relation on `p + q` allows at left positions. -/
@[simps! rounds space]
def inl (R : PolyRun C bd fun position direction => allowsPQ (Sum.inl position) direction)
    (hlens : (Lens.inl (P := p) (Q := q)).IsAdmissible C bd posRep idxRep) :
    PolyRun C (bd.withInterface posRep idxRep) allowsPQ :=
  R.wrap hlens fun _ _ hallows => hallows

/-- Embedding into the left summand relabels the implemented program along `Lens.inl`. -/
theorem implements_inl
    (R : PolyRun C bd fun position direction => allowsPQ (Sum.inl position) direction)
    (hlens : (Lens.inl (P := p) (Q := q)).IsAdmissible C bd posRep idxRep)
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.inl hlens).machine.Implements fun input => (program input).mapLens Lens.inl :=
  R.implements_wrap hlens _ h

end Inl

section Inr

variable {q : PFunctor.{u, u}} [DecidableEq (q + p).A]
  {allowsQP : ∀ position, (q + p).B position → Prop}
  {posRep : C.Str (q + p).A} {idxRep : C.Str (q + p).Idx}

/-- A polynomial run over `p` as a run over the right summand of `q + p`, along `Lens.inr`. The run
covers the answers that the relation on `q + p` allows at right positions. -/
@[simps! rounds space]
def inr (R : PolyRun C bd fun position direction => allowsQP (Sum.inr position) direction)
    (hlens : (Lens.inr (P := q) (Q := p)).IsAdmissible C bd posRep idxRep) :
    PolyRun C (bd.withInterface posRep idxRep) allowsQP :=
  R.wrap hlens fun _ _ hallows => hallows

/-- Embedding into the right summand relabels the implemented program along `Lens.inr`. -/
theorem implements_inr
    (R : PolyRun C bd fun position direction => allowsQP (Sum.inr position) direction)
    (hlens : (Lens.inr (P := q) (Q := p)).IsAdmissible C bd posRep idxRep)
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.inr hlens).machine.Implements fun input => (program input).mapLens Lens.inr :=
  R.implements_wrap hlens _ h

end Inr

end PolyRun

/-! ## Polynomial realizability

The combinators give closure rules of `IsPolyRealizableBy`, one for each program form, so that a
derivation follows the pure values, maps, calls, binds and branches of the program it realizes, and
no run is written. -/

section IsPolyRealizableBy

variable [DecidableEq p.A] {program : α → FreeM p β}

/-- A program that returns the value of an admissible map has a polynomial run, `PolyRun.ofFn`. -/
theorem isPolyRealizableBy_ofFn [C.IsPolySize] {f : α → β} (hf : C.Hom bd.input bd.out f) :
    IsPolyRealizableBy C bd allows fun input => pure (f input) :=
  ⟨PolyRun.ofFn hf, PolyRun.implements_ofFn hf⟩

/-- Mapping the result of a program by an admissible map keeps a polynomial run,
`PolyRun.mapResult`. -/
theorem IsPolyRealizableBy.mapResult (h : IsPolyRealizableBy C bd allows program) {γ : Type u}
    {outRep : C.Str γ} {g : β → γ} (hg : C.Hom bd.out outRep g) :
    IsPolyRealizableBy C (bd.withOut outRep) allows fun input => g <$> program input :=
  let ⟨R, hR⟩ := h
  ⟨R.mapResult hg, R.implements_mapResult hg hR⟩

/-- Running a program at an admissible map of the input keeps a polynomial run,
`PolyRun.precomp`. -/
theorem IsPolyRealizableBy.precomp [C.IsPolySize] (h : IsPolyRealizableBy C bd allows program)
    {γ : Type u} {inputRep : C.Str γ} {f : γ → α} (hf : C.Hom inputRep bd.input f) :
    IsPolyRealizableBy C (bd.withInput inputRep) allows fun input => program (f input) :=
  let ⟨R, hR⟩ := h
  ⟨R.precomp hf, R.implements_precomp hf hR⟩

/-- One call computed from the input, followed by an admissible answer map, has a polynomial run,
`PolyRun.call`. -/
theorem isPolyRealizableBy_call [C.IsDistributive] [C.IsPolySize] {query : α → p.A}
    {answer : α × p.Idx → β} (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx)
    (out_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input) :
    IsPolyRealizableBy C bd allows fun input =>
      FreeM.lift (query input) >>= fun direction =>
        pure (answer (input, ⟨query input, direction⟩)) :=
  ⟨PolyRun.call hquery hanswer htag out_le, PolyRun.implements_call hquery hanswer htag out_le⟩

/-- A bind whose continuation reads the input has a polynomial run when both parts have one,
`PolyRun.seqCompWithInput`. The continuation runs on the result paired with the input,
`(value, input)`. -/
theorem IsPolyRealizableBy.bindWith [C.IsDistributive] [C.IsPolySize] {γ : Type u}
    {outRep : C.Str γ} {next : α → β → FreeM p γ} (h₁ : IsPolyRealizableBy C bd allows program)
    (h₂ : IsPolyRealizableBy C (bd.strongMid outRep) allows fun pair => next pair.2 pair.1) :
    IsPolyRealizableBy C (bd.withOut outRep) allows fun input => program input >>= next input :=
  let ⟨R₁, hR₁⟩ := h₁
  let ⟨R₂, hR₂⟩ := h₂
  ⟨R₁.seqCompWithInput R₂, R₁.implements_seqCompWithInput R₂ hR₁ hR₂⟩

/-- Case analysis on an admissible sum-valued test of the input has a polynomial run when both
branches have one, `PolyRun.branch`. -/
theorem IsPolyRealizableBy.branch [C.IsDistributive] [C.IsPolySize] {γ δ : Type u}
    {inputRep : C.Str γ} {testRep : C.Str δ} {test : δ → α ⊕ γ} {program₁ : α → FreeM p β}
    {program₂ : γ → FreeM p β} (h₁ : IsPolyRealizableBy C bd allows program₁)
    (h₂ : IsPolyRealizableBy C (bd.withInput inputRep) allows program₂)
    (htest : C.Hom testRep (S.sum bd.input inputRep) test) :
    IsPolyRealizableBy C (bd.withInput testRep) allows fun input =>
      Sum.elim program₁ program₂ (test input) :=
  let ⟨R₁, hR₁⟩ := h₁
  let ⟨R₂, hR₂⟩ := h₂
  ⟨R₁.branch R₂ htest, R₁.implements_branch R₂ htest hR₁ hR₂⟩

/-- Relabelling a program along an admissible lens keeps a polynomial run, `PolyRun.wrap`. The
contract pulls every answer that `allowsQ` admits back to one that `allows` admits. -/
theorem IsPolyRealizableBy.wrap {q : PFunctor.{u, u}} [DecidableEq q.A]
    {allowsQ : ∀ position, q.B position → Prop} {posRep : C.Str q.A} {idxRep : C.Str q.Idx}
    {lens : Lens p q} (h : IsPolyRealizableBy C bd allows program)
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allows position (lens.toFunB position direction)) :
    IsPolyRealizableBy C (bd.withInterface posRep idxRep) allowsQ fun input =>
      (program input).mapLens lens :=
  let ⟨R, hR⟩ := h
  ⟨R.wrap hlens contract, R.implements_wrap hlens contract hR⟩

end IsPolyRealizableBy

end PFunctor.DynSystem.DynComputation

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import ComplexityBackends.CslibSingleTape.Backend
public import ComplexityBackends.CslibSingleTape.BitEncoding

/-!
# Non-uniform P/poly realizations backed by cslib machines

This module defines non-uniform P/poly certificates for families of PolyFun's returning
dynamical computations (`PFunctor.DynSystem.DynComputation`), backed by this backend's
parameter-indexed single-tape machines. It uses PolyFun's compositional first-order boundary:
initialization, the combined return-or-query `head`, and the enabled partial transition
`update?`. Each of these three step maps gets its own cslib machine family.

`IsPPolyBy` is a backend-relative, nonuniform certificate. Its witness contains
three cslib machines per size parameter, with uniform polynomial bounds on their
time envelopes and description sizes, hidden-state encoding lengths, and visible
query rounds. Boundary encodings remain pinned parameters. The work bound charges
the three local machines. It excludes the cost of producing external answers and
does not assert equivalence to the circuit definition of P/poly.

## Main definitions

- `ComplexityBackends.CslibSingleTape.PPoly.Boundary`: fixed binary representations of the
  inputs, results, query positions and dependent position-answer pairs of a program family.
- `ComplexityBackends.CslibSingleTape.PPoly.Realization`: a family of machines whose three step
  maps are computed by cslib machine families with uniform bounds.
- `ComplexityBackends.CslibSingleTape.PPoly.Realization.toQuantitative`: one member of the family
  as a generic quantitative realization.
- `ComplexityBackends.CslibSingleTape.PPoly.Realization.totalTime`: the additive worst-case time
  of initialization, at most the certified number of visible updates, and one observation
  before each update plus a final observation.
- `ComplexityBackends.CslibSingleTape.PPoly.Witness`: a realization that implements a
  free-program family within its round bound.
- `ComplexityBackends.CslibSingleTape.PPoly.IsPPolyBy`: a P/poly witness exists at the boundary.

## Main statements

- `ComplexityBackends.CslibSingleTape.PPoly.Realization.executionWork_le_totalTime`: the generic
  execution work of every run prefix within the round budget is at most `totalTime`.
- `ComplexityBackends.CslibSingleTape.PPoly.IsPPolyBy.precomp`,
  `ComplexityBackends.CslibSingleTape.PPoly.IsPPolyBy.mapResult`: P/poly is closed under input
  precomposition with a certified input map and result mapping with a certified map on the
  combined return-or-query output.
-/

public section

universe u

namespace ComplexityBackends.CslibSingleTape.PPoly

open PFunctor PFunctor.DynSystem.DynComputation

variable {p : ℕ → PFunctor.{u, u}} {input output : ℕ → Type u}

/-! ## Pinned parameterized boundaries -/

/-- Fixed binary representations for a parameterized program family and its
polynomial-functor interface. -/
structure Boundary (p : ℕ → PFunctor.{u, u}) (input output : ℕ → Type u) where
  /-- Fixed-width input representation. -/
  input : BitEncFam input
  /-- Fixed-width returned-value representation. -/
  output : BitEncFam output
  /-- Fixed-width representation of query positions. -/
  position : BitEncFam fun n ↦ (p n).A
  /-- Fixed-width representation of dependent position/answer pairs. -/
  index : BitEncFam fun n ↦ (p n).Idx

namespace Boundary

variable {nextOutput : ℕ → Type u}

/-- Variable-width representation of the combined return-or-query head. -/
noncomputable def head (bd : Boundary p input output) :
    StrEncFam fun n ↦ output n ⊕ (p n).A :=
  bd.output.toStrEncFam.sum bd.position.toStrEncFam

/-- Specialize a parameterized pinned boundary to the generic PolyFun
quantitative boundary at one size parameter. -/
noncomputable def toGeneric (bd : Boundary p input output) (n : ℕ) :
    DynSystem.DynComputation.Boundary Backend.encodingStepClass
      (p n) (input n) (output n) where
  input := bd.input.enc n
  out := bd.output.enc n
  pos := bd.position.enc n
  idx := bd.index.enc n

@[simp] theorem toGeneric_input (bd : Boundary p input output) (n : ℕ) :
    (bd.toGeneric n).input = bd.input.enc n := by
  simp [toGeneric]

@[simp] theorem toGeneric_out (bd : Boundary p input output) (n : ℕ) :
    (bd.toGeneric n).out = bd.output.enc n := by
  simp [toGeneric]

@[simp] theorem toGeneric_pos (bd : Boundary p input output) (n : ℕ) :
    (bd.toGeneric n).pos = bd.position.enc n := by
  simp [toGeneric]

@[simp] theorem toGeneric_idx (bd : Boundary p input output) (n : ℕ) :
    (bd.toGeneric n).idx = bd.index.enc n := by
  simp [toGeneric]

/-- Replace the input representation. -/
def withInput (bd : Boundary p input output) (encoding : BitEncFam nextOutput) :
    Boundary p nextOutput output :=
  ⟨encoding, bd.output, bd.position, bd.index⟩

/-- Replace the output representation. -/
def withOutput (bd : Boundary p input output) (encoding : BitEncFam nextOutput) :
    Boundary p input nextOutput :=
  ⟨bd.input, encoding, bd.position, bd.index⟩

@[simp] theorem withInput_input (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withInput encoding).input = encoding := by
  simp [withInput]

@[simp] theorem withOutput_output (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withOutput encoding).output = encoding := by
  simp [withOutput]

@[simp] theorem withInput_head (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withInput encoding).head = bd.head := by
  simp [head, withInput]

@[simp] theorem withOutput_input (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withOutput encoding).input = bd.input := by
  simp [withOutput]

@[simp] theorem withInput_output (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withInput encoding).output = bd.output := by
  simp [withInput]

@[simp] theorem withInput_position (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withInput encoding).position = bd.position := by
  simp [withInput]

@[simp] theorem withInput_index (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withInput encoding).index = bd.index := by
  simp [withInput]

@[simp] theorem withOutput_position (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withOutput encoding).position = bd.position := by
  simp [withOutput]

@[simp] theorem withOutput_index (bd : Boundary p input output)
    (encoding : BitEncFam nextOutput) : (bd.withOutput encoding).index = bd.index := by
  simp [withOutput]

@[simp] theorem withInput_self (bd : Boundary p input output) :
    bd.withInput bd.input = bd := by
  cases bd
  simp [withInput]

@[simp] theorem withOutput_self (bd : Boundary p input output) :
    bd.withOutput bd.output = bd := by
  cases bd
  simp [withOutput]

/-- The generic boundary's head representation is the parameterized head encoding. -/
@[simp] theorem toGeneric_head (bd : Boundary p input output) (n : ℕ)
    (value : output n ⊕ (p n).A) :
    (bd.toGeneric n).head value = bd.head.enc n value := by
  cases value <;>
    simp [toGeneric, DynSystem.DynComputation.Boundary.head,
      Backend.encodingStepClass, head]

/-- The generic boundary's transition-domain representation agrees with
`StrEncFam.pairVar`. -/
@[simp] theorem toGeneric_stateIdx {state : ℕ → Type u} (bd : Boundary p input output)
    (encoding : StrEncFam state) (n : ℕ) (step : state n × (p n).Idx) :
    (bd.toGeneric n).stateIdx (encoding.enc n) step =
      (encoding.pairVar bd.index).enc n step := by
  simp [toGeneric, DynSystem.DynComputation.Boundary.stateIdx,
    Backend.encodingStepClass]

end Boundary

/-! ## Machine families -/

variable [∀ n, DecidableEq (p n).A]

/-- A family of PolyFun machines whose three compositional step maps are
implemented by cslib single-tape machines with uniform time and description
bounds. The declared `rounds` budget is enforced by `Realization.Implements`. -/
structure Realization (bd : Boundary p input output) where
  /-- One returning dynamical computation per size parameter. -/
  machine : (n : ℕ) → DynSystem.DynComputation (p n) (input n) (output n)
  /-- Uniform polynomial bound on visible interaction rounds. -/
  rounds : Polynomial ℕ
  /-- Polynomially length-bounded representation of hidden states. -/
  state : StrEncFam fun n ↦ (machine n).State
  /-- Cslib code for initialization. -/
  initCode : EncPolyTimeFam bd.input.enc state.enc fun n ↦ (machine n).init
  /-- Cslib code for the combined returned-value-or-query head. -/
  headCode : EncPolyTimeFam state.enc bd.head.enc fun n ↦ (machine n).head
  /-- Cslib code for the enabled partial transition. -/
  updateCode : EncPolyTimeFam (state.pairVar bd.index).enc state.option.enc
    fun n ↦ (machine n).update?

namespace Realization

variable {bd : Boundary p input output}

/-- One member of the family as an ordinary generic quantitative PolyFun
realization. Through this bridge, the generic results on quantitative realizations
(traces, progress, traffic, peak size and closure) apply to each family member.

Its body is exposed because the generic trace API is dependently indexed by
the realization's machine-state type: the bridge promises that projection is
definitionally the original family member. Named projection and cost laws
below provide the ordinary proof API. -/
@[expose] noncomputable def toQuantitative (realization : Realization bd) (n : ℕ) :
    DynSystem.DynComputation.QuantitativeRealization Backend.quantitative
      (bd.toGeneric n) where
  machine := realization.machine n
  state := realization.state.enc n
  initCode := (realization.initCode.wit n).recode id
    (realization.machine n).init (fun value ↦ by simp) (fun _ ↦ rfl)
  headCode := (realization.headCode.wit n).recode id
    (realization.machine n).head (fun _ ↦ rfl) (fun state ↦ by simp)
  updateCode := (realization.updateCode.wit n).recode id
    (realization.machine n).update? (fun step ↦ by simp) (fun step ↦ by
      change _ = realization.state.option.enc n ((realization.machine n).update? step)
      cases value : (realization.machine n).update? step <;>
        simp [Backend.encodingStepClass])

@[simp] theorem toQuantitative_machine (realization : Realization bd) (n : ℕ) :
    (realization.toQuantitative n).machine = realization.machine n := rfl

@[simp] theorem toQuantitative_state (realization : Realization bd) (n : ℕ) :
    (realization.toQuantitative n).state = realization.state.enc n := rfl

/-- The generic bridge charges the original initialization code's time envelope. -/
theorem toQuantitative_initCost (realization : Realization bd) (n : ℕ)
    (value : input n) :
    Backend.quantitative.cost (realization.toQuantitative n).initCode value =
      ((realization.initCode.wit n).time).eval (bd.input.enc n value).length := by
  simp [toQuantitative]

/-- The generic bridge charges the original observation code's time envelope. -/
theorem toQuantitative_headCost (realization : Realization bd) (n : ℕ)
    (state : (realization.machine n).State) :
    Backend.quantitative.cost (realization.toQuantitative n).headCode state =
      ((realization.headCode.wit n).time).eval
        (realization.state.enc n state).length := by
  simp [toQuantitative]

/-- The generic bridge charges the original transition code's time envelope. -/
theorem toQuantitative_updateCost (realization : Realization bd) (n : ℕ)
    (step : (realization.machine n).State × (p n).Idx) :
    Backend.quantitative.cost (realization.toQuantitative n).updateCode step =
      ((realization.updateCode.wit n).time).eval
        ((realization.state.pairVar bd.index).enc n step).length := by
  simp [toQuantitative]

/-- The work projection of generic execution cost uses the original three code
families carried by the parameterized realization. -/
@[simp] theorem toQuantitative_executionCost_work (realization : Realization bd)
    (n : ℕ) (value : input n) {finish : (realization.machine n).State}
    (trace : DynSystem.DynComputation.QuantitativeRealization.ExecutionTrace
      (realization.toQuantitative n) ((realization.machine n).init value) finish) :
    ((realization.toQuantitative n).executionCost value trace).work =
      ((realization.initCode.wit n).time).eval (bd.input.enc n value).length +
        trace.cost.work +
          ((realization.headCode.wit n).time).eval
            (realization.state.enc n finish).length := by
  simp [DynSystem.DynComputation.QuantitativeRealization.executionCost,
    toQuantitative]

/-- Initialization time after substituting the canonical input-width bound. -/
noncomputable def initTime (realization : Realization bd) : Polynomial ℕ :=
  realization.initCode.time.comp (.X + bd.input.widBound)

/-- Observation time after substituting the hidden-state length bound. -/
noncomputable def headTime (realization : Realization bd) : Polynomial ℕ :=
  realization.headCode.time.comp (.X + realization.state.bound)

/-- Enabled-transition time after substituting the state and index length bounds. -/
noncomputable def updateTime (realization : Realization bd) : Polynomial ℕ :=
  realization.updateCode.time.comp
    (.X + realization.state.bound + bd.index.widBound)

/-- Additive worst-case time for initialization, at most `rounds` visible updates,
and one observation before every update plus the final observation. This avoids the
invalid shortcut of composing a step-machine polynomial `rounds` times. -/
noncomputable def totalTime (realization : Realization bd) : Polynomial ℕ :=
  realization.initTime + (realization.rounds + 1) * realization.headTime +
    realization.rounds * realization.updateTime

/-- One polynomial dominating all machine descriptions carried by the family. -/
noncomputable def descriptionSize (realization : Realization bd) : Polynomial ℕ :=
  realization.initCode.size + realization.headCode.size + realization.updateCode.size

/-- The sum of the three concrete cslib machine state counts at a parameter is
bounded by the advertised description-size polynomial. -/
theorem totalDescriptionSize_le (realization : Realization bd) (n : ℕ) :
    (realization.initCode.wit n).size + (realization.headCode.wit n).size +
        (realization.updateCode.wit n).size ≤ realization.descriptionSize.eval n := by
  have init_le := realization.initCode.size_le n
  have head_le := realization.headCode.size_le n
  have update_le := realization.updateCode.size_le n
  simp only [descriptionSize, Polynomial.eval_add]
  omega

/-- The parameter-substituted initialization polynomial bounds the actual cslib
  machine on every pinned encoded input. -/
theorem initTime_le (realization : Realization bd) (n : ℕ) (value : input n) :
    ((realization.initCode.wit n).time).eval (bd.input.enc n value).length ≤
      realization.initTime.eval n := by
  refine (realization.initCode.time_le n _).trans ?_
  rw [initTime, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  rw [bd.input.len_eq]
  exact Polynomial.eval_mono _ (Nat.add_le_add_left (bd.input.wid_le n) n)

/-- The parameter-substituted observation polynomial bounds every hidden state. -/
theorem headTime_le (realization : Realization bd) (n : ℕ)
    (state : (realization.machine n).State) :
    ((realization.headCode.wit n).time).eval (realization.state.enc n state).length ≤
      realization.headTime.eval n := by
  refine (realization.headCode.time_le n _).trans ?_
  rw [headTime, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  exact Polynomial.eval_mono _ (Nat.add_le_add_left (realization.state.len_le n state) n)

/-- The parameter-substituted transition polynomial bounds every flattened index,
including mismatched tags on which `update?` is allowed to return `none`. -/
theorem updateTime_le (realization : Realization bd) (n : ℕ)
    (step : (realization.machine n).State × (p n).Idx) :
    ((realization.updateCode.wit n).time).eval
        ((realization.state.pairVar bd.index).enc n step).length ≤
      realization.updateTime.eval n := by
  refine (realization.updateCode.time_le n _).trans ?_
  rw [updateTime, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  apply Polynomial.eval_mono _
  simp only [StrEncFam.pairVar_enc, List.length_append]
  rw [bd.index.len_eq]
  have stateLength := realization.state.len_le n step.1
  have indexWidth := bd.index.wid_le n
  omega

/-! ## Generic pathwise resource accounting -/

/-- The standard PolyFun quantitative trace for one member of the family. This
alias deliberately exposes the generic trace API rather than maintaining a
backend-specific parallel hierarchy. -/
abbrev ExecutionTrace (realization : Realization bd) (n : ℕ) :=
  (realization.toQuantitative n).ExecutionTrace

variable {n : ℕ}

/-- The generic trace's cslib time-envelope charges, including its final head
observation, are bounded by one observation per state and one enabled update per
visible transition. -/
theorem certifiedTimeCharge_le (realization : Realization bd)
    {start finish : (realization.machine n).State}
    (trace : DynSystem.DynComputation.QuantitativeRealization.ExecutionTrace
      (realization.toQuantitative n) start finish) :
    trace.cost.work +
        Backend.quantitative.cost
          (realization.toQuantitative n).headCode finish ≤
      (trace.length + 1) * realization.headTime.eval n +
      trace.length * realization.updateTime.eval n := by
  apply trace.work_cost_add_finalHead_le
  · intro state
    change (realization.machine n).State at state
    rw [realization.toQuantitative_headCost]
    exact realization.headTime_le n state
  · intro step
    change (realization.machine n).State × (p n).Idx at step
    rw [realization.toQuantitative_updateCost]
    exact realization.updateTime_le n step

/-- The work component of PolyFun's generic `executionCost` is bounded by the
family's declared total-time polynomial on every prefix within the round budget.
The backend work metric is the cslib witness's certified time envelope. -/
theorem executionWork_le_totalTime (realization : Realization bd) (value : input n)
    {finish : (realization.machine n).State}
    (trace : ExecutionTrace realization n ((realization.machine n).init value) finish)
    (roundBound : trace.length ≤ realization.rounds.eval n) :
    ((realization.toQuantitative n).executionCost value trace).work ≤
      realization.totalTime.eval n := by
  have initBound := realization.initTime_le n value
  have traceBound := realization.certifiedTimeCharge_le trace
  rw [realization.toQuantitative_headCost] at traceBound
  have headFactor : trace.length + 1 ≤ realization.rounds.eval n + 1 := by omega
  have headBound := Nat.mul_le_mul_right (realization.headTime.eval n) headFactor
  have updateBound := Nat.mul_le_mul_right (realization.updateTime.eval n) roundBound
  rw [realization.toQuantitative_executionCost_work]
  change ((realization.initCode.wit n).time).eval (bd.input.enc n value).length +
      trace.cost.work +
        ((realization.headCode.wit n).time).eval
          (realization.state.enc n finish).length ≤ realization.totalTime.eval n
  rw [Realization.totalTime]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  omega

/-- Precompose the input of a realization with a supplied cslib machine family. -/
noncomputable def precomp {nextInput : ℕ → Type u} (realization : Realization bd)
    (function : (n : ℕ) → nextInput n → input n) (encoding : BitEncFam nextInput)
    (code : EncPolyTimeFam encoding.enc bd.input.enc function) :
    Realization (bd.withInput encoding) where
  machine n := (realization.machine n).setInit fun value ↦
    (realization.machine n).init (function n value)
  rounds := realization.rounds
  state := realization.state
  initCode := (code.comp realization.initCode).copy _ fun _ _ ↦ rfl
  headCode := realization.headCode.copy _ fun n state ↦ by
    exact (head_setInit (realization.machine n)
      (fun value ↦ (realization.machine n).init (function n value)) state).symm
  updateCode := realization.updateCode.copy _ fun n step ↦ by
    exact (update?_setInit (realization.machine n)
      (fun value ↦ (realization.machine n).init (function n value)) step).symm

/-- Postcompose returned values with supplied code for the induced head map. -/
noncomputable def mapResult {nextOutput : ℕ → Type u} (realization : Realization bd)
    (function : (n : ℕ) → output n → nextOutput n) (encoding : BitEncFam nextOutput)
    (headMapCode : EncPolyTimeFam bd.head.enc (bd.withOutput encoding).head.enc
      fun n ↦ Sum.map (function n) id) : Realization (bd.withOutput encoding) where
  machine n := (realization.machine n).mapResult (function n)
  rounds := realization.rounds
  state := realization.state
  initCode := realization.initCode.copy _ fun _ _ ↦ rfl
  headCode := (realization.headCode.comp headMapCode).copy _ fun n state ↦ by
    simpa only [Function.comp_apply] using
      (head_mapResult (realization.machine n) (function n) state).symm
  updateCode := realization.updateCode.copy _ fun n step ↦ by
    exact (update?_mapResult (realization.machine n) (function n) step).symm

end Realization

/-! ## Program witnesses and predicate -/

variable {bd : Boundary p input output}

/-- Agreement of a cslib-backed realization with a parameterized free-program
family at its polynomial round budget. -/
def Realization.Implements (realization : Realization bd)
    (program : (n : ℕ) → input n → FreeM (p n) (output n)) : Prop :=
  ∀ n, (realization.machine n).ImplementsWithin (program n) (realization.rounds.eval n)

/-- Full characterization of family implementation at the declared round bound. -/
theorem Realization.implements_iff (realization : Realization bd)
    (program : (n : ℕ) → input n → FreeM (p n) (output n)) :
    realization.Implements program ↔
      ∀ n, (realization.machine n).ImplementsWithin
        (program n) (realization.rounds.eval n) := by
  simp [Realization.Implements]

namespace Realization.Implements

/-- Package pointwise implementations as a family implementation. -/
theorem intro {realization : Realization bd}
    {program : (n : ℕ) → input n → FreeM (p n) (output n)}
    (implementation : ∀ n, (realization.machine n).ImplementsWithin
      (program n) (realization.rounds.eval n)) :
    realization.Implements program :=
  (realization.implements_iff program).mpr implementation

/-- Specialize a family implementation to one parameter. -/
theorem apply {realization : Realization bd}
    {program : (n : ℕ) → input n → FreeM (p n) (output n)}
    (implementation : realization.Implements program) (n : ℕ) :
    (realization.machine n).ImplementsWithin
      (program n) (realization.rounds.eval n) :=
  (realization.implements_iff program).mp implementation n

end Realization.Implements

/-- A non-uniform P/poly witness for a parameterized free-program family. -/
structure Witness (bd : Boundary p input output)
    (program : (n : ℕ) → input n → FreeM (p n) (output n)) where
  /-- The cslib-backed machine family. -/
  realization : Realization bd
  /-- The machines implement the programs within the polynomial round bound. -/
  implements : realization.Implements program
  /-- Every syntactically reachable query has a possible typed response. -/
  progress : ∀ n value, (program n value).ProgramProgress

/-- Backend-relative non-uniform P/poly realizability at a pinned boundary. -/
def IsPPolyBy (bd : Boundary p input output)
    (program : (n : ℕ) → input n → FreeM (p n) (output n)) : Prop :=
  Nonempty (Witness bd program)

namespace Witness

variable {bd : Boundary p input output}
  {program : (n : ℕ) → input n → FreeM (p n) (output n)}

/-- Every certified computation resolves along every typed answer path within
the witness round bound. -/
theorem resolvesIn (witness : Witness bd program) (n : ℕ) (value : input n) :
    (witness.realization.machine n).ResolvesIn
      (witness.realization.rounds.eval n) ((witness.realization.machine n).init value) :=
  (witness.implements.apply n).resolvesIn value

/-- Every execution prefix of a certified program satisfies the declared work envelope. -/
theorem executionWork_le_totalTime (witness : Witness bd program) (n : ℕ) (value : input n)
    {finish : (witness.realization.machine n).State}
    (trace : witness.realization.ExecutionTrace n
      ((witness.realization.machine n).init value) finish) :
    ((witness.realization.toQuantitative n).executionCost value trace).work ≤
      witness.realization.totalTime.eval n :=
  witness.realization.executionWork_le_totalTime value trace
    (trace.length_le_of_resolvesIn (witness.resolvesIn n value))

/-- The implemented syntax itself has the polynomial total interaction bound. -/
theorem isTotalRollBound (witness : Witness bd program) (n : ℕ) (value : input n) :
    (program n value).IsTotalRollBound (witness.realization.rounds.eval n) :=
  ((implementsWithin_iff_implements_and_bound
      (witness.realization.machine n) (program n)
      (witness.realization.rounds.eval n)).mp (witness.implements.apply n)).2 value

/-- A realization of an immediately returning program exposes that return at
its initial state. This is the bridge from PolyFun's coinductive semantics to
the first-order `headCode` consumed by machine-counting arguments. -/
theorem head_init_eq_of_pure {function : (n : ℕ) → input n → output n}
    (witness : Witness bd (fun n value ↦ FreeM.pure (function n value)))
    (n : ℕ) (value : input n) :
    (witness.realization.machine n).head
        ((witness.realization.machine n).init value) = Sum.inl (function n value) :=
  DynSystem.DynComputation.head_init_eq_of_implements_pure (witness.realization.machine n)
    ((implementsWithin_iff_implements_and_bound
      (witness.realization.machine n) (fun value ↦ FreeM.pure (function n value))
        (witness.realization.rounds.eval n)).mp (witness.implements.apply n)).1 value

end Witness

namespace IsPPolyBy

variable {bd : Boundary p input output}
  {program program' : (n : ℕ) → input n → FreeM (p n) (output n)}

/-- Construct a P/poly certificate from its explicit witness. -/
theorem intro (witness : Witness bd program) : IsPPolyBy bd program := by
  simpa [PPoly.IsPPolyBy] using (show Nonempty (Witness bd program) from ⟨witness⟩)

/-- Recover the nonempty witness package carried by a P/poly certificate. -/
theorem toNonempty (certificate : IsPPolyBy bd program) : Nonempty (Witness bd program) := by
  simpa [PPoly.IsPPolyBy] using certificate

/-- Transport a P/poly certificate along pointwise program equality. -/
theorem congr (equality : ∀ n value, program n value = program' n value)
    (certificate : IsPPolyBy bd program) : IsPPolyBy bd program' := by
  obtain ⟨witness⟩ := certificate.toNonempty
  exact intro {
    realization := witness.realization
    implements := Realization.Implements.intro fun n value ↦ by
      rw [← equality n value]
      exact witness.implements.apply n value
    progress := fun n value ↦ by
      rw [← equality n value]
      exact witness.progress n value }

/-- P/poly is closed under input precomposition when the input map carries a
cslib family certificate. -/
theorem precomp {nextInput : ℕ → Type u} (certificate : IsPPolyBy bd program)
    (function : (n : ℕ) → nextInput n → input n) (encoding : BitEncFam nextInput)
    (code : EncPolyTimeFam encoding.enc bd.input.enc function) :
    IsPPolyBy (bd.withInput encoding) fun n value ↦ program n (function n value) := by
  obtain ⟨witness⟩ := certificate.toNonempty
  apply intro
  refine {
    realization := witness.realization.precomp function encoding code
    implements := Realization.Implements.intro fun n value ↦ ?_
    progress := fun n value ↦ witness.progress n (function n value) }
  change ((witness.realization.machine n).setInit fun value ↦
      (witness.realization.machine n).init (function n value)).unroll
        (witness.realization.rounds.eval n)
        ((witness.realization.machine n).init (function n value)) = _
  rw [unroll_setInit]
  exact witness.implements.apply n (function n value)

/-- P/poly is closed under result mapping when the induced head map carries a
cslib family certificate. -/
theorem mapResult {nextOutput : ℕ → Type u} (certificate : IsPPolyBy bd program)
    (function : (n : ℕ) → output n → nextOutput n) (encoding : BitEncFam nextOutput)
    (headMapCode : EncPolyTimeFam bd.head.enc (bd.withOutput encoding).head.enc
      fun n ↦ Sum.map (function n) id) :
    IsPPolyBy (bd.withOutput encoding) fun n value ↦
      FreeM.map (function n) (program n value) := by
  obtain ⟨witness⟩ := certificate.toNonempty
  apply intro
  refine {
    realization := witness.realization.mapResult function encoding headMapCode
    implements := Realization.Implements.intro fun n value ↦ ?_
    progress := fun n value ↦
      (witness.progress n value).map (function n) }
  have implementation := witness.implements.apply n value
  change (witness.realization.machine n).unroll
      (witness.realization.rounds.eval n) ((witness.realization.machine n).init value) = _
    at implementation
  change ((witness.realization.machine n).mapResult (function n)).unroll
      (witness.realization.rounds.eval n) ((witness.realization.machine n).init value) = _
  rw [unroll_mapResult, implementation, ← FreeM.comp_map, ← FreeM.comp_map]
  rfl

end IsPPolyBy

end ComplexityBackends.CslibSingleTape.PPoly

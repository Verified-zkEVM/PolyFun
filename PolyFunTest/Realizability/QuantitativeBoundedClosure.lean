/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Instances
public import PolyFun.Realizability.Quantitative.BoundedClosure

public import PolyFun.Realizability.Quantitative.Reference

/-!
# Bounded quantitative-closure checks

Concrete checks for ranked termination, result postcomposition, and bounded sequential
composition. A zero-cost fixture checks that the empty prefix of an immediately returning first
phase is classified at the handoff. A separate constant-positive fixture asks typed Boolean
queries. On it a rank-one certificate has to drop its rank across a real query, and result
postcomposition is charged through a certificate that compares nonzero costs. Its sequential
composition checks that two typed queries cross a handoff, fall one in each phase of the
reconstructed source, retain answer-dependent state, and compose through an exact universal cost
certificate. Neither synthetic backend is evidence that an arbitrary function is efficiently
realizable; application-level results must provide executable code and inequalities over that
code's actual cost.
-/

public section

namespace PFunctor.QuantitativeBoundedClosureTest

open DynSystem.DynComputation

/-- Shared zero-cost reference model for structural resource checks. -/
abbrev zeroBackend := QuantitativeStepClass.Reference.zero.{0, 0, 0}

/-- Interface with one position and no possible answer. -/
abbrev emptyResponse : PFunctor.{0, 0} :=
  PFunctor.mk PUnit.{1} fun _ ↦ PEmpty.{1}

/-- Unconstrained unit boundary for the returning fixture. -/
abbrev unitBoundary : Boundary StepClass.unconstrained.{0, 0} emptyResponse
    PUnit.{1} PUnit.{1} :=
  Boundary.unconstrained emptyResponse PUnit.{1} PUnit.{1}

/-- An explicitly costed realization that returns its unit input immediately. -/
@[expose]
def returnRealization : QuantitativeRealization zeroBackend unitBoundary where
  machine := ofFn (p := emptyResponse) id
  state := PUnit.unit
  initCode := PUnit.unit
  headCode := PUnit.unit
  updateCode := PUnit.unit

/-! ## Bounded sequential composition -/

/-- The empty composite prefix is classified at the zero-query handoff, so the second
initialization and readout cannot disappear from the source-cost comparison. -/
example (input : PUnit.{1}) :
    match (QuantitativeRealization.ExecutionTrace.nil
      (R := returnRealization.seqComp returnRealization)
      (Sum.inl (returnRealization.machine.init input))).seqCompSource
        returnRealization returnRealization with
    | .handoff _ _ => True
    | .left _ _ => False := by
  trivial

/-! ## Query-crossing sequential composition -/

/-- A typed Boolean-answer interface used to exercise both phases of composition. -/
abbrev boolResponse : PFunctor.{0, 0} := y^ Bool

/-- A deliberately simple backend whose every executable map costs one unit of work and whose
every represented value has encoded size one. Unlike `zeroBackend`, this exposes every resource
component touched by the query-crossing canary. -/
@[expose]
def unitCostBackend : QuantitativeStepClass.{0, 0, 0} StepClass.unconstrained.{0, 0} where
  Realizer _ _ _ := PUnit
  size _ _ := 1
  cost _ _ := 1
  admissible _ := True.intro

instance : unitCostBackend.HasComposition where
  identity _ := PUnit.unit
  compose _ _ := PUnit.unit
  composeOverhead _ _ _ := 0
  cost_compose_le _ _ _ := by
    change 1 ≤ 1 + 1 + 0
    omega

instance : unitCostBackend.HasProd where
  fst _ _ := PUnit.unit
  snd _ _ := PUnit.unit
  pair _ _ := PUnit.unit

instance : unitCostBackend.HasSum where
  inl _ _ := PUnit.unit
  inr _ _ := PUnit.unit
  elim _ _ := PUnit.unit

instance : unitCostBackend.HasOption where
  map _ := PUnit.unit
  none _ _ := PUnit.unit
  bindContext _ := PUnit.unit
  some _ := PUnit.unit

instance : unitCostBackend.IsDistributive where
  distribute _ _ _ := PUnit.unit

/-- The first phase asks one Boolean query and returns the typed answer unchanged. -/
@[expose]
def firstQueryMachine : DynSystem.DynComputation boolResponse PUnit Bool where
  State := Option Bool
  toDynSystem :=
    (fun
      | none => Sum.inl PUnit.unit
      | some answer => Sum.inr answer) ⇆
    fun
      | none => fun answer => some answer
      | some _ => PEmpty.elim
  init := fun _ ↦ none

/-- The second phase asks another Boolean query and returns a value depending on both the first
answer and its own typed answer. -/
@[expose]
def secondQueryMachine : DynSystem.DynComputation boolResponse Bool Nat where
  State := Bool × Option Bool
  toDynSystem :=
    (fun state : Bool × Option Bool => match state.2 with
      | none => Sum.inl PUnit.unit
      | some answer => Sum.inr (if state.1 = answer then (9 : Nat) else (4 : Nat))) ⇆
    fun state : Bool × Option Bool => match state.2 with
      | none => fun answer => (state.1, some answer)
      | some _ => PEmpty.elim
  init := fun first ↦ (first, none)

/-- Pinned unconstrained boundary for the first query phase. -/
abbrev firstQueryBoundary : Boundary StepClass.unconstrained.{0, 0} boolResponse PUnit Bool :=
  Boundary.unconstrained boolResponse PUnit Bool

/-- Pinned output representation for the natural-number result of the second phase. -/
abbrev natOutputRep : StepClass.unconstrained.{0, 0}.Str Nat := PUnit.unit

/-- Positive-cost realization of the first typed query. -/
@[expose]
def firstQueryRealization : QuantitativeRealization unitCostBackend firstQueryBoundary where
  machine := firstQueryMachine
  state := PUnit.unit
  initCode := PUnit.unit
  headCode := PUnit.unit
  updateCode := PUnit.unit

/-- Positive-cost realization of the answer-dependent second typed query. -/
@[expose]
def secondQueryRealization :
    QuantitativeRealization unitCostBackend (firstQueryBoundary.mid natOutputRep) where
  machine := secondQueryMachine
  state := PUnit.unit
  initCode := PUnit.unit
  headCode := PUnit.unit
  updateCode := PUnit.unit

/-- Exact envelope for either one-query phase under `unitCostBackend`. -/
@[expose]
def oneQueryBound : ExecutionCost := ⟨4, 1, 2, 1, 1⟩

/-- Exact envelope for the two-query composite under `unitCostBackend`. -/
@[expose]
def twoQueryBound : ExecutionCost := ⟨6, 2, 4, 1, 1⟩

/-- A concrete first-phase trace carrying an arbitrary typed Boolean answer. -/
def firstQueryTrace (answer : Bool) :
    firstQueryRealization.ExecutionTrace
      (firstQueryRealization.machine.init PUnit.unit) (some answer) :=
  .query (position := PUnit.unit) (next := fun answer ↦ some answer)
    rfl answer (.nil (R := firstQueryRealization) (some answer))

/-- A two-query composite trace. The first answer changes the second machine's initial state; the
second query then moves the composite into the right state summand. -/
def queryCrossingTrace (first answer : Bool) :
    (firstQueryRealization.seqComp secondQueryRealization).ExecutionTrace
      ((firstQueryRealization.seqComp secondQueryRealization).machine.init PUnit.unit)
      (Sum.inr (first, some answer)) :=
  .query (position := PUnit.unit) (next := fun first ↦ Sum.inl (some first)) rfl first
    (.query (position := PUnit.unit)
      (next := fun answer ↦ Sum.inr (first, some answer)) rfl answer
      (.nil (R := firstQueryRealization.seqComp secondQueryRealization)
        (Sum.inr (first, some answer))))

/-- The first typed answer is genuinely handed to phase two and affects its returned result. -/
example :
    (firstQueryRealization.seqComp secondQueryRealization).machine.view
      (Sum.inr (true, some false)) = Sum.inl 4 := rfl

/-- The full query-crossing trace realizes every nonzero resource component selected by the
test backend. -/
example :
    (firstQueryRealization.seqComp secondQueryRealization).executionCost PUnit.unit
      (queryCrossingTrace true false) = twoQueryBound := rfl

/-- Every well-typed Boolean response is admitted by the querying fixtures. -/
@[expose]
def allowsBool : ∀ position, boolResponse.B position → Prop := fun _ _ ↦ True

/-- Transition work is exactly two units per typed query in `unitCostBackend`. -/
theorem traceWork_unitCost {p : PFunctor.{0, 0}} [DecidableEq p.A]
    {input output : Type} {bd : Boundary StepClass.unconstrained.{0, 0} p input output}
    {R : QuantitativeRealization unitCostBackend bd} {start finish : R.machine.State}
    (trace : R.ExecutionTrace start finish) : trace.cost.work = 2 * trace.length := by
  induction trace with
  | nil => rfl
  | query view_eq direction tail ih =>
      change 2 + tail.cost.work = 2 * (tail.length + 1)
      calc
        2 + tail.cost.work = 2 + 2 * tail.length := congrArg (fun work ↦ 2 + work) ih
        _ = 2 * (tail.length + 1) := by omega

/-- Encoded boundary traffic is exactly two units per typed query in `unitCostBackend`. -/
theorem traceTraffic_unitCost {p : PFunctor.{0, 0}} [DecidableEq p.A]
    {input output : Type} {bd : Boundary StepClass.unconstrained.{0, 0} p input output}
    {R : QuantitativeRealization unitCostBackend bd} {start finish : R.machine.State}
    (trace : R.ExecutionTrace start finish) : trace.cost.traffic = 2 * trace.length := by
  induction trace with
  | nil => rfl
  | query view_eq direction tail ih =>
      change 2 + tail.cost.traffic = 2 * (tail.length + 1)
      calc
        2 + tail.cost.traffic = 2 + 2 * tail.length :=
          congrArg (fun traffic ↦ 2 + traffic) ih
        _ = 2 * (tail.length + 1) := by omega

/-- Every transition observation has the backend's selected unit state-size envelope. -/
theorem tracePeakState_unitCost {p : PFunctor.{0, 0}} [DecidableEq p.A]
    {input output : Type} {bd : Boundary StepClass.unconstrained.{0, 0} p input output}
    {R : QuantitativeRealization unitCostBackend bd} {start finish : R.machine.State}
    (trace : R.ExecutionTrace start finish) : trace.cost.peakStateSize ≤ 1 := by
  induction trace with
  | nil => exact Nat.zero_le 1
  | query view_eq direction tail ih =>
      change max 1 tail.cost.peakStateSize ≤ 1
      exact Nat.max_le.mpr ⟨le_rfl, ih⟩

/-- Every transition readout has the backend's selected unit size envelope. -/
theorem tracePeakHead_unitCost {p : PFunctor.{0, 0}} [DecidableEq p.A]
    {input output : Type} {bd : Boundary StepClass.unconstrained.{0, 0} p input output}
    {R : QuantitativeRealization unitCostBackend bd} {start finish : R.machine.State}
    (trace : R.ExecutionTrace start finish) : trace.cost.peakHeadSize ≤ 1 := by
  induction trace with
  | nil => exact Nat.zero_le 1
  | query view_eq direction tail ih =>
      change max 1 tail.cost.peakHeadSize ≤ 1
      exact Nat.max_le.mpr ⟨le_rfl, ih⟩

/-- Exact resource envelope determined by a syntactic query count in `unitCostBackend`. -/
abbrev unitCostEnvelope (queries : Nat) : ExecutionCost :=
  ⟨2 * queries + 2, queries, 2 * queries, 1, 1⟩

/-- Exact execution cost as a function of syntactic query length in `unitCostBackend`. -/
theorem executionCost_unitCost {p : PFunctor.{0, 0}} [DecidableEq p.A]
    {input output : Type} {bd : Boundary StepClass.unconstrained.{0, 0} p input output}
    {R : QuantitativeRealization unitCostBackend bd} (inputValue : input)
    {finish : R.machine.State}
    (trace : R.ExecutionTrace (R.machine.init inputValue) finish) :
    R.executionCost inputValue trace = unitCostEnvelope trace.length := by
  apply ExecutionCost.ext
  · change 1 + trace.cost.work + 1 = 2 * trace.length + 2
    calc
      1 + trace.cost.work + 1 = 1 + 2 * trace.length + 1 :=
        congrArg (fun work ↦ 1 + work + 1) (traceWork_unitCost trace)
      _ = 2 * trace.length + 2 := by omega
  · exact R.queries_executionCost inputValue trace
  · simp only [QuantitativeRealization.executionCost, ExecutionCost.traffic_add,
      ExecutionCost.traffic_ofWork, ExecutionCost.traffic_observe, Nat.zero_add, Nat.add_zero]
    exact traceTraffic_unitCost trace
  · simp only [QuantitativeRealization.executionCost, ExecutionCost.peakStateSize_add,
      ExecutionCost.peakStateSize_observe, ExecutionCost.ofWork, Nat.zero_max, Nat.max_zero]
    exact Nat.max_eq_right (tracePeakState_unitCost trace)
  · simp only [QuantitativeRealization.executionCost, ExecutionCost.peakHeadSize_add,
      ExecutionCost.peakHeadSize_observe, ExecutionCost.ofWork, Nat.zero_max, Nat.max_zero]
    exact Nat.max_eq_right (tracePeakHead_unitCost trace)

/-- The exact unit-cost envelope is monotone in its syntactic query count. -/
theorem unitCostEnvelope_mono {left right : Nat} (h : left ≤ right) :
    unitCostEnvelope left ≤ unitCostEnvelope right := by
  change 2 * left + 2 ≤ 2 * right + 2 ∧ left ≤ right ∧
    2 * left ≤ 2 * right ∧ 1 ≤ 1 ∧ 1 ≤ 1
  exact ⟨by omega, h, Nat.mul_le_mul_left 2 h, le_rfl, le_rfl⟩

/-- Splitting a run into two source phases can only increase the unit-cost envelope: each phase
has its own initialization and final readout. -/
theorem unitCostEnvelope_add (left right : Nat) :
    unitCostEnvelope (left + right) ≤ unitCostEnvelope left + unitCostEnvelope right := by
  change 2 * (left + right) + 2 ≤ (2 * left + 2) + (2 * right + 2) ∧
    left + right ≤ left + right ∧ 2 * (left + right) ≤ 2 * left + 2 * right ∧
      1 ≤ max 1 1 ∧ 1 ≤ max 1 1
  exact ⟨by omega, le_rfl, by omega, Nat.le_max_left 1 1, Nat.le_max_left 1 1⟩

/-- A syntactic trace-length bound induces the corresponding positive resource envelope for every
machine represented in the constant-positive test backend. -/
theorem executionCost_le_unitCost {p : PFunctor.{0, 0}} [DecidableEq p.A]
    {input output : Type} {bd : Boundary StepClass.unconstrained.{0, 0} p input output}
    {R : QuantitativeRealization unitCostBackend bd} (inputValue : input)
    {finish : R.machine.State}
    (trace : R.ExecutionTrace (R.machine.init inputValue) finish) (queries : Nat)
    (hlength : trace.length ≤ queries) :
    R.executionCost inputValue trace ≤ unitCostEnvelope queries := by
  rw [executionCost_unitCost]
  exact unitCostEnvelope_mono hlength

/-- Rank one before the typed query and rank zero once it is answered. The ranks are exposed,
since the potential certificate in `QuantitativeResource.lean` builds on this certificate and
reads them. -/
@[expose]
def firstQueryRanked : RankedRunCertificate firstQueryRealization allowsBool where
  rank
    | none => 1
    | some _ => 0
  returns_of_rank_zero
    | none, h => absurd h Nat.one_ne_zero
    | some answer, _ => ⟨answer, rfl⟩
  decreases := by
    intro state position next view_eq direction _
    cases state with
    | none =>
        cases position
        cases view_eq
        exact Nat.zero_lt_one
    | some answer =>
        change Sum.inl answer = Sum.inr _ at view_eq
        contradiction
  progress _ := ⟨false, trivial⟩

/-- The first phase has the exact one-query resource envelope, derived by
`RankedRunCertificate.runsWithinUnder` from a pathwise cost bound and `firstQueryRanked`, whose
decrease obligation is met on a real query. Rank one is the whole query budget, so the derivation
fails if an answer has to drop the rank by more than one or if resolution needs more fuel than the
initial rank. The potential certificate in `QuantitativeResource.lean` reaches the same theorem
from the same rank certificate through `RankedResource.PotentialCertificate.runsWithinUnder`. -/
theorem firstQueryRunsWithin :
    firstQueryRealization.RunsWithinUnder allowsBool (fun _ ↦ oneQueryBound) := by
  apply firstQueryRanked.runsWithinUnder
  · intro input finish trace htrace
    cases input
    cases trace with
    | nil =>
        exact executionCost_le_unitCost PUnit.unit (.nil _) 1 (by change 0 ≤ 1; omega)
    | query view_eq direction tail =>
        simp only [purePower_A] at view_eq
        cases view_eq
        have hreturn : firstQueryRealization.machine.view (some direction) =
            Sum.inl direction := rfl
        obtain ⟨rfl, hcost⟩ := tail.finish_eq_and_cost_eq_zero_of_view_return hreturn
        have hlength : tail.length = 0 := by
          rw [← tail.queries_cost, hcost]
          rfl
        apply executionCost_le_unitCost PUnit.unit _ 1
        change tail.length + 1 ≤ 1
        omega
  · intro input
    exact le_rfl

/-- The second, answer-dependent phase has the same exact one-query resource envelope. -/
theorem secondQueryRunsWithin :
    secondQueryRealization.RunsWithinUnder allowsBool (fun _ ↦ oneQueryBound) := by
  refine ⟨?_, ?_, ?_⟩
  · intro input finish trace htrace
    cases trace with
    | nil =>
        exact executionCost_le_unitCost input (.nil _) 1 (by change 0 ≤ 1; omega)
    | query view_eq direction tail =>
        simp only [purePower_A] at view_eq
        cases view_eq
        change Bool at direction
        have hreturn : secondQueryRealization.machine.view (input, some direction) =
            Sum.inl (if input = direction then 9 else 4) := rfl
        obtain ⟨rfl, hcost⟩ := tail.finish_eq_and_cost_eq_zero_of_view_return hreturn
        have hlength : tail.length = 0 := by
          rw [← tail.queries_cost, hcost]
          rfl
        apply executionCost_le_unitCost input _ 1
        change tail.length + 1 ≤ 1
        omega
  · intro input
    apply (secondQueryMachine.resolvesInUnder_query_succ_iff allowsBool 0 (input, none)
      PUnit.unit (fun answer ↦ (input, some answer)) rfl).mpr
    intro direction hdirection
    change Bool at direction
    exact secondQueryMachine.resolvesInUnder_return allowsBool 0 (input, some direction)
      (if input = direction then 9 else 4) rfl
  · intro input state trace htrace position next view_eq
    exact ⟨false, trivial⟩

/-- Every reached first-phase answer fits the uniform one-query envelope of phase two. -/
@[expose]
def queryHandoffBound :
    SeqCompHandoffBound firstQueryRealization allowsBool (fun _ ↦ oneQueryBound) where
  bound _ := oneQueryBound
  returned_le := by
    intro input finish trace htrace value view_eq
    exact le_rfl

/-- A universal zero-overhead cost certificate for the query-crossing composite.

The exact unit-cost formula and exact phase-source query accounting show that the source phases
already dominate the composite in all five resource components. A two-phase source pays for one
additional initialization and final readout, while its query count and encoded traffic agree
exactly with the composite prefix. -/
@[expose]
def querySeqCompCost :
    SeqCompCostCertificate firstQueryRealization secondQueryRealization allowsBool where
  overhead _ := 0
  cost_le := by
    intro input finish trace htrace
    have hlength :=
      trace.length_seqCompSource firstQueryRealization secondQueryRealization
    have hcompositeCost := executionCost_unitCost
      (R := firstQueryRealization.seqComp secondQueryRealization) input trace
    rw [hcompositeCost, add_zero]
    generalize hsourceEq :
      trace.seqCompSource firstQueryRealization secondQueryRealization = source
      at hlength ⊢
    cases source with
    | left leftTrace leftView =>
        simp only [SeqCompTraceSource.length] at hlength
        simp only [SeqCompTraceSource.cost]
        rw [executionCost_unitCost (R := firstQueryRealization)]
        exact unitCostEnvelope_mono (Nat.le_of_eq hlength.symm)
    | handoff leftTrace returned =>
        simp only [SeqCompTraceSource.length] at hlength
        simp only [SeqCompTraceSource.cost]
        rw [executionCost_unitCost (R := firstQueryRealization),
          executionCost_unitCost (R := secondQueryRealization)]
        exact (unitCostEnvelope_mono (Nat.le_of_eq hlength.symm)).trans
          (ExecutionCost.le_add_right _ _)
    | right leftTrace returned rightTrace =>
        simp only [SeqCompTraceSource.length] at hlength
        simp only [SeqCompTraceSource.cost]
        rw [executionCost_unitCost (R := firstQueryRealization),
          executionCost_unitCost (R := secondQueryRealization)]
        exact (unitCostEnvelope_mono (Nat.le_of_eq hlength.symm)).trans
          (unitCostEnvelope_add leftTrace.length rightTrace.length)

/-- The real bounded sequential-composition theorem closes the two querying phases from their
independent run bounds, the handoff envelope, and the universal structural-cost certificate. -/
theorem querySeqCompRunsWithin :
    (firstQueryRealization.seqComp secondQueryRealization).RunsWithinUnder allowsBool
      (fun input ↦ oneQueryBound + queryHandoffBound.bound input +
        querySeqCompCost.overhead input) :=
  QuantitativeRealization.RunsWithinUnder.seqComp firstQueryRunsWithin
    secondQueryRunsWithin queryHandoffBound querySeqCompCost

/-- Evaluating `seqCompSource` on the crossing trace gives the `right` source with one query in
each phase, a split that the length law `length_seqCompSource` cannot tell from two queries in one
phase. The phase indices of this fixture allow no other split, so the check fails when the
decomposition stops computing through its query cases, as under well-founded recursion. -/
example :
    match (queryCrossingTrace true false).seqCompSource firstQueryRealization
        secondQueryRealization with
    | .right left _ right => left.length = 1 ∧ right.length = 1 :=
  ⟨rfl, rfl⟩

/-- The derived composite resource function reduces to an explicit nonzero five-component
bound, making the theorem usable without inspecting the certificate internals. -/
example :
    (firstQueryRealization.seqComp secondQueryRealization).RunsWithinUnder allowsBool
      (fun _ ↦ ⟨8, 2, 4, 1, 1⟩) := by
  have hbound :
      (fun input ↦ oneQueryBound + queryHandoffBound.bound input +
        querySeqCompCost.overhead input) = (fun _ ↦ ⟨8, 2, 4, 1, 1⟩) := by
    funext input
    simp only [oneQueryBound, queryHandoffBound, querySeqCompCost]
    apply ExecutionCost.ext <;> rfl
  rw [← hbound]
  exact querySeqCompRunsWithin

/-! ## Result postcomposition -/

/-- Executable code for `Bool.toNat` on the first phase's returned answer. Like every code of
`unitCostBackend`, it costs one unit of work. -/
def boolToNatCode : unitCostBackend.Realizer firstQueryBoundary.out natOutputRep Bool.toNat :=
  PUnit.unit

/-- Zero-overhead result-mapping certificate for the first phase. Every code of `unitCostBackend`
costs one unit, so by `executionCost_unitCost` a mapped prefix and its recovered source prefix both
cost the nonzero `unitCostEnvelope` of their common length. The certificate therefore fails if
`MapResultCostCertificate.cost_le` charges its source side for fewer queries than the mapped prefix,
for example against the empty source prefix, which a zero-cost backend accepts. It cannot see how
`mapResult` charges its readout, because every code costs the same here, and it cannot see a
recovered source that drops a query, because the endpoints of a trace fix that source on this
fixture. -/
def firstQueryMapCost :
    MapResultCostCertificate firstQueryRealization boolToNatCode allowsBool where
  overhead _ := 0
  cost_le := by
    intro input finish trace _
    have hlength : ∀ {start stop : firstQueryRealization.machine.State}
        (mapped : (firstQueryRealization.mapResult boolToNatCode).ExecutionTrace start stop),
        (mapped.ofMapResult firstQueryRealization boolToNatCode).length = mapped.length := by
      intro start stop mapped
      fun_induction mapped.ofMapResult firstQueryRealization boolToNatCode <;>
        simp [QuantitativeRealization.ExecutionTrace.length, *]
    rw [executionCost_unitCost, executionCost_unitCost, hlength, add_zero]

/-- Result postcomposition transfers the first phase's one-query bound, whose resolution passes a
real query, through the certificate above. It fails if `RunsWithinUnder.mapResult` gains a
hypothesis that a querying source with positive costs does not meet. -/
example :
    (firstQueryRealization.mapResult boolToNatCode).RunsWithinUnder allowsBool
      (fun input ↦ oneQueryBound + firstQueryMapCost.overhead input) :=
  firstQueryRunsWithin.mapResult boolToNatCode firstQueryMapCost

end PFunctor.QuantitativeBoundedClosureTest

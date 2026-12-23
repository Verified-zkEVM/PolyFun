/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure
public import PolyFun.PFunctor.Free.Path.Bounded
public import PolyFun.PFunctor.Free.Path.Charge
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Measure semantics of typed interaction paths

This file gives the distribution of the path a program takes and of the number of queries it
makes, when each answer is drawn from the answer measure of `PFunctor.AnswerMeasure` and the
answer spaces are discrete.

`PFunctor.FreeM.withPath` (in `PolyFun/PFunctor/Free/Path/Execution.lean`) records the
root-to-leaf path selected by the answers to a program's queries. `pathMeasure` interprets this
program in a measurable space chosen by the caller. To count queries, `queryCountMeasure` uses
`PFunctor.FreeM.withPathLength` to return the length before interpreting the program. It
therefore needs a measurable space only on the answers and on `ℕ`.

When the answer spaces are discrete, both measures have total mass one. In this setting a
measurable path length recovers the query-count measure by pushforward, and a measurable
output map recovers the program's output measure.

## Main definitions

* `PFunctor.FreeM.pathMeasure`: the distribution of the path a program takes.
* `PFunctor.FreeM.queryCountMeasure`: the distribution of the number of queries.
* `PFunctor.FreeM.expectedQueryCount`: the expected number of queries.

## Main statements

* `PFunctor.FreeM.map_length_pathMeasure`, `PFunctor.FreeM.map_output_pathMeasure`: on a
  discrete path space, the path measure pushes forward to the query-count measure and to the
  program's output measure.
* `PFunctor.FreeM.pathMeasure_bind`, `PFunctor.FreeM.pathMeasure_joinBind`: the path of a bind is
  drawn by drawing a path of the first program and then one of its continuation, so the
  probability of a joined path is the product of the probabilities of its parts.
* `PFunctor.FreeM.expectedQueryCount_le_of_isTotalRollBound`: a total roll bound on a program
  bounds its expected number of queries.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe u v w uA

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, u}} [∀ a, MeasurableSpace (P.B a)] [P.AnswerMeasure]
  [∀ a, DiscreteMeasurableSpace (P.B a)] {α : Type v}

/-! ## Observable measures -/

/-- The measure of fully typed paths through `program` for an explicitly selected measurable
space on its dependent path type. It is the denotation `denote (withPath program)` of the
program that returns its own path. -/
noncomputable def pathMeasure (program : FreeM P α)
    [MeasurableSpace (Path program)] : Measure (Path program) :=
  denote (withPath program)

/-- The measure on query counts obtained by returning the length of each completed path.
Counting before denotation makes this independent of a measurable space on `Path program`. -/
noncomputable def queryCountMeasure (program : FreeM P α) : Measure ℕ :=
  denote (withPathLength program)

/-- Over discrete answers, the path measure has total mass one. -/
instance pathMeasure.instIsProbabilityMeasure (program : FreeM P α)
    [MeasurableSpace (Path program)] : IsProbabilityMeasure (pathMeasure program) :=
  inferInstanceAs (IsProbabilityMeasure (denote (withPath program)))

/-- Over discrete answers, the query-count measure has total mass one. -/
instance queryCountMeasure.instIsProbabilityMeasure (program : FreeM P α) :
    IsProbabilityMeasure (queryCountMeasure program) :=
  inferInstanceAs (IsProbabilityMeasure (denote (withPathLength program)))

/-- The expected number of interactions on a completed typed path. -/
noncomputable def expectedQueryCount (program : FreeM P α) : ℝ≥0∞ :=
  ∫⁻ count, (count : ℝ≥0∞) ∂queryCountMeasure program

/-! ## Marginals and projections -/

/-- If path length is measurable, its distribution under the path measure is the query-count
measure. -/
theorem map_length_pathMeasure_of_measurable (program : FreeM P α)
    [MeasurableSpace (Path program)] (h : Measurable (Path.length program)) :
    (pathMeasure program).map (Path.length program) = queryCountMeasure program :=
  (denote_map_of_measurable (withPath program) (Path.length program) h).symm

/-- On a discrete path space, pushing the path measure through length gives the query-count
measure. -/
theorem map_length_pathMeasure (program : FreeM P α)
    [MeasurableSpace (Path program)] [DiscreteMeasurableSpace (Path program)] :
    (pathMeasure program).map (Path.length program) = queryCountMeasure program :=
  map_length_pathMeasure_of_measurable program Measurable.of_discrete

/-- If the selected leaf's output is a measurable function of the path, its distribution under
the path measure is the program denotation. -/
theorem map_output_pathMeasure_of_measurable [MeasurableSpace α] (program : FreeM P α)
    [MeasurableSpace (Path program)] (h : Measurable (output program)) :
    (pathMeasure program).map (output program) = denote program := by
  calc
    _ = denote (FreeM.map (output program) (withPath program)) :=
      (denote_map_of_measurable (withPath program) (output program) h).symm
    _ = denote program := congrArg denote (map_output_withPath program)

/-- On a discrete path space, reading the output at the selected leaf recovers the program
denotation. -/
theorem map_output_pathMeasure [MeasurableSpace α] (program : FreeM P α)
    [MeasurableSpace (Path program)] [DiscreteMeasurableSpace (Path program)] :
    (pathMeasure program).map (output program) = denote program :=
  map_output_pathMeasure_of_measurable program Measurable.of_discrete

/-! ## Paths of a bind -/

section Bind

variable {β : Type w} (x : FreeM P α) (f : α → FreeM P β)
  [MeasurableSpace (Path x)] [DiscreteMeasurableSpace (Path x)]
  [∀ p, MeasurableSpace (Path (f (output x p)))]
  [∀ p, DiscreteMeasurableSpace (Path (f (output x p)))]
  [MeasurableSpace (Path (x.bind f))]

/-- The path of a bind is distributed as a path of the first program joined with a path of the
continuation at its output. -/
theorem pathMeasure_bind : pathMeasure (x.bind f) =
    (pathMeasure x).bind fun p => (pathMeasure (f (output x p))).map (Path.joinBind x f p) := by
  unfold pathMeasure
  rw [withPath_bind, denote_bind_of_discrete]
  exact congrArg _ (funext fun p => denote_map_of_discrete _ _)

/-- The probability of a joined path is the product of the probabilities of its parts. The second
is taken in the continuation that the first selects. -/
theorem pathMeasure_joinBind [MeasurableSingletonClass (Path (x.bind f))] (p : Path x)
    (q : Path (f (output x p))) : pathMeasure (x.bind f) {Path.joinBind x f p q} =
      pathMeasure x {p} * pathMeasure (f (output x p)) {q} := by
  have h (r : Path x) : (pathMeasure (f (output x r))).map (Path.joinBind x f r)
      {Path.joinBind x f p q} =
      ({p} : Set (Path x)).indicator (fun _ => pathMeasure (f (output x p)) {q}) r := by
    rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
    by_cases hr : r = p
    · subst hr
      rw [Set.indicator_of_mem rfl]
      refine congrArg _ (Set.ext fun s => ⟨fun e => ?_, congrArg _⟩)
      simpa using congrArg (Path.splitBind x f) e
    · rw [Set.indicator_of_notMem hr, Set.eq_empty_of_forall_notMem (s := _ ⁻¹' _), measure_empty]
      exact fun s e => hr (by simpa using congrArg (fun z => (Path.splitBind x f z).1) e)
  rw [pathMeasure_bind, Measure.bind_apply (measurableSet_singleton _) .of_discrete]
  simp only [h]
  rw [lintegral_indicator_const (measurableSet_singleton p), mul_comm]

end Bind

/-! ## Exact and worst-case path lengths -/

/-- If every typed path has length `count`, then the query-count measure is the Dirac measure at
`count`. The statement needs no measurable space on `Path program`: the proof picks the discrete
one locally. -/
theorem queryCountMeasure_eq_dirac_of_length_eq (program : FreeM P α) (count : ℕ)
    (hlength : ∀ path : Path program, Path.length program path = count) :
    queryCountMeasure program = Measure.dirac count := by
  let _ : MeasurableSpace (Path program) := ⊤
  rw [← map_length_pathMeasure]
  have hfun : Path.length program = fun _ ↦ count := funext hlength
  rw [hfun, Measure.map_const]
  simp

/-- A pointwise constant typed-path length has that exact expectation. -/
theorem expectedQueryCount_eq_of_length_eq (program : FreeM P α) (count : ℕ)
    (hlength : ∀ path : Path program, Path.length program path = count) :
    expectedQueryCount program = (count : ℝ≥0∞) := by
  rw [expectedQueryCount, queryCountMeasure_eq_dirac_of_length_eq program count hlength]
  simp

/-- If every branch of `program` makes at most `bound` queries (`IsTotalRollBound`), then the
expected number of queries is at most `bound` under the probability measures of
`PFunctor.AnswerMeasure` and discrete answer spaces.

The proof bounds each path length by `PFunctor.FreeM.Path.length_le_of_isTotalRollBound` and
uses that the query-count measure has total mass one. -/
theorem expectedQueryCount_le_of_isTotalRollBound (program : FreeM P α) {bound : ℕ}
    (hbound : program.IsTotalRollBound bound) :
    expectedQueryCount program ≤ (bound : ℝ≥0∞) := by
  let _ : MeasurableSpace (Path program) := ⊤
  rw [expectedQueryCount, ← map_length_pathMeasure,
    MeasureTheory.lintegral_map Measurable.of_discrete Measurable.of_discrete]
  refine (lintegral_mono (g := fun _ => (bound : ℝ≥0∞)) fun path => ?_).trans_eq (by simp)
  exact Nat.cast_le.2 (Path.length_le_of_isTotalRollBound program hbound path)

end PFunctor.FreeM

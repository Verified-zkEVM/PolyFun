/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure
public import ToCslib.MeasureTheory.Measure.Except

/-!
# Successful-output measure semantics for exceptional computations

An `ExceptT ε m` computation denotes the pullback of its underlying `Except ε α`-valued
measure along the measurable embedding `Except.ok`. An error therefore counts as missing
successful mass. The measure of `mx.run` still shows the errors, for a caller that needs them.

The construction uses Mathlib's `Measure.comap` and needs no measure operation specific to the
transformer. The pure, map, and bind laws inherit the base monad's measure laws. The full bind
law (`instLawfulEvalDistSemanticsExceptT`) needs only that the continuation's successful-output
measures depend measurably on the intermediate value, not its run measures, which also carry the
errors.

## Main definitions

* `instEvalDistSemanticsExceptT`: the successful-output measure of an `ExceptT ε m` computation,
  the pullback of its run measure along `Except.ok`.

## Main statements

* `ExceptT.evalDist_eq_comap_ok`: unfolds the semantics to the pullback along `Except.ok`.
* `ExceptT.evalDist_throw`: a thrown error has zero successful-output measure.
* `ExceptT.evalDist_liftM`: lifting a computation into `ExceptT` keeps its output measure.
* `ExceptT.evalDist_bind`: the bind law, for continuations whose run measures are measurable.
* `instLawfulEvalDistSemanticsExceptT`: the semantics satisfies the measurable Giry laws when the
  base semantics does.

## Implementation notes

The instances have priority 20, below the default, so that an instance for a monad
that unfolds to `ExceptT ε m` takes precedence over these generic ones.
-/

public section

open MeasureTheory

universe u v

/-- Interpret successful `ExceptT` results by pulling the run measure back along `Except.ok`. -/
noncomputable instance (priority := 20) instEvalDistSemanticsExceptT
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v} [EvalDistSemantics m] :
    EvalDistSemantics (ExceptT ε m) where
  denote mx := (evalDist mx.run).comap Except.ok
  apply_univ_le_one mx :=
    calc
      (evalDist mx.run).comap Except.ok Set.univ
          = evalDist mx.run (Except.ok '' Set.univ) :=
            Except.measurableEmbedding_ok.comap_apply _ _
      _ ≤ evalDist mx.run Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ 1 := evalDist_apply_univ_le_one mx.run

/-- Unfold the successful-output semantics to Mathlib's pullback along `Except.ok`. -/
theorem ExceptT.evalDist_eq_comap_ok
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v} [EvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (mx : ExceptT ε m α) :
    evalDist mx = (evalDist mx.run).comap Except.ok := by
  rfl

/-- The successful-output measure of an exceptional computation on an event is the
run measure of the corresponding `Except.ok` outcomes. -/
theorem ExceptT.evalDist_apply
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v} [EvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (mx : ExceptT ε m α) {event : Set α} :
    evalDist mx event = evalDist mx.run (Except.ok '' event) :=
  Except.measurableEmbedding_ok.comap_apply _ _

/-- The total successful mass of an exceptional computation is the mass of its `ok` branch. -/
@[simp]
theorem ExceptT.evalDist_apply_univ
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v} [EvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (mx : ExceptT ε m α) :
    evalDist mx Set.univ = evalDist mx.run (Set.range Except.ok) := by
  rw [ExceptT.evalDist_apply, Set.image_univ]

/-- Pure exceptional computations have Dirac successful-output semantics. -/
theorem ExceptT.evalDist_pure
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [EvalDistSemantics m] [LawfulPureEvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (x : α) :
    evalDist (pure x : ExceptT ε m α) = Measure.dirac x := by
  rw [ExceptT.evalDist_eq_comap_ok, ExceptT.run_pure, _root_.evalDist_pure,
    Measure.comap_ok_dirac_ok]

/-- Exceptional semantics preserves pure whenever the base semantics does. -/
instance (priority := 20) instLawfulPureEvalDistSemanticsExceptT
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [EvalDistSemantics m] [LawfulPureEvalDistSemantics m] :
    LawfulPureEvalDistSemantics (ExceptT ε m) where
  denote_pure := ExceptT.evalDist_pure

/-- Throwing an exception carries no successful-output mass. -/
@[simp]
theorem ExceptT.evalDist_throw
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [EvalDistSemantics m] [LawfulPureEvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (error : ε) :
    evalDist (throw error : ExceptT ε m α) = 0 := by
  rw [ExceptT.evalDist_eq_comap_ok, ExceptT.run_throw, _root_.evalDist_pure,
    Measure.comap_ok_dirac_error]

/-- Lifting a computation into `ExceptT` preserves its successful-output measure. -/
@[simp]
theorem ExceptT.evalDist_liftM
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (mx : m α) :
    evalDist (liftM mx : ExceptT ε m α) = evalDist mx := by
  rw [ExceptT.evalDist_eq_comap_ok, ExceptT.run_liftM,
    _root_.evalDist_map mx Except.measurable_ok,
    Except.measurableEmbedding_ok.comap_map]

/-- Lifting a lossless computation into the exceptional monad preserves its probability measure. -/
instance ExceptT.isProbabilityMeasure_evalDist_liftM
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α : Type u} [MeasurableSpace α] (mx : m α) [IsProbabilityMeasure (evalDist mx)] :
    IsProbabilityMeasure (evalDist (liftM mx : ExceptT ε m α)) := by
  rw [ExceptT.evalDist_liftM]
  infer_instance

/-- A measurable map of successful exceptional results is the measure pushforward. -/
theorem ExceptT.evalDist_map
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (mx : ExceptT ε m α) (f : α → β) (hf : Measurable f) :
    evalDist (f <$> mx) = (evalDist mx).map f := by
  rw [ExceptT.evalDist_eq_comap_ok, ExceptT.run_map,
    _root_.evalDist_map mx.run (Except.measurable_map hf), Measure.comap_ok_map _ f hf,
    ExceptT.evalDist_eq_comap_ok]

/-- A measurable family of full run measures suffices to compose exceptional denotations. -/
theorem ExceptT.evalDist_bind
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (mx : ExceptT ε m α) (f : α → ExceptT ε m β)
    (hf : Measurable fun x => evalDist (f x).run) :
    evalDist (mx >>= f) = Measure.bind (evalDist mx) fun x => evalDist (f x) := by
  simp_rw [ExceptT.evalDist_eq_comap_ok]
  have hCont : (fun value : Except ε α =>
      evalDist (match value with
        | .ok x => (f x).run
        | .error error => pure (Except.error error))) =
      (fun value => match value with
        | .error error => Measure.dirac (Except.error error)
        | .ok x => evalDist (f x).run) := by
    funext value
    cases value <;> simp only [_root_.evalDist_pure]
  have hBindCont : Measurable fun value : Except ε α =>
      evalDist (match value with
        | .ok x => (f x).run
        | .error error => pure (Except.error error)) := by
    rw [hCont]
    exact Except.measurable_elim
      (Measure.measurable_dirac.comp Except.measurable_error) hf
  have hRun : evalDist (mx >>= f).run = Measure.bind (evalDist mx.run) fun value =>
      evalDist (match value with
        | .ok x => (f x).run
        | .error error => pure (Except.error error)) := by
    rw [ExceptT.run_bind]
    exact _root_.evalDist_bind mx.run
      (fun value => match value with
        | .ok x => (f x).run
        | .error error => pure (Except.error error)) hBindCont
  rw [hRun]
  rw [hCont]
  exact Measure.comap_ok_bind (evalDist mx.run) (fun x => evalDist (f x).run) hf

/-- Discrete intermediate values discharge the run-measurability premise of
`ExceptT.evalDist_bind`. -/
theorem ExceptT.evalDist_bind_of_discrete
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    {α β : Type u} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (mx : ExceptT ε m α) (f : α → ExceptT ε m β) :
    evalDist (mx >>= f) = Measure.bind (evalDist mx) fun x => evalDist (f x) :=
  ExceptT.evalDist_bind mx f Measurable.of_discrete

/-- Exceptional semantics satisfies the measurable-bind law for successful-output families. The
full-run observer refines the source space, whose identity map transports the source measure. -/
instance (priority := 20) instLawfulEvalDistSemanticsExceptT
    {ε : Type u} [MeasurableSpace ε] {m : Type u → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m] :
    LawfulEvalDistSemantics (ExceptT ε m) where
  denote_bind {α β} mα mβ mx f hf := by
    let mObs := mα ⊔ MeasurableSpace.comap (fun x ↦ evalDist (f x).run) inferInstance
    have hId : @Measurable α α mObs mα id :=
      Measurable.of_comap_le (by simpa only [MeasurableSpace.comap_id] using
        (le_sup_left : mα ≤ mObs))
    have hRun : @Measurable α (Measure (Except ε β)) mObs _
        (fun x ↦ evalDist (f x).run) := Measurable.of_comap_le le_sup_right
    have hmap := @ExceptT.evalDist_map ε _ m _ _ _ _ α α mObs mα mx id hId
    rw [id_map] at hmap
    rw [hmap, @Measure.bind_map α α mObs mα β mβ _ _ _
      (@Measurable.aemeasurable α α mObs mα id _ hId) hf.aemeasurable]
    exact @ExceptT.evalDist_bind ε _ m _ _ _ α β mObs mβ mx f hRun

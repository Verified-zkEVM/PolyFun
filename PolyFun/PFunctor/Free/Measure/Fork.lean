/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Sum
public import PolyFun.PFunctor.Free.Measure.Lintegral
public import PolyFun.PFunctor.Free.Measure.Stopping
public import PolyFun.PFunctor.Free.WP.Stopping
public import ToCslib.MeasureTheory.Integral.Lebesgue.Square

/-!
# Forking a program at a stopping rule: the integral bounds

A fork of a program at a stopping rule runs the program to the stopping point and then runs what
is left twice (`PFunctor.FreeM.forkUntil`). This file bounds the integral of a postcondition on
the program by integrals over its forks, for answer measures `ν` of total mass at most one.

Every fork has one shape: the two runs share a program, and each completes it with a program of
the same value. The square of the integral is then at most the integral over the shared program
of the product of the two completions (`sq_wpFold_lintegral_le_completions`). The fork at a
stopping rule shares the run up to the stopping point, so for every rule the square of the
integral is at most the integral over the fork of the product of the postcondition at the two
outputs (`sq_wpFold_lintegral_le_forkUntil`).

Over discrete answers the two runs can be asked to take different answers where they part
(`Path.Forked.Diverges`). Then the square of the integral is at most the integral over the
diverging forks plus `c` times the integral, where `c` bounds the mass of one answer at the
stopping points (`sq_wpFold_lintegral_le_forkUntil_diverges_add`). The hypothesis `hreach` says
that the postcondition vanishes on the runs that end before the rule holds. A run that ends
there leaves nothing to run twice, so its fork never diverges.

`forking_bound` sums the bound over a finite family of rules, for the fork whose rule is chosen
from the output of the first run (`PFunctor.FreeM.forkBy`).

## Main statements

* `PFunctor.FreeM.sq_wpFold_lintegral_le`: the square of an integral is at most the integral of
  the square.
* `PFunctor.FreeM.sq_wpFold_lintegral_le_completions`: two completions of a shared program.
* `PFunctor.FreeM.sq_wpFold_lintegral_le_forkUntil`: two runs from one stopping point.
* `PFunctor.FreeM.sq_wpFold_lintegral_le_forkUntil_diverges_add`: two runs with different
  answers at the stopping point.
* `PFunctor.FreeM.wpFold_lintegral_forkBy_eq_forkUntil`: the fork at a rule chosen from the
  output, restricted to one rule, is the fork at that rule.
* `PFunctor.FreeM.forking_bound`: the sum over the rules.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v w

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} [∀ a, MeasurableSpace (P.B a)]
  (ν : (a : P.A) → Measure (P.B a))

/-! ## Squares and products of integrals -/

/-- Scaling on the left passes into the integral, for all answer measures. Over discrete answers
`wpFold_lintegral_const_mul` gives equality. -/
theorem mul_wpFold_lintegral_le (c : ℝ≥0∞) (x : FreeM P α) (f : α → ℝ≥0∞) :
    c * wpFold (OpSpec.lintegral ν) x f ≤ wpFold (OpSpec.lintegral ν) x fun y => c * f y := by
  induction x with
  | pure y => exact le_rfl
  | lift_bind a next ih =>
    exact (lintegral_const_mul_le c _).trans (lintegral_mono ih)

/-- Scaling on the right passes into the integral, for all answer measures. -/
theorem wpFold_lintegral_mul_le (c : ℝ≥0∞) (x : FreeM P α) (f : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x f * c ≤ wpFold (OpSpec.lintegral ν) x fun y => f y * c := by
  simpa only [mul_comm] using mul_wpFold_lintegral_le ν c x f

/-- The product of the integrals of two programs is at most the integral over a run of each of
the product, for all answer measures. -/
theorem wpFold_lintegral_mul_wpFold_lintegral_le {β : Type*} (x : FreeM P α) (y : FreeM P β)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x f * wpFold (OpSpec.lintegral ν) y g ≤
      wpFold (OpSpec.lintegral ν) x fun y₁ =>
        wpFold (OpSpec.lintegral ν) y fun y₂ => f y₁ * g y₂ :=
  (wpFold_lintegral_mul_le ν _ x f).trans
    (wpFold_mono (OpSpec.lintegral_mono ν) x fun y₁ => mul_wpFold_lintegral_le ν (f y₁) y g)

/-- Under answer measures of total mass at most one, the square of an integral is at most the
integral of the square. -/
theorem sq_wpFold_lintegral_le [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α)
    (f : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) x f ^ 2 ≤ wpFold (OpSpec.lintegral ν) x fun y => f y ^ 2 := by
  exact wpFold_rel (fun u v : ℝ≥0∞ => u ^ 2 ≤ v)
    (fun a k _ hk => (sq_lintegral_le_lintegral_sq (ν a) k).trans
      (lintegral_mono hk)) x (fun _ => le_rfl)

/-- Under answer measures of total mass at most one, a postcondition at most one has an integral
at most one. -/
theorem wpFold_lintegral_le_one [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α)
    {f : α → ℝ≥0∞} (hf : ∀ y, f y ≤ 1) : wpFold (OpSpec.lintegral ν) x f ≤ 1 :=
  (wpFold_mono (OpSpec.lintegral_mono ν) x hf).trans (wpFold_lintegral_const_le ν x 1)

/-! ## Two completions of a shared program -/

/-- **Two completions of a shared program.** Under answer measures of total mass at most one,
suppose that after each output `t` of `shared`, the programs `first t` and `second t` have the
same value `V t`; their outputs may depend on `t`. Then the square of the integral of `V` over
`shared` is at most the integral over `shared` of the product of the two completions. A fork
chooses what its two runs share and how each completes it; the forks of this library are
instances. -/
theorem sq_wpFold_lintegral_le_completions [∀ a, IsSubprobabilityMeasure (ν a)]
    {γ : Type*} {β₁ β₂ : γ → Type*} (shared : FreeM P γ) (first : (t : γ) → FreeM P (β₁ t))
    (second : (t : γ) → FreeM P (β₂ t)) (g₁ : (t : γ) → β₁ t → ℝ≥0∞)
    (g₂ : (t : γ) → β₂ t → ℝ≥0∞) (V : γ → ℝ≥0∞)
    (hfirst : ∀ t, wpFold (OpSpec.lintegral ν) (first t) (g₁ t) = V t)
    (hsecond : ∀ t, wpFold (OpSpec.lintegral ν) (second t) (g₂ t) = V t) :
    wpFold (OpSpec.lintegral ν) shared V ^ 2 ≤
      wpFold (OpSpec.lintegral ν) shared fun t =>
        wpFold (OpSpec.lintegral ν) (first t) fun y₁ =>
          wpFold (OpSpec.lintegral ν) (second t) fun y₂ => g₁ t y₁ * g₂ t y₂ :=
  (sq_wpFold_lintegral_le ν shared V).trans
    (wpFold_mono (OpSpec.lintegral_mono ν) shared fun t => by
      rw [sq]
      nth_rewrite 1 [← hfirst t]
      rw [← hsecond t]
      exact wpFold_lintegral_mul_wpFold_lintegral_le ν _ _ _ _)

/-! ## Two runs from one stopping point -/

/-- **Two runs from one stopping point.** Under answer measures of total mass at most one, and
for every stopping rule, the square of the integral of `S` is at most the integral over the fork
of the product of `S` at the two outputs. -/
theorem sq_wpFold_lintegral_le_forkUntil [∀ a, IsSubprobabilityMeasure (ν a)]
    (program : FreeM P α) (stop : Cursor program → Bool) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) program S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil program stop) fun forked =>
        S (output program forked.fst) * S (output program forked.snd) := by
  have hrun : ∀ cursor : Cursor program,
      wpFold (OpSpec.lintegral ν) (withPath cursor.residual)
          (fun rest => S (output program (cursor.plug rest))) =
        wpFold (OpSpec.lintegral ν) cursor.residual S := fun cursor => by
    simp only [Cursor.output_plug, wpFold_withPath_output]
  rw [wpFold_forkUntil, ← wpFold_takeUntil_residual (OpSpec.lintegral ν) program stop S]
  let run (cursor : Cursor program) (rest : Path cursor.residual) :=
    S (output program (cursor.plug rest))
  exact sq_wpFold_lintegral_le_completions ν (takeUntil program stop)
    (fun cursor => withPath cursor.residual) (fun cursor => withPath cursor.residual) run run
    (fun cursor => wpFold (OpSpec.lintegral ν) cursor.residual S) hrun hrun

/-! ## A rule chosen from the output -/

/-- The fork at a rule chosen from the output, restricted to the rule `i`, is the fork at the
rule `i` restricted to the first outputs that choose `i`. -/
theorem wpFold_lintegral_forkBy_eq_forkUntil {ι : Type w} [DecidableEq ι] (program : FreeM P α)
    (choose : α → Option ι) (stop : ι → Cursor program → Bool) (i : ι)
    (weight : Path.Forked program → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (forkBy program choose stop)
        (fun result => result.elim 0 fun r => if r.1 = i then weight r.2 else 0) =
      wpFold (OpSpec.lintegral ν) (forkUntil program (stop i)) fun forked =>
        if choose (output program forked.fst) = some i then weight forked else 0 := by
  rw [wpFold_forkBy, ← withPath_bind_rerun_cut, wpFold_bind']
  refine congrArg _ (funext fun path => ?_)
  have hfst : ∀ second : Path (Path.cut program (stop i) path).1.residual,
      output program (Path.Forked.fst (⟨(Path.cut program (stop i) path).1,
        (Path.cut program (stop i) path).2, second⟩ : Path.Forked program)) =
        output program path :=
    fun _ => congrArg (output program) (Path.toPath_cut program (stop i) path)
  rw [wpFold_rerun]
  simp only [hfst]
  cases choose (output program path) with
  | none => simp
  | some j =>
    by_cases hj : j = i
    · subst hj
      simp [wpFold_rerun]
    · simp [hj]

/-! ## Two runs with different answers at the stopping point -/

section Diverges

/-- When `S` vanishes on the runs that end before the rule holds, its integral is the integral
to the stopping point of the integral of what is left after a request, which is zero at a leaf
(`PFunctor.FreeM.stepThen`). -/
theorem wpFold_lintegral_eq_wpFold_takeUntil_stepThen (program : FreeM P α)
    (stop : Cursor program → Bool) (S : α → ℝ≥0∞)
    (hreach : ∀ path, S (output program path) ≠ 0 →
      head? (Path.cut program stop path).1.residual ≠ none) :
    wpFold (OpSpec.lintegral ν) program S =
      wpFold (OpSpec.lintegral ν) (takeUntil program stop) fun cursor =>
        stepThen (OpSpec.lintegral ν) (OpSpec.lintegral ν) S cursor.residual := by
  classical
  let F : Path.Pointed program → ℝ≥0∞ := fun pointed =>
    if head? pointed.1.residual = none then 0 else S (output program pointed.toPath)
  have hF : ∀ path, S (output program path) = F (Path.cut program stop path) := by
    intro path
    simp only [F, Path.toPath_cut]
    split_ifs with h
    · by_contra hne
      exact hreach path hne h
    · rfl
  calc wpFold (OpSpec.lintegral ν) program S
      = wpFold (OpSpec.lintegral ν) (withPath program) fun path => S (output program path) :=
        (wpFold_withPath_output _ program S).symm
    _ = wpFold (OpSpec.lintegral ν) (withPath program) fun path =>
          F (Path.cut program stop path) := congrArg _ (funext hF)
    _ = wpFold (OpSpec.lintegral ν) (takeUntil program stop) fun cursor =>
          wpFold (OpSpec.lintegral ν) (withPath cursor.residual) fun rest => F ⟨cursor, rest⟩ :=
        wpFold_withPath_cut _ program stop F
    _ = _ := congrArg _ (funext fun cursor => ?_)
  obtain ⟨residual, spine⟩ := cursor
  match residual, spine with
  | .pure x, spine => simp [F]
  | .liftBind a next, spine =>
    have hout : ∀ rest : Path (FreeM.liftBind a next),
        F ⟨⟨FreeM.liftBind a next, spine⟩, rest⟩ = S (output (FreeM.liftBind a next) rest) :=
      fun rest => (ite_eq_right (Option.some_ne_none a)).trans
        (congrArg S (Cursor.output_plug ⟨FreeM.liftBind a next, spine⟩ rest))
    simp only [hout]
    exact wpFold_withPath_output _ _ S

variable [∀ a, DiscreteMeasurableSpace (P.B a)]

/-- Restrict the two completions at a request to a relation on their first answers. -/
private theorem wpFold_pair_restrict {program : FreeM P α} (S : α → ℝ≥0∞) (a : P.A)
    (next : P.B a → FreeM P α) (spine : Cursor.Spine program (FreeM.liftBind a next))
    (T : Set (Path.Forked program)) (U : P.B a → Set (P.B a))
    (hTU : ∀ (b₁ : P.B a) (q₁ : Path (next b₁)) (b₂ : P.B a) (q₂ : Path (next b₂)),
      (⟨⟨FreeM.liftBind a next, spine⟩, ⟨b₁, q₁⟩, ⟨b₂, q₂⟩⟩ : Path.Forked program) ∈ T ↔
        b₂ ∈ U b₁) :
    (wpFold (OpSpec.lintegral ν) (withPath (FreeM.liftBind a next)) fun first =>
      wpFold (OpSpec.lintegral ν) (withPath (FreeM.liftBind a next)) fun second =>
        Set.indicator T
          (fun forked => S (output program forked.fst) * S (output program forked.snd))
          ⟨⟨FreeM.liftBind a next, spine⟩, first, second⟩) =
      ∫⁻ b₁, ∫⁻ b₂ in U b₁, wpFold (OpSpec.lintegral ν) (next b₁) S *
        wpFold (OpSpec.lintegral ν) (next b₂) S ∂ν a ∂ν a := by
  classical
  have hw : ∀ (b₁ : P.B a) (q₁ : Path (next b₁)) (b₂ : P.B a) (q₂ : Path (next b₂)),
      Set.indicator T
          (fun forked => S (output program forked.fst) * S (output program forked.snd))
          ⟨⟨FreeM.liftBind a next, spine⟩, ⟨b₁, q₁⟩, ⟨b₂, q₂⟩⟩ =
        if b₂ ∈ U b₁ then S (output (next b₁) q₁) * S (output (next b₂) q₂) else 0 := by
    intro b₁ q₁ b₂ q₂
    have hfst : output program (Path.Forked.fst
        (⟨⟨FreeM.liftBind a next, spine⟩, ⟨b₁, q₁⟩, ⟨b₂, q₂⟩⟩ : Path.Forked program)) =
        output (next b₁) q₁ :=
      Cursor.output_plug ⟨FreeM.liftBind a next, spine⟩ (⟨b₁, q₁⟩ : Path (FreeM.liftBind a next))
    have hsnd : output program (Path.Forked.snd
        (⟨⟨FreeM.liftBind a next, spine⟩, ⟨b₁, q₁⟩, ⟨b₂, q₂⟩⟩ : Path.Forked program)) =
        output (next b₂) q₂ :=
      Cursor.output_plug ⟨FreeM.liftBind a next, spine⟩ (⟨b₂, q₂⟩ : Path (FreeM.liftBind a next))
    by_cases h : b₂ ∈ U b₁
    · rw [ite_eq_left h, Set.indicator_of_mem ((hTU _ _ _ _).2 h), hfst, hsnd]
    · rw [ite_eq_right h, Set.indicator_of_notMem (mt (hTU _ _ _ _).1 h)]
  have hin : ∀ (b₁ b₂ : P.B a) (s₁ : ℝ≥0∞),
      wpFold (OpSpec.lintegral ν) (withPath (next b₂))
          (fun q₂ => if b₂ ∈ U b₁ then s₁ * S (output (next b₂) q₂) else 0) =
        Set.indicator (U b₁) (fun b => s₁ * wpFold (OpSpec.lintegral ν) (next b) S) b₂ := by
    intro b₁ b₂ s₁
    by_cases h : b₂ ∈ U b₁
    · simp only [ite_eq_left h]
      rw [Set.indicator_of_mem h, wpFold_lintegral_const_mul, wpFold_withPath_output]
    · simp only [ite_eq_right h]
      rw [Set.indicator_of_notMem h, wpFold_lintegral_zero]
  rw [withPath_liftBind]
  simp only [wpFold_liftBind, wpFold_map', OpSpec.lintegral_apply, hw, hin]
  refine lintegral_congr fun b₁ => ?_
  have hinner : ∀ s₁ : ℝ≥0∞,
      ∫⁻ b₂, Set.indicator (U b₁)
          (fun b => s₁ * wpFold (OpSpec.lintegral ν) (next b) S) b₂ ∂ν a =
        s₁ * ∫⁻ b₂ in U b₁, wpFold (OpSpec.lintegral ν) (next b₂) S ∂ν a := fun s₁ => by
    rw [lintegral_indicator (show MeasurableSet (U b₁) from .of_discrete),
      lintegral_const_mul _ Measurable.of_discrete]
  simp only [hinner]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  simp only [mul_comm (S _)]
  rw [wpFold_lintegral_const_mul, wpFold_withPath_output, mul_comm]

/-- Weighted mass of two successful completions taking the same first answer at
the chosen request. Runs ending before a request contribute zero. -/
@[expose] noncomputable def replyAgreement (program : FreeM P α) (stop : Cursor program → Bool)
    (S : α → ℝ≥0∞) : ℝ≥0∞ :=
  wpFold (OpSpec.lintegral ν) (takeUntil program stop) fun cursor =>
    stepThen (P := P) (fun a g => ∫⁻ b, ν a {b} * g b ^ 2 ∂ν a)
      (OpSpec.lintegral ν) S cursor.residual

/-- The agreement term counts exactly the forks with a request and two equal answers.
A pair at a leaf has no answer and is excluded. -/
theorem replyAgreement_eq_wpFold_forkUntil
    (program : FreeM P α) (stop : Cursor program → Bool) (S : α → ℝ≥0∞) :
    replyAgreement ν program stop S =
      wpFold (OpSpec.lintegral ν) (forkUntil program stop)
        (Set.indicator {r | head? r.1.residual ≠ none ∧ ¬r.Diverges}
          fun r => S (output program r.fst) * S (output program r.snd)) := by
  rw [wpFold_forkUntil, replyAgreement]
  refine congrArg _ (funext fun ⟨residual, spine⟩ => ?_)
  match residual, spine with
  | .pure x, spine => simp [stepThen, Set.indicator]
  | .liftBind a next, spine =>
    rw [wpFold_pair_restrict ν S a next spine _ (fun b => {b})
      (fun b₁ _ b₂ _ => show some a ≠ none ∧ ¬b₁ ≠ b₂ ↔ b₂ = b₁ by simp [eq_comm])]
    refine lintegral_congr fun b => ?_
    rw [lintegral_singleton, sq, mul_comm]

/-- Integrate the product of continuation values at two different replies to
the stopped request. A terminal cursor contributes zero. -/
@[expose] noncomputable def replyDivergence (program : FreeM P α) (stop : Cursor program → Bool)
    (S : α → ℝ≥0∞) : ℝ≥0∞ :=
  wpFold (OpSpec.lintegral ν) (takeUntil program stop) fun cursor =>
    stepThen (P := P) (fun a g => ∫⁻ b, ∫⁻ d in {b}ᶜ, g b * g d ∂ν a ∂ν a)
      (OpSpec.lintegral ν) S cursor.residual

/-- A fold at the stopped request computes exactly the contribution of divergent forks. -/
theorem replyDivergence_eq_wpFold_forkUntil
    (program : FreeM P α) (stop : Cursor program → Bool) (S : α → ℝ≥0∞) :
    replyDivergence ν program stop S =
      wpFold (OpSpec.lintegral ν) (forkUntil program stop)
        (Set.indicator {r | r.Diverges}
          fun r => S (output program r.fst) * S (output program r.snd)) := by
  rw [wpFold_forkUntil, replyDivergence]
  refine congrArg _ (funext fun ⟨residual, spine⟩ => ?_)
  match residual, spine with
  | .pure x, spine => simp [stepThen, Set.indicator, Path.Forked.Diverges]
  | .liftBind a next, spine =>
    rw [wpFold_pair_restrict ν S a next spine _ (fun b => {b}ᶜ)
      (fun b₁ _ b₂ _ => show b₁ ≠ b₂ ↔ b₂ ≠ b₁ from ne_comm)]
    rfl

/-- The second moment at a shared stopping prefix splits exactly into divergent
and equal-answer contributions. -/
theorem wpFold_takeUntil_sq_eq_forkUntil_add_agreement
    (program : FreeM P α) (stop : Cursor program → Bool) (S : α → ℝ≥0∞) :
    (wpFold (OpSpec.lintegral ν) (takeUntil program stop) fun cursor =>
      stepThen (OpSpec.lintegral ν) (OpSpec.lintegral ν) S cursor.residual ^ 2) =
      wpFold (OpSpec.lintegral ν) (forkUntil program stop)
          (Set.indicator {forked | forked.Diverges} fun forked =>
            S (output program forked.fst) * S (output program forked.snd)) +
        replyAgreement ν program stop S := by
  rw [← replyDivergence_eq_wpFold_forkUntil, replyDivergence, replyAgreement,
    ← wpFold_lintegral_add]
  refine congrArg _ (funext fun ⟨residual, spine⟩ => ?_)
  match residual, spine with
  | .pure x, spine => simp [stepThen]
  | .liftBind a next, spine =>
    exact sq_wpFold_lintegral_liftBind_eq ν a next S

/-- The fork inequality with the actual equal-answer mass, without an atom bound. -/
theorem sq_wpFold_lintegral_le_forkUntil_add_agreement [∀ a, IsSubprobabilityMeasure (ν a)]
    (program : FreeM P α) (stop : Cursor program → Bool) {S : α → ℝ≥0∞}
    (hreach : ∀ path, S (output program path) ≠ 0 →
      head? (Path.cut program stop path).1.residual ≠ none) :
    wpFold (OpSpec.lintegral ν) program S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil program stop)
          (Set.indicator {forked | forked.Diverges} fun forked =>
            S (output program forked.fst) * S (output program forked.snd)) +
        replyAgreement ν program stop S := by
  rw [wpFold_lintegral_eq_wpFold_takeUntil_stepThen ν program stop S hreach]
  exact (sq_wpFold_lintegral_le ν _ _).trans_eq
    (wpFold_takeUntil_sq_eq_forkUntil_add_agreement ν program stop S)

/-- An atom bound controls the equal-answer contribution for bounded payoffs. -/
theorem replyAgreement_le [∀ a, IsSubprobabilityMeasure (ν a)]
    (program : FreeM P α) (stop : Cursor program → Bool) {S : α → ℝ≥0∞} (hS : ∀ x, S x ≤ 1)
    {c : ℝ≥0∞}
    (hc : ∀ cursor : Cursor program, stop cursor = true →
      ∀ a ∈ head? cursor.residual, ∀ b, ν a {b} ≤ c) :
    replyAgreement ν program stop S ≤ c * wpFold (OpSpec.lintegral ν) program S := by
  rw [replyAgreement, ← wpFold_takeUntil_residual _ program stop S,
    ← wpFold_lintegral_const_mul]
  refine wpFold_takeUntil_mono (OpSpec.lintegral_mono ν) program stop _ _ fun cursor hcur => ?_
  obtain ⟨residual, spine⟩ := cursor
  match residual, spine, hcur with
  | .pure x, spine, _ => exact bot_le
  | .liftBind a next, spine, hcur =>
    have hstop : stop ⟨FreeM.liftBind a next, spine⟩ = true :=
      hcur.resolve_right (Option.some_ne_none a)
    rw [wpFold_liftBind, OpSpec.lintegral_apply, ← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_mono fun b => mul_le_mul' (hc _ hstop a rfl b) ?_
    rw [sq]
    exact mul_le_of_le_one_left' (wpFold_lintegral_le_one ν (next b) hS)

/-- **Two runs with different answers at the stopping point.** The answer measures are discrete
with total mass at most one, `S` takes values at most one, and `c` bounds the mass of each answer
to a request at which the rule stops. Suppose `S` vanishes on the runs that end before the rule
holds. Then the square of the integral of `S` is at most the sum of two terms. The first is the
integral of the product of `S` at the two outputs, over the forks whose two runs take different
answers at the stopping point. The second is `c` times the integral of `S`. -/
theorem sq_wpFold_lintegral_le_forkUntil_diverges_add [∀ a, IsSubprobabilityMeasure (ν a)]
    (program : FreeM P α) (stop : Cursor program → Bool) {S : α → ℝ≥0∞} (hS : ∀ x, S x ≤ 1)
    {c : ℝ≥0∞}
    (hc : ∀ cursor : Cursor program, stop cursor = true →
      ∀ a ∈ head? cursor.residual, ∀ b, ν a {b} ≤ c)
    (hreach : ∀ path, S (output program path) ≠ 0 →
      head? (Path.cut program stop path).1.residual ≠ none) :
    wpFold (OpSpec.lintegral ν) program S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil program stop)
          (Set.indicator {forked | forked.Diverges} fun forked =>
            S (output program forked.fst) * S (output program forked.snd)) +
        c * wpFold (OpSpec.lintegral ν) program S := by
  exact (sq_wpFold_lintegral_le_forkUntil_add_agreement ν program stop hreach).trans
    (add_le_add le_rfl (replyAgreement_le ν program stop hS hc))

/-- The mass of divergent pairs selecting the same index is the sum of the
divergent contributions at each stop. No reach or normalization hypothesis is needed. -/
theorem wpFold_lintegral_forkBy_diverges {ι : Type w} [Fintype ι] [DecidableEq ι]
    (x : FreeM P α) (choose : α → Option ι) (stop : ι → Cursor x → Bool) :
    wpFold (OpSpec.lintegral ν)
      (forkBy x choose stop)
      (fun result => result.elim 0 fun r =>
        Set.indicator {f : Path.Forked x |
          f.Diverges ∧ choose (output x f.snd) = some r.1} 1 r.2) =
    ∑ i, replyDivergence ν x (stop i)
      (fun y => if choose y = some i then 1 else 0) := by
  classical
  let G : ι → Option (ι × Path.Forked x) → ℝ≥0∞ := fun i result =>
    result.elim 0 fun r => if r.1 = i then
      Set.indicator {f : Path.Forked x |
        f.Diverges ∧ choose (output x f.snd) = some i} 1 r.2 else 0
  let p := forkBy x choose stop
  refine Eq.trans (b := wpFold (OpSpec.lintegral ν) p (fun r => ∑ i, G i r)) ?_ ?_
  · refine congrArg _ (funext fun r => ?_)
    cases r <;> simp [G, Finset.sum_ite_eq]
  rw [wpFold_lintegral_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [p, G]
  rw [wpFold_lintegral_forkBy_eq_forkUntil, replyDivergence_eq_wpFold_forkUntil]
  refine congrArg _ (funext fun r => ?_)
  by_cases h1 : choose (output x r.fst) = some i <;>
    by_cases h2 : choose (output x r.snd) = some i <;>
    by_cases h3 : r.Diverges <;> simp [h1, h2, h3]

/-- Sum the actual agreement losses for an output-selected family of stopping rules. -/
theorem forking_bound_with_agreement {ι : Type w} [Fintype ι] [DecidableEq ι]
    [∀ a, IsSubprobabilityMeasure (ν a)] (program : FreeM P α) (choose : α → Option ι)
    (stop : ι → Cursor program → Bool)
    (hreach : ∀ i path, choose (output program path) = some i →
      head? (Path.cut program (stop i) path).1.residual ≠ none) :
    ∑ i, wpFold (OpSpec.lintegral ν) program (fun x => if choose x = some i then 1 else 0) ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkBy program choose stop)
          (fun result => result.elim 0 fun r =>
            Set.indicator {forked : Path.Forked program |
              forked.Diverges ∧ choose (output program forked.snd) = some r.1} 1 r.2) +
        ∑ i, replyAgreement ν program (stop i)
          (fun x => if choose x = some i then 1 else 0) := by
  rw [wpFold_lintegral_forkBy_diverges, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [replyDivergence_eq_wpFold_forkUntil]
  exact sq_wpFold_lintegral_le_forkUntil_add_agreement ν program (stop i)
    (S := fun x => if choose x = some i then 1 else 0)
    fun path hne => hreach i path (by
      by_contra h
      exact hne (ite_eq_right h))

/-- **The forking bound.** `forkBy` runs a program once, chooses a rule `stop i` from its output
by `choose`, and runs what is left after the stopping point of that rule once more. The answer
measures are discrete with total mass at most one, and `c` bounds the mass of each answer to a
request at which a rule stops. Every run whose output chooses `i` reaches a request at which
`stop i` holds. Write `acc i` for the integral of the indicator of the outputs that choose `i`.
Then `∑ i, acc i ^ 2` is at most the sum of two terms. The first is the integral of the indicator
of the forks whose two runs take different answers at the stopping point and whose second output
chooses the same rule. The second is `c * ∑ i, acc i`. -/
theorem forking_bound {ι : Type w} [Fintype ι] [DecidableEq ι]
    [∀ a, IsSubprobabilityMeasure (ν a)] (program : FreeM P α) (choose : α → Option ι)
    (stop : ι → Cursor program → Bool) {c : ℝ≥0∞}
    (hc : ∀ i (cursor : Cursor program), stop i cursor = true →
      ∀ a ∈ head? cursor.residual, ∀ b, ν a {b} ≤ c)
    (hreach : ∀ i path, choose (output program path) = some i →
      head? (Path.cut program (stop i) path).1.residual ≠ none) :
    ∑ i, wpFold (OpSpec.lintegral ν) program (fun x => if choose x = some i then 1 else 0) ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkBy program choose stop)
          (fun result => result.elim 0 fun r =>
            Set.indicator {forked : Path.Forked program |
              forked.Diverges ∧ choose (output program forked.snd) = some r.1} 1 r.2) +
        c * ∑ i, wpFold (OpSpec.lintegral ν) program
          (fun x => if choose x = some i then 1 else 0) := by
  refine (forking_bound_with_agreement ν program choose stop hreach).trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    replyAgreement_le ν program (stop i) (fun x => by split <;> simp) (hc i)

/-- The product form of the stopping bound. The selector mass is the sum of its
disjoint fibres. No uniformity of the replies is required. -/
theorem forking_bound_mul {ι : Type w} [Fintype ι] [DecidableEq ι]
    [∀ a, IsSubprobabilityMeasure (ν a)] (program : FreeM P α) (choose : α → Option ι)
    (stop : ι → Cursor program → Bool) {c : ℝ≥0∞}
    (hc : ∀ i (cursor : Cursor program), stop i cursor = true →
      ∀ a ∈ head? cursor.residual, ∀ b, ν a {b} ≤ c)
    (hreach : ∀ i path, choose (output program path) = some i →
      head? (Path.cut program (stop i) path).1.residual ≠ none) :
    let acc := ∑ i, wpFold (OpSpec.lintegral ν) program
      (fun x => if choose x = some i then 1 else 0)
    acc * (acc / Fintype.card ι - c) ≤
      wpFold (OpSpec.lintegral ν) (forkBy program choose stop)
          (fun result => result.elim 0 fun r =>
            Set.indicator {forked : Path.Forked program |
              forked.Diverges ∧ choose (output program forked.snd) = some r.1} 1 r.2) := by
  let f := fun i => wpFold (OpSpec.lintegral ν) program
    (fun x => if choose x = some i then 1 else 0)
  have hf : ∑ i, f i ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (wpFold_lintegral_le_one ν program (fun x => by split <;> simp))
  have h := ENNReal.sq_sum_div_card_le Finset.univ f
  rw [Finset.card_univ] at h
  dsimp only
  rw [ENNReal.mul_sub (fun _ _ => hf), ← mul_div_assoc, ← sq, tsub_le_iff_right, mul_comm _ c]
  exact h.trans (forking_bound ν program choose stop hc hreach)

end Diverges

end PFunctor.FreeM

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import PolyFun.PFunctor.Free.Measure.Fork
public import ToCslib.MeasureTheory.Integral.Lebesgue.Pow

/-!
# Forks with `k` completions

A fork with `k` branches runs a program to a stopping point and then runs what is left `k` times
(`PFunctor.FreeM.forksUntil`). Under answer measures of total mass at most one, the `k`-th power
of the integral of `S` is at most the integral over the fork of the product of `S` at the `k`
outputs (`pow_wpFold_lintegral_le_forksUntil`). The fork with two branches is
`PFunctor.FreeM.forkUntil` (`wpFold_forksUntil_two`), and
`PFunctor.FreeM.sq_wpFold_lintegral_le_forkUntil` is this bound at `k = 2`.

As for two branches, every such fork has one shape: `k` completions of a shared program that all
have the same value (`pow_wpFold_lintegral_le_completions`). The step from one to `k` is the
power-mean inequality for one answer measure (`MeasureTheory.pow_lintegral_le_lintegral_pow`),
which, like the square, needs no measurability.

When the branches must take pairwise different answers at the stopping point, each fork in which
two branches take the same answer is charged to that pair. With `c` bounding the mass of each
answer there, the correction is `c` times the integral of `S` for each of the `k.choose 2` pairs
(`pow_wpFold_lintegral_le_forksUntil_diverges_add`). At `k = 2` this is
`PFunctor.FreeM.sq_wpFold_lintegral_le_forkUntil_diverges_add`.

## Main definitions

* `PFunctor.FreeM.runAll`: run `k` programs one after another.
* `PFunctor.FreeM.Path.Forks`: `k` paths of a program that share a prefix.
* `PFunctor.FreeM.Path.Forks.Diverges`: the paths of a fork take pairwise different answers
  where they part.
* `PFunctor.FreeM.forksUntil`: run to a stopping point and then `k` times what is left.

## Main statements

* `PFunctor.FreeM.prod_wpFold_lintegral_le_runAll`: the product of the integrals of `k` programs
  is at most the integral of the product over their runs one after another.
* `PFunctor.FreeM.pow_wpFold_lintegral_le_completions`: `k` completions of a shared program.
* `PFunctor.FreeM.pow_wpFold_lintegral_le_forksUntil`: `k` runs from one stopping point.
* `PFunctor.FreeM.wpFold_forksUntil_two`: two branches are the fork of `forkUntil`.
* `PFunctor.FreeM.pow_wpFold_lintegral_le_forksUntil_diverges_add`: `k` runs with pairwise
  different answers at the stopping point, with a correction for each pair.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v w

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}}

/-! ## Running programs one after another -/

/-- Run `k` programs one after another, and return their outputs. -/
@[expose] def runAll {β : Type w} : (k : ℕ) → (Fin k → FreeM P β) → FreeM P (Fin k → β)
  | 0, _ => FreeM.pure Fin.elim0
  | k + 1, runs => (runs 0).bind fun b =>
    FreeM.map (Fin.cons (α := fun _ => β) b) (runAll k fun i => runs i.succ)

section Fold

variable {l : Type*} (Φ : OpSpec P l)

theorem wpFold_runAll_zero {β : Type w} (runs : Fin 0 → FreeM P β) (post : (Fin 0 → β) → l) :
    wpFold Φ (runAll 0 runs) post = post Fin.elim0 :=
  rfl

theorem wpFold_runAll_succ {β : Type w} (k : ℕ) (runs : Fin (k + 1) → FreeM P β)
    (post : (Fin (k + 1) → β) → l) :
    wpFold Φ (runAll (k + 1) runs) post =
      wpFold Φ (runs 0) fun b => wpFold Φ (runAll k fun i => runs i.succ) fun f =>
        post (Fin.cons (α := fun _ => β) b f) := by
  rw [runAll, wpFold_bind']
  exact congrArg (wpFold Φ _) (funext fun b => wpFold_map' Φ _ _ post)

end Fold

/-! ## Forks with `k` branches -/

namespace Path

/-- `k` paths of a program that share a prefix: a cursor and `k` paths of what is left after it. -/
abbrev Forks (k : ℕ) {α : Type v} (program : FreeM P α) : Type (max uA uB v) :=
  Σ cursor : Cursor program, Fin k → Path cursor.residual

/-- The `i`-th of the paths. -/
@[expose] def Forks.branch {k : ℕ} {α : Type v} {program : FreeM P α} (forks : Forks k program)
    (i : Fin k) : Path program :=
  forks.1.plug (forks.2 i)

theorem HeadNe.symm {α : Type v} :
    {program : FreeM P α} → {first second : Path program} →
      HeadNe program first second → HeadNe program second first
  | .pure _, _, _, h => h
  | .liftBind _ _, ⟨_, _⟩, ⟨_, _⟩, h => Ne.symm h

/-- The paths of a fork take pairwise different answers where they part. -/
@[expose] def Forks.Diverges {k : ℕ} {α : Type v} {program : FreeM P α}
    (forks : Forks k program) : Prop :=
  Pairwise fun i j => HeadNe forks.1.residual (forks.2 i) (forks.2 j)

end Path

variable {α : Type v}

/-- Run a program to the stopping point, then run what is left `k` times, each run with its own
answers. -/
@[expose] def forksUntil (program : FreeM P α) (stop : Cursor program → Bool) (k : ℕ) :
    FreeM P (Path.Forks k program) :=
  (takeUntil program stop).bind fun cursor =>
    FreeM.map (fun paths => (⟨cursor, paths⟩ : Path.Forks k program))
      (runAll k fun _ => withPath cursor.residual)

theorem wpFold_forksUntil {l : Type*} (Φ : OpSpec P l) (program : FreeM P α)
    (stop : Cursor program → Bool) (k : ℕ) (post : Path.Forks k program → l) :
    wpFold Φ (forksUntil program stop k) post =
      wpFold Φ (takeUntil program stop) fun cursor =>
        wpFold Φ (runAll k fun _ => withPath cursor.residual) fun paths =>
          post ⟨cursor, paths⟩ := by
  rw [forksUntil, wpFold_bind']
  exact congrArg (wpFold Φ _) (funext fun cursor => wpFold_map' Φ _ _ post)

/-- Two branches are the fork of `forkUntil`. -/
theorem wpFold_forksUntil_two {l : Type*} (Φ : OpSpec P l) (program : FreeM P α)
    (stop : Cursor program → Bool) (post : Path.Forked program → l) :
    wpFold Φ (forksUntil program stop 2)
        (fun forks => post ⟨forks.1, forks.2 0, forks.2 1⟩) =
      wpFold Φ (forkUntil program stop) post := by
  rw [wpFold_forksUntil, wpFold_forkUntil]
  exact congrArg (wpFold Φ _) (funext fun cursor => by
    rw [wpFold_runAll_succ]
    exact congrArg (wpFold Φ _) (funext fun first => by
      rw [wpFold_runAll_succ]
      exact congrArg (wpFold Φ _) (funext fun second => rfl)))

/-! ## The bounds -/

section Measure

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))

/-- Under answer measures of total mass at most one, a power of an integral is at most the
integral of the power. -/
theorem pow_wpFold_lintegral_le [∀ a, IsSubprobabilityMeasure (ν a)] (x : FreeM P α)
    (f : α → ℝ≥0∞) (n : ℕ) :
    wpFold (OpSpec.lintegral ν) x f ^ (n + 1) ≤
      wpFold (OpSpec.lintegral ν) x fun y => f y ^ (n + 1) := by
  exact wpFold_rel (fun u v : ℝ≥0∞ => u ^ (n + 1) ≤ v)
    (fun a k _ hk => (pow_lintegral_le_lintegral_pow (ν a) k n).trans
      (lintegral_mono hk)) x (fun _ => le_rfl)

/-- The product of the integrals of `k` programs is at most the integral of the product over
their runs one after another, for all answer measures. -/
theorem prod_wpFold_lintegral_le_runAll {β : Type w} :
    (k : ℕ) → (runs : Fin k → FreeM P β) → (g : Fin k → β → ℝ≥0∞) →
    ∏ i, wpFold (OpSpec.lintegral ν) (runs i) (g i) ≤
      wpFold (OpSpec.lintegral ν) (runAll k runs) fun f => ∏ i, g i (f i)
  | 0, _, _ => by simp [wpFold_runAll_zero]
  | k + 1, runs, g => by
    rw [Fin.prod_univ_succ, wpFold_runAll_succ]
    refine (mul_le_mul_right (prod_wpFold_lintegral_le_runAll k (fun i => runs i.succ)
      fun i => g i.succ) _).trans ?_
    refine (wpFold_lintegral_mul_wpFold_lintegral_le ν _ _ _ _).trans (le_of_eq ?_)
    refine congrArg (wpFold _ _) (funext fun b => congrArg (wpFold _ _) (funext fun f => ?_))
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **`k` completions of a shared program.** Under answer measures of total mass at most one,
suppose that after each output `t` of `shared`, the `k + 1` programs `runs t i` all have the same
value `V t`. Then the `(k + 1)`-th power of the integral of `V` over `shared` is at most the
integral over `shared` of the product of the completions, run one after another. -/
theorem pow_wpFold_lintegral_le_completions [∀ a, IsSubprobabilityMeasure (ν a)]
    {γ : Type*} {β : γ → Type w} (shared : FreeM P γ) (k : ℕ)
    (runs : (t : γ) → Fin (k + 1) → FreeM P (β t)) (g : (t : γ) → Fin (k + 1) → β t → ℝ≥0∞)
    (V : γ → ℝ≥0∞) (hruns : ∀ t i, wpFold (OpSpec.lintegral ν) (runs t i) (g t i) = V t) :
    wpFold (OpSpec.lintegral ν) shared V ^ (k + 1) ≤
      wpFold (OpSpec.lintegral ν) shared fun t =>
        wpFold (OpSpec.lintegral ν) (runAll (k + 1) (runs t)) fun f => ∏ i, g t i (f i) :=
  (pow_wpFold_lintegral_le ν shared V k).trans
    (wpFold_mono (OpSpec.lintegral_mono ν) shared fun t => by
      calc V t ^ (k + 1) = ∏ i : Fin (k + 1), wpFold (OpSpec.lintegral ν) (runs t i) (g t i) := by
            simp only [hruns, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := prod_wpFold_lintegral_le_runAll ν (k + 1) (runs t) (g t))

/-- **`k` runs from one stopping point.** Under answer measures of total mass at most one, and
for every stopping rule, the `(k + 1)`-th power of the integral of `S` is at most the integral
over the fork with `k + 1` branches of the product of `S` at their outputs. -/
theorem pow_wpFold_lintegral_le_forksUntil [∀ a, IsSubprobabilityMeasure (ν a)]
    (program : FreeM P α) (stop : Cursor program → Bool) (k : ℕ) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) program S ^ (k + 1) ≤
      wpFold (OpSpec.lintegral ν) (forksUntil program stop (k + 1)) fun forks =>
        ∏ i, S (output program (forks.branch i)) := by
  have hrun : ∀ (cursor : Cursor program) (_ : Fin (k + 1)),
      wpFold (OpSpec.lintegral ν) (withPath cursor.residual)
          (fun rest => S (output program (cursor.plug rest))) =
        wpFold (OpSpec.lintegral ν) cursor.residual S := fun cursor _ => by
    simp only [Cursor.output_plug, wpFold_withPath_output]
  rw [wpFold_forksUntil, ← wpFold_takeUntil_residual (OpSpec.lintegral ν) program stop S]
  exact pow_wpFold_lintegral_le_completions ν (takeUntil program stop) k
    (fun cursor _ => withPath cursor.residual)
    (fun cursor _ rest => S (output program (cursor.plug rest)))
    (fun cursor => wpFold (OpSpec.lintegral ν) cursor.residual S) hrun

/-- The bound for two runs from one stopping point is the bound for `k` runs at `k = 2`. -/
example [∀ a, IsSubprobabilityMeasure (ν a)] (program : FreeM P α)
    (stop : Cursor program → Bool) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) program S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil program stop) fun forked =>
        S (output program forked.fst) * S (output program forked.snd) := by
  refine (pow_wpFold_lintegral_le_forksUntil ν program stop 1 S).trans (le_of_eq ?_)
  rw [← wpFold_forksUntil_two]
  exact congrArg (wpFold _ _) (funext fun forks => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_one]
    rfl)

/-! ## Runs with pairwise different answers at the stopping point -/

section Diverges

variable [∀ a, DiscreteMeasurableSpace (P.B a)]

/-- The induction behind the collision term. `D n A` stands for the integral over `n` runs of the
product of their values, on the runs whose answers are pairwise different and outside `A`. Each
run that repeats an answer is charged to the pair it repeats, so the `n`-th power of the integral
of `f` is at most `D n A`, plus `c` times the integral of `f` for each of the `n.choose 2` pairs,
plus `n` times the integral of `f` over `A`. -/
private theorem pow_lintegral_le_add_of_avoid {β : Type*} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (μ : Measure β) [IsSubprobabilityMeasure μ] {f : β → ℝ≥0∞}
    (hf : ∀ b, f b ≤ 1) {c : ℝ≥0∞} (hc : ∀ b, μ {b} ≤ c) (D : ℕ → Set β → ℝ≥0∞)
    (hD0 : ∀ A, 1 ≤ D 0 A) (hD1 : ∀ n A, D n A ≤ 1)
    (hD : ∀ n A, D (n + 1) A = ∫⁻ b, Aᶜ.indicator (fun b => f b * D n (insert b A)) b ∂μ) :
    (n : ℕ) → (A : Set β) →
      (∫⁻ b, f b ∂μ) ^ n ≤ D n A + n.choose 2 * c * ∫⁻ b, f b ∂μ + n * ∫⁻ b in A, f b ∂μ
  | 0, A => by simpa using hD0 A
  | n + 1, A => by
    set m := ∫⁻ b, f b ∂μ with hm_def
    set e := ∫⁻ b in A, f b ∂μ with he_def
    have hm : m ≤ 1 := (lintegral_mono hf).trans (by rw [lintegral_one]; exact measure_univ_le μ)
    have he : ∀ b, ∫⁻ x in insert b A, f x ∂μ ≤ c + e := fun b => by
      rw [Set.insert_eq]
      refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
      calc ∫⁻ x in {b}, f x ∂μ ≤ ∫⁻ _ in {b}, 1 ∂μ := lintegral_mono fun x => hf x
        _ = μ {b} := by rw [setLIntegral_const, one_mul]
        _ ≤ c := hc b
    have hsplit : ∀ b, f b * D n (insert b A) ≤
        Aᶜ.indicator (fun b => f b * D n (insert b A)) b + A.indicator f b := fun b => by
      by_cases hb : b ∈ A
      · rw [Set.indicator_of_notMem (by simpa using hb), Set.indicator_of_mem hb, zero_add]
        exact mul_le_of_le_one_right' (hD1 n _)
      · rw [Set.indicator_of_mem (by simpa using hb), Set.indicator_of_notMem hb, add_zero]
    have hchoose : ((n + 1).choose 2 : ℝ≥0∞) = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    calc m ^ (n + 1) = ∫⁻ b, f b * m ^ n ∂μ := by
          rw [lintegral_mul_const _ Measurable.of_discrete, pow_succ']
      _ ≤ ∫⁻ b, f b * (D n (insert b A) + n.choose 2 * c * m +
            n * ∫⁻ x in insert b A, f x ∂μ) ∂μ :=
          lintegral_mono fun b => mul_le_mul_right
            (pow_lintegral_le_add_of_avoid μ hf hc D hD0 hD1 hD n (insert b A)) _
      _ ≤ ∫⁻ b, ((Aᶜ.indicator (fun b => f b * D n (insert b A)) b + A.indicator f b) +
            f b * (n.choose 2 * c * m + n * (c + e))) ∂μ := lintegral_mono fun b => by
          rw [add_assoc, mul_add]
          exact add_le_add (hsplit b)
            (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (he b) _)) _)
      _ = D (n + 1) A + e + m * (n.choose 2 * c * m + n * (c + e)) := by
          rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
            ← hD, lintegral_indicator MeasurableSet.of_discrete,
            lintegral_mul_const _ Measurable.of_discrete]
      _ = D (n + 1) A + e + (n.choose 2 * c * m * m + n * c * m + n * e * m) := by ring
      _ ≤ D (n + 1) A + e + (n.choose 2 * c * m + n * c * m + n * e) :=
          add_le_add le_rfl (add_le_add (add_le_add (mul_le_of_le_one_right' hm) le_rfl)
            (mul_le_of_le_one_right' hm))
      _ = D (n + 1) A + (n + 1).choose 2 * c * m + (n + 1 : ℕ) * e := by
          rw [hchoose]
          push_cast
          ring

/-- **Runs with pairwise different answers at the stopping point.** The answer measures are
discrete with total mass at most one, `S` takes values at most one, and `c` bounds the mass of
each answer to a request at which the rule stops. Suppose `S` vanishes on the runs that end before
the rule holds. Then the `(k + 1)`-th power of the integral of `S` is at most the sum of two
terms. The first is the integral of the product of `S` at the outputs, over the forks with
`k + 1` branches whose runs take pairwise different answers at the stopping point. The second is
`c` times the integral of `S` for each of the `(k + 1).choose 2` pairs of branches. -/
theorem pow_wpFold_lintegral_le_forksUntil_diverges_add [∀ a, IsSubprobabilityMeasure (ν a)]
    (program : FreeM P α) (stop : Cursor program → Bool) (k : ℕ) {S : α → ℝ≥0∞}
    (hS : ∀ x, S x ≤ 1) {c : ℝ≥0∞}
    (hc : ∀ cursor : Cursor program, stop cursor = true →
      ∀ a ∈ head? cursor.residual, ∀ b, ν a {b} ≤ c)
    (hreach : ∀ path, S (output program path) ≠ 0 →
      head? (Path.cut program stop path).1.residual ≠ none) :
    wpFold (OpSpec.lintegral ν) program S ^ (k + 1) ≤
      wpFold (OpSpec.lintegral ν) (forksUntil program stop (k + 1))
          (Set.indicator {forks : Path.Forks (k + 1) program | Path.Forks.Diverges forks}
            fun forks => ∏ i, S (output program (forks.branch i))) +
        (k + 1).choose 2 * c * wpFold (OpSpec.lintegral ν) program S := by
  rw [wpFold_lintegral_eq_wpFold_takeUntil_stepThen ν program stop S hreach, wpFold_forksUntil]
  refine (pow_wpFold_lintegral_le ν _ _ k).trans ?_
  rw [← wpFold_lintegral_const_mul, ← wpFold_lintegral_add]
  refine wpFold_takeUntil_mono (OpSpec.lintegral_mono ν) program stop _ _ fun cursor hcur => ?_
  obtain ⟨residual, spine⟩ := cursor
  match residual, spine, hcur with
  | .pure x, spine, _ => simp
  | .liftBind a next, spine, hcur =>
    have hstop : stop ⟨FreeM.liftBind a next, spine⟩ = true :=
      hcur.resolve_right (Option.some_ne_none a)
    -- `n` runs of what is left, with pairwise different answers outside `A`.
    let good : Set (P.B a) → (n : ℕ) → Set (Fin n → Path (FreeM.liftBind a next)) := fun A _ =>
      {paths | Function.Injective (fun i => (paths i).1) ∧ ∀ i, (paths i).1 ∉ A}
    let D : ℕ → Set (P.B a) → ℝ≥0∞ := fun n A =>
      wpFold (OpSpec.lintegral ν) (runAll n fun _ => withPath (FreeM.liftBind a next))
        ((good A n).indicator fun paths => ∏ i, S (output (FreeM.liftBind a next) (paths i)))
    have hD0 : ∀ A, 1 ≤ D 0 A := fun A => by
      refine le_of_eq ?_
      change 1 = (good A 0).indicator _ Fin.elim0
      rw [Set.indicator_of_mem (show Fin.elim0 ∈ good A 0 from
        ⟨Function.injective_of_subsingleton _, fun i => i.elim0⟩)]
      simp
    have hD1 : ∀ n A, D n A ≤ 1 := fun n A => wpFold_lintegral_le_one ν _ fun paths => by
      by_cases h : paths ∈ good A n
      · rw [Set.indicator_of_mem h]
        exact Finset.prod_le_one fun i _ => hS _
      · rw [Set.indicator_of_notMem h]
        exact zero_le_one
    have hwp : ∀ F : Path (FreeM.liftBind a next) → ℝ≥0∞,
        wpFold (OpSpec.lintegral ν) (withPath (FreeM.liftBind a next)) F =
          ∫⁻ b, wpFold (OpSpec.lintegral ν) (withPath (next b)) (fun q => F ⟨b, q⟩) ∂ν a :=
      fun F => by
        rw [withPath_liftBind]
        simp only [wpFold_liftBind, wpFold_map', OpSpec.lintegral_apply]
    have hpt : ∀ (n : ℕ) (A : Set (P.B a)) (b : P.B a) (q : Path (next b))
        (ps : Fin n → Path (FreeM.liftBind a next)),
        (good A (n + 1)).indicator (fun paths => ∏ i, S (output (FreeM.liftBind a next) (paths i)))
            (Fin.cons (α := fun _ => Path (FreeM.liftBind a next)) ⟨b, q⟩ ps) =
          Aᶜ.indicator (fun _ => 1) b * S (output (next b) q) *
            (good (insert b A) n).indicator
              (fun paths => ∏ i, S (output (FreeM.liftBind a next) (paths i))) ps := by
      intro n A b q ps
      by_cases hb : b ∈ A
      · rw [Set.indicator_of_notMem (by simpa using hb) (fun _ => (1 : ℝ≥0∞)), zero_mul, zero_mul]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨-, h⟩
        exact h 0 hb
      · rw [Set.indicator_of_mem (by simpa using hb) (fun _ => (1 : ℝ≥0∞)), one_mul]
        have hheads : (fun i => (Fin.cons (α := fun _ => Path (FreeM.liftBind a next))
            ⟨b, q⟩ ps i).1) = Fin.cons b (fun i => (ps i).1) := by
          funext i
          exact Fin.cases rfl (fun j => rfl) i
        have hmem : Fin.cons (α := fun _ => Path (FreeM.liftBind a next)) ⟨b, q⟩ ps ∈
            good A (n + 1) ↔ ps ∈ good (insert b A) n := by
          simp only [good, Set.mem_ofPred_eq, hheads, Fin.cons_injective_iff, Fin.forall_fin_succ,
            Fin.cons_zero, Fin.cons_succ, Set.mem_range, not_exists, Set.mem_insert_iff, not_or]
          exact ⟨fun ⟨⟨hr, hinj⟩, _, hall⟩ => ⟨hinj, fun i => ⟨hr i, hall i⟩⟩,
            fun ⟨hinj, hall⟩ => ⟨⟨fun i => (hall i).1, hinj⟩, hb, fun i => (hall i).2⟩⟩
        by_cases hps : ps ∈ good (insert b A) n
        · rw [Set.indicator_of_mem (hmem.2 hps), Set.indicator_of_mem hps, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rfl
        · rw [Set.indicator_of_notMem (mt hmem.1 hps), Set.indicator_of_notMem hps, mul_zero]
    have hD : ∀ n A, D (n + 1) A = ∫⁻ b, Aᶜ.indicator
        (fun b => wpFold (OpSpec.lintegral ν) (next b) S * D n (insert b A)) b ∂ν a := by
      intro n A
      simp only [D]
      rw [wpFold_runAll_succ, hwp]
      refine lintegral_congr fun b => ?_
      calc _ = wpFold (OpSpec.lintegral ν) (withPath (next b)) (fun q =>
              (Aᶜ.indicator (fun _ => 1) b * D n (insert b A)) * S (output (next b) q)) :=
            congrArg (wpFold _ _) (funext fun q => by
              simp only [hpt, D]
              rw [wpFold_lintegral_const_mul]
              ring)
        _ = (Aᶜ.indicator (fun _ => 1) b * D n (insert b A)) *
              wpFold (OpSpec.lintegral ν) (next b) S := by
            rw [wpFold_lintegral_const_mul, wpFold_withPath_output]
        _ = _ := by
            by_cases hb : b ∈ A
            · rw [Set.indicator_of_notMem (show b ∉ Aᶜ from fun h => h hb),
                Set.indicator_of_notMem (show b ∉ Aᶜ from fun h => h hb), zero_mul, zero_mul]
            · rw [Set.indicator_of_mem (show b ∈ Aᶜ from hb),
                Set.indicator_of_mem (show b ∈ Aᶜ from hb), one_mul, mul_comm]
    have hpost : ∀ paths : Fin (k + 1) → Path (FreeM.liftBind a next),
        Set.indicator {forks : Path.Forks (k + 1) program | Path.Forks.Diverges forks}
            (fun forks => ∏ i, S (output program (forks.branch i)))
            ⟨⟨FreeM.liftBind a next, spine⟩, paths⟩ =
          (good ∅ (k + 1)).indicator
            (fun paths => ∏ i, S (output (FreeM.liftBind a next) (paths i))) paths := by
      intro paths
      have hmem : (⟨⟨FreeM.liftBind a next, spine⟩, paths⟩ : Path.Forks (k + 1) program) ∈
          {forks : Path.Forks (k + 1) program | Path.Forks.Diverges forks} ↔
            paths ∈ good ∅ (k + 1) := by
        simp only [Set.mem_ofPred_eq, good, Set.mem_empty_iff_false, not_false_eq_true,
          implies_true, and_true, Function.injective_iff_pairwise_ne]
        rfl
      by_cases h : paths ∈ good ∅ (k + 1)
      · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
        exact Finset.prod_congr rfl fun i _ => congrArg S (Cursor.output_plug _ _)
      · rw [Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h]
    have key := pow_lintegral_le_add_of_avoid (ν a) (fun b => wpFold_lintegral_le_one ν (next b) hS)
      (hc _ hstop a rfl) D hD0 hD1 hD (k + 1) ∅
    simp only [Measure.restrict_empty, lintegral_zero_measure, mul_zero, add_zero] at key
    simp only [hpost]
    exact key

/-- The bound for two runs with different answers at the stopping point is the bound for runs
with pairwise different answers at `k = 2`. -/
example [∀ a, IsSubprobabilityMeasure (ν a)] (program : FreeM P α)
    (stop : Cursor program → Bool) {S : α → ℝ≥0∞} (hS : ∀ x, S x ≤ 1) {c : ℝ≥0∞}
    (hc : ∀ cursor : Cursor program, stop cursor = true →
      ∀ a ∈ head? cursor.residual, ∀ b, ν a {b} ≤ c)
    (hreach : ∀ path, S (output program path) ≠ 0 →
      head? (Path.cut program stop path).1.residual ≠ none) :
    wpFold (OpSpec.lintegral ν) program S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil program stop)
          (Set.indicator {forked | forked.Diverges} fun forked =>
            S (output program forked.fst) * S (output program forked.snd)) +
        c * wpFold (OpSpec.lintegral ν) program S := by
  refine (pow_wpFold_lintegral_le_forksUntil_diverges_add ν program stop 1 hS hc hreach).trans
    (le_of_eq ?_)
  rw [← wpFold_forksUntil_two]
  congr 1
  · refine congrArg (wpFold _ _) (funext fun forks => ?_)
    have hmem : Path.Forks.Diverges forks ↔
        Path.Forked.Diverges ⟨forks.1, forks.2 0, forks.2 1⟩ := by
      refine ⟨fun h => h (by decide : (0 : Fin 2) ≠ 1), fun h i j hij => ?_⟩
      match i, j, hij with
      | ⟨0, _⟩, ⟨0, _⟩, hij => exact (hij rfl).elim
      | ⟨0, _⟩, ⟨1, _⟩, _ => exact h
      | ⟨1, _⟩, ⟨0, _⟩, _ => exact h.symm
      | ⟨1, _⟩, ⟨1, _⟩, hij => exact (hij rfl).elim
    by_cases h : Path.Forks.Diverges forks
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.1 h), Fin.prod_univ_two]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.2 h)]
  · simp

end Diverges

end Measure

end PFunctor.FreeM

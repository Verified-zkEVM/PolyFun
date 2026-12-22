/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Completions
import PolyFun.PFunctor.Free.Measure.Rewind

/-!
# Forks with `k` branches through ordinary imports

The bodies of `PFunctor.FreeM.runAll`, `PFunctor.FreeM.Path.Forks.branch`,
`PFunctor.FreeM.Path.Forks.Diverges` and `PFunctor.FreeM.forksUntil` are public, and the first
examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type`: the power-mean
inequality for one measure, two and `k` completions of a shared program, `k` runs from a stopping
point, the expectation to a stopping point of what is left after a request, and the bound on the
expected number of reruns of an extractor.
-/

universe uA uB v w

namespace PolyFunTest.ModuleAPI.FreeMeasureCompletions

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v}

example {β : Type w} (runs : Fin 0 → FreeM P β) : runAll 0 runs = FreeM.pure Fin.elim0 :=
  rfl

example {β : Type w} (k : ℕ) (runs : Fin (k + 1) → FreeM P β) :
    runAll (k + 1) runs = (runs 0).bind fun b =>
      FreeM.map (Fin.cons (α := fun _ => β) b) (runAll k fun i => runs i.succ) :=
  rfl

example {k : ℕ} {program : FreeM P α} (forks : Path.Forks k program) (i : Fin k) :
    forks.branch i = forks.1.plug (forks.2 i) :=
  rfl

example {k : ℕ} {program : FreeM P α} (forks : Path.Forks k program) :
    forks.Diverges ↔ Pairwise fun i j => Path.HeadNe forks.1.residual (forks.2 i) (forks.2 j) :=
  Iff.rfl

example (program : FreeM P α) (stop : Cursor program → Bool) (k : ℕ) :
    forksUntil program stop k = (takeUntil program stop).bind fun cursor =>
      FreeM.map (fun paths => (⟨cursor, paths⟩ : Path.Forks k program))
        (runAll k fun _ => withPath cursor.residual) :=
  rfl

end Bodies

/-! ## Programs in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [∀ a, MeasurableSpace (P.B a)] {α : Type}
  (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsSubprobabilityMeasure (ν a)]

example {β : Type} [MeasurableSpace β] (μ : Measure β) [IsSubprobabilityMeasure μ]
    (f : β → ℝ≥0∞) (n : ℕ) : (∫⁻ b, f b ∂μ) ^ (n + 1) ≤ ∫⁻ b, f b ^ (n + 1) ∂μ :=
  pow_lintegral_le_lintegral_pow μ f n

example {γ : Type} {β₁ β₂ : γ → Type} (shared : FreeM P γ) (first : (t : γ) → FreeM P (β₁ t))
    (second : (t : γ) → FreeM P (β₂ t)) (g₁ : (t : γ) → β₁ t → ℝ≥0∞)
    (g₂ : (t : γ) → β₂ t → ℝ≥0∞) (V : γ → ℝ≥0∞)
    (hfirst : ∀ t, wpFold (OpSpec.lintegral ν) (first t) (g₁ t) = V t)
    (hsecond : ∀ t, wpFold (OpSpec.lintegral ν) (second t) (g₂ t) = V t) :
    wpFold (OpSpec.lintegral ν) shared V ^ 2 ≤
      wpFold (OpSpec.lintegral ν) shared fun t =>
        wpFold (OpSpec.lintegral ν) (first t) fun y₁ =>
          wpFold (OpSpec.lintegral ν) (second t) fun y₂ => g₁ t y₁ * g₂ t y₂ :=
  sq_wpFold_lintegral_le_completions ν shared first second g₁ g₂ V hfirst hsecond

example {γ : Type} {β : γ → Type} (shared : FreeM P γ) (k : ℕ)
    (runs : (t : γ) → Fin (k + 1) → FreeM P (β t)) (g : (t : γ) → Fin (k + 1) → β t → ℝ≥0∞)
    (V : γ → ℝ≥0∞) (hruns : ∀ t i, wpFold (OpSpec.lintegral ν) (runs t i) (g t i) = V t) :
    wpFold (OpSpec.lintegral ν) shared V ^ (k + 1) ≤
      wpFold (OpSpec.lintegral ν) shared fun t =>
        wpFold (OpSpec.lintegral ν) (runAll (k + 1) (runs t)) fun f => ∏ i, g t i (f i) :=
  pow_wpFold_lintegral_le_completions ν shared k runs g V hruns

example (program : FreeM P α) (stop : Cursor program → Bool) (k : ℕ) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) program S ^ (k + 1) ≤
      wpFold (OpSpec.lintegral ν) (forksUntil program stop (k + 1)) fun forks =>
        ∏ i, S (output program (forks.branch i)) :=
  pow_wpFold_lintegral_le_forksUntil ν program stop k S

example (program : FreeM P α) (stop : Cursor program → Bool) (S : α → ℝ≥0∞)
    (hreach : ∀ path, S (output program path) ≠ 0 →
      head? (Path.cut program stop path).1.residual ≠ none) :
    wpFold (OpSpec.lintegral ν) program S =
      wpFold (OpSpec.lintegral ν) (takeUntil program stop) fun cursor =>
        stepThen (OpSpec.lintegral ν) (OpSpec.lintegral ν) S cursor.residual :=
  wpFold_lintegral_eq_wpFold_takeUntil_stepThen ν program stop S hreach

example (x : FreeM P α) (stop : Cursor x → Bool) (accept : α → ℝ≥0∞)
    (K : Cursor x → ProbabilityTheory.Kernel Unit (Bool × Unit))
    [∀ c, ProbabilityTheory.IsSubprobabilityKernel (K c)]
    (hK : ∀ c, wpFold (OpSpec.lintegral ν) c.residual accept ≤ K c () {z | z.1 = true}) :
    wpFold (OpSpec.lintegral ν) (takeUntil x stop) (fun c =>
      wpFold (OpSpec.lintegral ν) c.residual accept *
        Resumption.expectedCharge (fun _ => K c) (fun _ _ => 1) Resumption.Retry.tree
          (fun _ _ => 0) ()) ≤ 1 :=
  wpFold_takeUntil_mul_retry_le ν x stop accept K hK

end Consumer

end PolyFunTest.ModuleAPI.FreeMeasureCompletions

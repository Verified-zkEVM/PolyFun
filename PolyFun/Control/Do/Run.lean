/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Std.WP

/-!
# Runs of transformers

A program in `StateT σ m` or `ReaderT ρ m` is run from an initial state or environment to give a
program in the base monad `m`. Core's interpretations of the transformers make the
interpretation of the run the transformer's interpretation at that state
(`Std.WP.StateT.wp_apply_eq`, `Std.WP.ReaderT.wp_apply_eq`). This file states the same equations
in the direction of the run, so that a goal about `wp (x.run s)`, such as an event of the run's
output, rewrites to a goal about `x`, which core `vcgen` steps with the transformer's rules.

The equations need only an interpretation of the run's own type: neither a monad structure on `m`
nor its laws. They are rewrites rather than `@[spec]` rules, because `x.run s` unfolds to the
application `x s`, which `vcgen` cannot index. Where a run is one step of a larger program, prove a
triple about the run by one of these equations and pass it to `vcgen`.
-/

public section

open Lean.Order Std.WP

universe uσ v w x

variable {m : Type uσ → Type v} {L : Type w} {EPosts : Type x} [Assertion L] [Assertion EPosts]
  {σ ρ α : Type uσ}

/-- Running a state transformer from `s`: the base interpretation of the run is the transformer's
interpretation at `s`. -/
theorem StateT.wp_run_eq [WP (m (α × σ)) (α × σ) L EPosts] (x : StateT σ m α) (s : σ)
    (post : α × σ → L) (epost : EPosts) :
    Std.WP.wp (x.run s) post epost = Std.WP.wp x (fun a s => post (a, s)) epost s := by
  simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]

/-- Running a reader from `r`: the base interpretation of the run is the reader's interpretation
at `r`. -/
theorem ReaderT.wp_run_eq [WP (m α) α L EPosts] (x : ReaderT ρ m α) (r : ρ) (post : α → L)
    (epost : EPosts) :
    Std.WP.wp (x.run r) post epost = Std.WP.wp x (fun a _ => post a) epost r := by
  simp [WP.wp, WP.trans, -WP.trans_apply_eq]

end

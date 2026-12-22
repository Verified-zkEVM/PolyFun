/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Moments

/-!
# Equal mean charges with different expected pair counts
-/

open Polynomial
open scoped ENNReal
open PFunctor

example :
    let mass := fun _ : Bool => (2 : ℝ≥0∞)⁻¹
    let steady := (ofArity (fun _ : Bool => 1)).countWith mass
    let burst := (ofArity (fun b : Bool => if b then 2 else 0)).countWith mass
    (hasseDeriv 1 steady).eval 1 = (hasseDeriv 1 burst).eval 1 ∧
      (hasseDeriv 2 steady).eval 1 = 0 ∧ (hasseDeriv 2 burst).eval 1 = 2⁻¹ := by
  simp only [hasseDeriv_countWith_ofArity_eval_one, Fintype.sum_bool]
  simp [Nat.choose, two_mul]

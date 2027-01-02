/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Elias Judin
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial growth against `2 ^ n`

A polynomial with natural coefficients is eventually dominated by `2 ^ n`, through its bound by a
constant multiple of a shifted power. The polynomial bound is stated against `2 ^ (n / 4)` for
counting arguments in which a count at size `2 ^ (n / 4)` must stay below `2 ^ (2 ^ n)`. These
lemmas are Mathlib candidates, and the file imports only Mathlib.

## Main statements

* `Nat.eventually_pow_le_two_pow`: `n ^ k ≤ 2 ^ n` for all large `n`.
* `Nat.eventually_const_mul_pow_le_two_pow`: `C * (m + 1) ^ k ≤ 2 ^ m` for all large `m`.
* `Polynomial.exists_eval_le_mul_add_one_pow`: `p.eval n ≤ c * (n + 1) ^ k` for some `c` and `k`.
* `Polynomial.eventually_eval_le_two_pow_div_four`: `p.eval n ≤ 2 ^ (n / 4)` for all large `n`.
-/

public section

open Filter Asymptotics

-- upstream candidate: `Mathlib.Analysis.SpecificLimits.Normed`
/-- Any fixed power is eventually dominated by `b ^ n` for any base `b > 1`. -/
theorem Nat.eventually_pow_le_base_pow {b : ℕ} (hb : 1 < b) (k : ℕ) :
    ∀ᶠ n in atTop, n ^ k ≤ b ^ n := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hb').eventuallyLE]
    with n hn
  exact_mod_cast (by simpa using hn : (n : ℝ) ^ k ≤ (b : ℝ) ^ n)

/-- Any fixed power is eventually dominated by `2 ^ n`. -/
theorem Nat.eventually_pow_le_two_pow (k : ℕ) : ∀ᶠ n in atTop, n ^ k ≤ 2 ^ n :=
  Nat.eventually_pow_le_base_pow one_lt_two k

/-- A constant multiple of any fixed power of `n + 1` is eventually dominated by `b ^ n`
for any base `b > 1`. -/
theorem Nat.eventually_const_mul_pow_le_base_pow {b : ℕ} (hb : 1 < b) (C k : ℕ) :
    ∀ᶠ m in atTop, C * (m + 1) ^ k ≤ b ^ m := by
  filter_upwards [eventually_ge_atTop (C * 2 ^ k), eventually_ge_atTop 1,
    Nat.eventually_pow_le_base_pow hb (k + 1)] with m hm hm1 hm3
  calc C * (m + 1) ^ k ≤ C * (2 * m) ^ k := by gcongr; omega
    _ = C * 2 ^ k * m ^ k := by ring
    _ ≤ m * m ^ k := Nat.mul_le_mul_right _ hm
    _ = m ^ (k + 1) := by ring
    _ ≤ b ^ m := hm3

/-- A constant multiple of any fixed power of `n + 1` is eventually dominated by `2 ^ n`. -/
theorem Nat.eventually_const_mul_pow_le_two_pow (C k : ℕ) :
    ∀ᶠ m in atTop, C * (m + 1) ^ k ≤ 2 ^ m :=
  Nat.eventually_const_mul_pow_le_base_pow one_lt_two C k

-- upstream candidate: `Mathlib.Algebra.Polynomial.Eval.Degree`
/-- A natural-number polynomial is at most a constant multiple of a power of the shifted argument:
the sum of its coefficients times `(n + 1) ^ natDegree`. -/
theorem Polynomial.exists_eval_le_mul_add_one_pow (p : Polynomial ℕ) :
    ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun n => ?_⟩
  rw [p.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact pow_le_pow n.le_succ n.succ_pos (Finset.mem_range_succ_iff.1 hi)

/-- Any natural-number polynomial is eventually dominated by `b ^ (n / d)` for `b > 1`
and `d > 0`. -/
theorem Polynomial.eventually_eval_le_base_pow_div {b d : ℕ} (hb : 1 < b) (hd : 0 < d)
    (p : Polynomial ℕ) : ∀ᶠ n in atTop, p.eval n ≤ b ^ (n / d) := by
  obtain ⟨C, k, hCk⟩ := p.exists_eval_le_mul_add_one_pow
  filter_upwards [(Nat.tendsto_div_const_atTop hd.ne').eventually
    (Nat.eventually_const_mul_pow_le_base_pow hb (C * d ^ k) k)] with n hn
  have hdiv : n + 1 ≤ d * (n / d + 1) := by
    have := Nat.lt_mul_div_succ n hd
    omega
  calc p.eval n ≤ C * (n + 1) ^ k := hCk n
    _ ≤ C * (d * (n / d + 1)) ^ k := by gcongr
    _ = C * d ^ k * (n / d + 1) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ b ^ (n / d) := hn

/-- Any natural-number polynomial is eventually dominated by `b ^ n` for `b > 1`. -/
theorem Polynomial.eventually_eval_le_base_pow {b : ℕ} (hb : 1 < b) (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, p.eval n ≤ b ^ n := by
  simpa using p.eventually_eval_le_base_pow_div hb one_pos

/-- **Polynomials are eventually dominated by `2 ^ (n / 4)`.** The exponent `n / 4` grows fast
enough that `2 ^ (n / 4)` eventually bounds every polynomial in `n` with natural-number
coefficients. It grows slowly enough for a counting argument in which a count at size `2 ^ (n / 4)`
must stay below `2 ^ (2 ^ n)`. -/
theorem Polynomial.eventually_eval_le_two_pow_div_four (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, p.eval n ≤ 2 ^ (n / 4) :=
  p.eventually_eval_le_base_pow_div one_lt_two (by decide)

/-- For `n ≥ 4`, `2 ^ n ≤ n!`. -/
theorem Nat.two_pow_le_factorial {n : ℕ} (hn : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul (by omega) ih
      _ = (m + 1).factorial := (Nat.factorial_succ m).symm

/-- Any fixed power is eventually dominated by `n!`. -/
theorem Nat.eventually_pow_le_factorial (k : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ k ≤ n.factorial := by
  filter_upwards [Nat.eventually_pow_le_two_pow k, eventually_ge_atTop 4] with n hn h4
  exact hn.trans (Nat.two_pow_le_factorial h4)

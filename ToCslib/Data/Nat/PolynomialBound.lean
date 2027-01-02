/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import ToCslib.Algebra.PolynomialGrowth

/-!
# Polynomially bounded functions and natural-number polynomials

`Cslib.PolynomiallyBounded f` says that a fixed power eventually bounds `f`. Equivalently, a
natural-number polynomial bounds `f` at every argument
(`Cslib.polynomiallyBounded_iff_exists_polynomial`). The class is closed under eventual domination
(`Cslib.PolynomiallyBounded.mono`), and `2 ^ n` is not in it
(`Cslib.not_polynomiallyBounded_two_pow`).
-/

public section

-- upstream candidate: `Cslib.Foundations.Data.Nat.PolynomialBound`, after
-- `Polynomial.exists_eval_le_mul_add_one_pow` (staged in `ToCslib.Algebra.PolynomialGrowth`)

open Filter

namespace Cslib

/-- A polynomially bounded function is at most a natural-number polynomial at every argument. -/
theorem polynomiallyBounded_iff_exists_polynomial {f : ℕ → ℕ} :
    PolynomiallyBounded f ↔ ∃ q : Polynomial ℕ, ∀ n, f n ≤ q.eval n := by
  rw [polynomiallyBounded_iff_le]
  constructor
  · rintro ⟨c, k, h⟩
    exact ⟨Polynomial.C c * (Polynomial.X + 1) ^ k, fun n => by simpa using h n⟩
  · rintro ⟨q, hq⟩
    obtain ⟨c, k, h⟩ := q.exists_eval_le_mul_add_one_pow
    exact ⟨c, k, fun n => (hq n).trans (h n)⟩

/-- Every natural-number polynomial is polynomially bounded. -/
theorem polynomiallyBounded_eval (q : Polynomial ℕ) : PolynomiallyBounded q.eval :=
  polynomiallyBounded_iff_exists_polynomial.2 ⟨q, fun _ => le_rfl⟩

/-- A function eventually at most a polynomially bounded function is polynomially bounded. -/
theorem PolynomiallyBounded.mono {f g : ℕ → ℕ} (hg : PolynomiallyBounded g) (h : f ≤ᶠ[atTop] g) :
    PolynomiallyBounded f :=
  let ⟨d, hd⟩ := hg
  ⟨d, h.trans hd⟩

/-- Every constant function is polynomially bounded. -/
theorem polynomiallyBounded_const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  polynomiallyBounded_iff_le.2 ⟨c, 0, fun _ => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem polynomiallyBounded_id : PolynomiallyBounded id :=
  ⟨1, Eventually.of_forall fun n => by simp⟩

/-- Pointwise sum of polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBounded.add {f g : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hg : PolynomiallyBounded g) : PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := polynomiallyBounded_iff_exists_polynomial.1 hf
  obtain ⟨q, hq⟩ := polynomiallyBounded_iff_exists_polynomial.1 hg
  exact polynomiallyBounded_iff_exists_polynomial.2
    ⟨p + q, fun n => by simpa using Nat.add_le_add (hp n) (hq n)⟩

/-- Pointwise product of polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBounded.mul {f g : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hg : PolynomiallyBounded g) : PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨p, hp⟩ := polynomiallyBounded_iff_exists_polynomial.1 hf
  obtain ⟨q, hq⟩ := polynomiallyBounded_iff_exists_polynomial.1 hg
  exact polynomiallyBounded_iff_exists_polynomial.2
    ⟨p * q, fun n => by simpa using Nat.mul_le_mul (hp n) (hq n)⟩

/-- Raising a polynomially bounded function to a fixed power preserves polynomial boundedness. -/
theorem PolynomiallyBounded.pow {f : ℕ → ℕ} (hf : PolynomiallyBounded f) (k : ℕ) :
    PolynomiallyBounded (fun n => f n ^ k) := by
  obtain ⟨p, hp⟩ := polynomiallyBounded_iff_exists_polynomial.1 hf
  exact polynomiallyBounded_iff_exists_polynomial.2
    ⟨p ^ k, fun n => by simpa using Nat.pow_le_pow_left (hp n) k⟩

/-- Pointwise maximum of polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBounded.max {f g : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hg : PolynomiallyBounded g) : PolynomiallyBounded (fun n => max (f n) (g n)) :=
  (hf.add hg).mono <|
    Eventually.of_forall fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Composition of polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBounded.comp {f g : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hg : PolynomiallyBounded g) : PolynomiallyBounded (f ∘ g) := by
  obtain ⟨cf, df, hcf⟩ := polynomiallyBounded_iff_le.1 hf
  obtain ⟨cg, dg, hcg⟩ := polynomiallyBounded_iff_le.1 hg
  refine polynomiallyBounded_iff_le.2 ⟨cf * (cg + 1) ^ df, dg * df, fun n => ?_⟩
  have h1 : g n + 1 ≤ (cg + 1) * (n + 1) ^ dg := by
    have hpow : 1 ≤ (n + 1) ^ dg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc g n + 1 ≤ cg * (n + 1) ^ dg + 1 := Nat.add_le_add_right (hcg n) 1
      _ ≤ cg * (n + 1) ^ dg + (n + 1) ^ dg := Nat.add_le_add_left hpow _
      _ = (cg + 1) * (n + 1) ^ dg := by ring
  calc f (g n) ≤ cf * (g n + 1) ^ df := hcf (g n)
    _ ≤ cf * ((cg + 1) * (n + 1) ^ dg) ^ df := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 df)
    _ = cf * (cg + 1) ^ df * (n + 1) ^ (dg * df) := by rw [mul_pow, ← pow_mul, mul_assoc]

/-- `b ^ n` is not polynomially bounded for any base `b > 1`. -/
theorem not_polynomiallyBounded_base_pow {b : ℕ} (hb : 1 < b) :
    ¬ PolynomiallyBounded (b ^ ·) := fun h => by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 h
  obtain ⟨n, hn⟩ := (Nat.eventually_const_mul_pow_le_base_pow hb (c + 1) d).exists
  have hle := hn.trans (hcd n)
  exact (Nat.mul_lt_mul_of_pos_right c.lt_succ_self (by positivity)).not_ge hle

/-- `2 ^ n` is not polynomially bounded. -/
theorem not_polynomiallyBounded_two_pow : ¬ PolynomiallyBounded (2 ^ ·) :=
  not_polynomiallyBounded_base_pow one_lt_two

/-- `n!` is not polynomially bounded. -/
theorem not_polynomiallyBounded_factorial : ¬ PolynomiallyBounded Nat.factorial := fun h =>
  not_polynomiallyBounded_two_pow <| h.mono <| by
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact Nat.two_pow_le_factorial hn

end Cslib

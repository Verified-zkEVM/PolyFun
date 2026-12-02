/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Complexity.SecondOrderPolynomial
public import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Ordinary polynomial bounds for second-order polynomials

This file turns a second-order polynomial (`Complexity.SecondOrderPolynomial`, defined in
`PolyFun/Complexity/SecondOrderPolynomial.lean`) into an ordinary polynomial. Its length
functions bound the size of each answer in terms of the size of the query. Substituting an
ordinary polynomial upper bound for every length function gives an ordinary polynomial bound on
the whole expression. The length functions themselves need not be monotone, because
polynomials with natural-number coefficients are monotone and that suffices to control nested
oracle applications.

## Main definitions

- `Complexity.SecondOrderPolynomial.toNatPolynomial`: replace every length-function symbol by a
  polynomial bound.

## Main statements

- `Complexity.SecondOrderPolynomial.eval_toNatPolynomial`: the substituted polynomial evaluates
  exactly like the second-order polynomial at the polynomial length functions.
- `Complexity.SecondOrderPolynomial.eval_le_toNatPolynomial`: under length functions bounded by
  the polynomials, evaluation is at most the substituted polynomial.
-/

public section

universe x

namespace Complexity.SecondOrderPolynomial

variable {ι : Type x}

/-- Replace every oracle-length symbol by a polynomial bound. -/
noncomputable def toNatPolynomial (bounds : ι → Polynomial ℕ) :
    SecondOrderPolynomial ι → Polynomial ℕ
  | .const value => .C value
  | .input => .X
  | .add left right => toNatPolynomial bounds left + toNatPolynomial bounds right
  | .mul left right => toNatPolynomial bounds left * toNatPolynomial bounds right
  | .oracle interface argument => (bounds interface).comp (toNatPolynomial bounds argument)

@[simp] theorem toNatPolynomial_const (bounds : ι → Polynomial ℕ) (value : ℕ) :
    toNatPolynomial bounds (.const value) = .C value := by simp [toNatPolynomial]

@[simp] theorem toNatPolynomial_input (bounds : ι → Polynomial ℕ) :
    toNatPolynomial bounds .input = .X := by simp [toNatPolynomial]

@[simp] theorem toNatPolynomial_add (bounds : ι → Polynomial ℕ)
    (left right : SecondOrderPolynomial ι) :
    toNatPolynomial bounds (.add left right) =
      toNatPolynomial bounds left + toNatPolynomial bounds right := by simp [toNatPolynomial]

@[simp] theorem toNatPolynomial_mul (bounds : ι → Polynomial ℕ)
    (left right : SecondOrderPolynomial ι) :
    toNatPolynomial bounds (.mul left right) =
      toNatPolynomial bounds left * toNatPolynomial bounds right := by simp [toNatPolynomial]

@[simp] theorem toNatPolynomial_oracle (bounds : ι → Polynomial ℕ)
    (interface : ι) (argument : SecondOrderPolynomial ι) :
    toNatPolynomial bounds (.oracle interface argument) =
      (bounds interface).comp (toNatPolynomial bounds argument) := by simp [toNatPolynomial]

/-- Substitution agrees exactly with evaluation when each length function is the evaluation of
its polynomial bound. -/
theorem eval_toNatPolynomial (bounds : ι → Polynomial ℕ)
    (q : SecondOrderPolynomial ι) (k : ℕ) :
    (toNatPolynomial bounds q).eval k = q.eval (fun i ↦ (bounds i).eval) k := by
  induction q with
  | const value => simp
  | input => simp
  | add left right ihl ihr => simp [ihl, ihr]
  | mul left right ihl ihr => simp [ihl, ihr]
  | oracle interface argument ih => simp [Polynomial.eval_comp, ih]

/-- When each length function is pointwise at most its polynomial bound, evaluation is bounded by
the substituted polynomial. -/
theorem eval_le_toNatPolynomial (bounds : ι → Polynomial ℕ) (length : ι → ℕ → ℕ)
    (hlength : ∀ i m, length i m ≤ (bounds i).eval m) (q : SecondOrderPolynomial ι) (k : ℕ) :
    q.eval length k ≤ (toNatPolynomial bounds q).eval k := by
  induction q with
  | const value => simp [toNatPolynomial]
  | input => simp [toNatPolynomial]
  | add left right ihl ihr =>
      simp only [eval_add, toNatPolynomial, Polynomial.eval_add]
      omega
  | mul left right ihl ihr =>
      simp only [eval_mul, toNatPolynomial, Polynomial.eval_mul]
      exact Nat.mul_le_mul ihl ihr
  | oracle interface argument ih =>
      simp only [eval_oracle, toNatPolynomial, Polynomial.eval_comp]
      exact (hlength interface _).trans (Polynomial.eval_mono _ ih)

end Complexity.SecondOrderPolynomial

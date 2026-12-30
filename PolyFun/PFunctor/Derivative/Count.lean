/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Display.Marks
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Counting finite interfaces, and partial derivatives

A finite interface `P` is counted by the polynomial `∑ a, X ^ |P.B a|` with natural number
coefficients (`PFunctor.count`): the coefficient of `X ^ n` is the number of requests with `n`
answers. Counting turns the operations on interfaces that mark answers into Mathlib's operations
on polynomials:

* the derivative, one marked answer, is counted by `Polynomial.derivative`;
* `k` ordered marks on different answers are counted by the `k`-th iterated derivative;
* a set of `k` marks is counted by the `k`-th Hasse derivative `Polynomial.hasseDeriv k`, which
  is the iterated derivative divided by `k!`.

An interface whose answers have sorts in `σ` is counted by a polynomial in the variables `σ`
(`PFunctor.mvCount`). Its partial derivative in `i` (`PFunctor.partialDerivative`) marks one
answer of sort `i`, and is counted by Mathlib's `MvPolynomial.pderiv i`. The derivative is the sum
of the partial derivatives over the sorts (`PFunctor.derivativeEquivSigma`). For a sum of two
interfaces sorted by summand, the partial derivative in the first summand is the derivative of
the first interface (`PFunctor.partialDerivativeSumInlEquiv`): a hole at a call of one oracle.

## Main definitions

* `PFunctor.count`: the count of a finite interface.
* `PFunctor.countWith`: the weighted count, with a coefficient in a semiring for each request.
* `PFunctor.ofArity`: the interface with a given number of answers to each request.
* `PFunctor.partialDerivative`: the partial derivative in one sort of answers.
* `PFunctor.mvCountWith`: the joint counts of several sorts under a weight on requests.
* `PFunctor.mvCount`: the count of a finite interface with sorted answers.

## Main statements

* `PFunctor.count_derivative`: the count of the derivative is the derivative of the count.
* `PFunctor.count_unmarked_embeddingsOfCard`: `k` ordered marks are counted by the `k`-th
  iterated derivative.
* `PFunctor.count_unmarked_subsetsOfCard`: sets of `k` marks are counted by the `k`-th Hasse
  derivative.
* `PFunctor.countWith_unmarked_subsetsOfCard`: the same law with a weight on each request.
* `PFunctor.hasseDeriv_countWith_eval_one`: at one, the `k`-th Hasse derivative of the weighted
  count is the weighted sum of the binomial coefficients of the arities.
* `PFunctor.derivativeEquivSigma`: the derivative is the sum of the partial derivatives.
* `PFunctor.pderiv_mvCount`: the count of a partial derivative is the partial derivative of the
  count.
-/

public section

open scoped Polynomial

universe uA uA₁ uA₂ uB uC uσ

namespace PFunctor

variable {P : PFunctor.{uA, uB}}

/-! ## The count of a finite interface -/

/-- The count of an interface: the sum over requests of `X` to the number of answers. For an
interface with finitely many requests and answers, the coefficient of `X ^ n` is the number of
requests with `n` answers. Like `Nat.card`, it is defined for every interface, and is `0` when
there are infinitely many requests. -/
@[expose] noncomputable def count (P : PFunctor.{uA, uB}) : ℕ[X] :=
  ∑ᶠ a, Polynomial.X ^ Nat.card (P.B a)

theorem count_eq_sum [Fintype P.A] : count P = ∑ a, Polynomial.X ^ Nat.card (P.B a) :=
  finsum_eq_sum_of_fintype _

variable {R : Type*} [Semiring R]

/-- The weighted count of an interface: the sum over requests `a` of the monomial with coefficient
`weight a` and exponent the number of answers to `a`. For a finite interface, the coefficient of
`X ^ n` is the total weight of the requests with `n` answers (`coeff_countWith`). With a probability
mass on the requests, it is the generating polynomial of the number of answers. It is defined for
every interface: an infinite answer type counts as zero answers, as in `Nat.card`, and the sum is
`0` when infinitely many requests have nonzero weight. -/
@[expose] noncomputable def countWith (P : PFunctor.{uA, uB}) (weight : P.A → R) : R[X] :=
  ∑ᶠ a, Polynomial.monomial (Nat.card (P.B a)) (weight a)

/-- Over finitely many requests the weighted count is a finite sum. -/
theorem countWith_eq_sum [Fintype P.A] (weight : P.A → R) :
    P.countWith weight = ∑ a, Polynomial.monomial (Nat.card (P.B a)) (weight a) :=
  finsum_eq_sum_of_fintype _

/-- With unit weights in `ℕ` the weighted count is `count`, for infinite interfaces too. -/
@[simp] theorem countWith_one (P : PFunctor.{uA, uB}) :
    P.countWith (fun _ => (1 : ℕ)) = P.count := by
  simp only [countWith, count, Polynomial.X_pow_eq_monomial]

/-- The interface with a request for each `i : ι` and `size i` answers to it. Its weighted count is
the generating polynomial of the statistic `size` (`countWith_ofArity`). -/
abbrev ofArity {ι : Type uA} (size : ι → ℕ) : PFunctor.{uA, 0} :=
  ⟨ι, fun i => Fin (size i)⟩

/-- The weighted count for given arities has the term `weight i * X ^ size i` for each `i`. -/
theorem countWith_ofArity {ι : Type uA} [Fintype ι] (size : ι → ℕ) (weight : ι → R) :
    (ofArity size).countWith weight = ∑ i, Polynomial.monomial (size i) (weight i) := by
  change ∑ᶠ i, Polynomial.monomial (Nat.card (Fin (size i))) (weight i) = _
  simp only [finsum_eq_sum_of_fintype, Nat.card_fin]

/-- A family of independent choices has product weight and additive arity.
Its generating polynomial factors even when each coordinate has its own type of choices. -/
theorem countWith_ofArity_pi {S : Type*} [CommSemiring S] {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, Finite (β i)] (size : ∀ i, β i → ℕ) (w : ∀ i, β i → S) :
    (ofArity (fun v : ∀ i, β i => ∑ i, size i (v i))).countWith (fun v => ∏ i, w i (v i)) =
      ∏ i, (ofArity (size i)).countWith (w i) := by
  classical
  let _ (i : ι) := Fintype.ofFinite (β i)
  simp only [countWith_ofArity, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod]

/-- The coefficient at degree `n` is the total weight of the requests with `n` answers. -/
theorem coeff_countWith [Fintype P.A] (weight : P.A → R) (n : ℕ) :
    (P.countWith weight).coeff n =
      ∑ a ∈ Finset.univ.filter (fun a => Nat.card (P.B a) = n), weight a := by
  rw [countWith_eq_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]

/-- Weights multiply and arities add over a second choice, which may depend on the first: each first
choice contributes its monomial times the weighted count of the second choices it allows. -/
theorem countWith_ofArity_sigma {ι : Type uA} [Fintype ι] {κ : ι → Type uC}
    [∀ i, Finite (κ i)] (mass : ι → R) (cost : ι → ℕ)
    (next : ∀ i, κ i → R) (fee : ∀ i, κ i → ℕ) :
    (ofArity (fun z : Sigma κ => cost z.1 + fee z.1 z.2)).countWith
        (fun z : Sigma κ => mass z.1 * next z.1 z.2) =
      ∑ i, Polynomial.monomial (cost i) (mass i) * (ofArity (fee i)).countWith (next i) := by
  classical
  have := fun i => Fintype.ofFinite (κ i)
  rw [countWith_ofArity (ι := Sigma κ), Fintype.sum_sigma]
  simp only [countWith_ofArity, Finset.mul_sum,
    Polynomial.monomial_mul_monomial]

/-- At one, the `k`-th Hasse derivative sums the weights of the requests, each multiplied by the
number of sets of `k` of its answers. -/
theorem hasseDeriv_countWith_eval_one [Fintype P.A] (weight : P.A → R) (k : ℕ) :
    (Polynomial.hasseDeriv k (P.countWith weight)).eval 1 =
      ∑ a, ((Nat.card (P.B a)).choose k : R) * weight a := by
  simp only [countWith_eq_sum, map_sum, Polynomial.eval_finsetSum, Polynomial.hasseDeriv_monomial,
    Polynomial.eval_monomial, one_pow, mul_one]

/-- `hasseDeriv_countWith_eval_one` for given arities. -/
theorem hasseDeriv_countWith_ofArity_eval_one {ι : Type uA} [Fintype ι]
    (cost : ι → ℕ) (mass : ι → R) (k : ℕ) :
    (Polynomial.hasseDeriv k ((ofArity cost).countWith mass)).eval 1 =
      ∑ i, ((cost i).choose k : R) * mass i := by
  simpa only [Nat.card_fin] using hasseDeriv_countWith_eval_one (P := ofArity cost) mass k

/-- Equivalent interfaces have the same count. -/
theorem count_congr {Q : PFunctor.{uA₂, uB}} (e : P ≃ₚ Q) : count P = count Q := by
  rw [count, count, ← finsum_comp_equiv e.equivA]
  exact finsum_congr fun a => by rw [Nat.card_congr (e.equivB a)]

private theorem natCard_subtype_ne {β : Type*} [Finite β] (b : β) :
    Nat.card {b' : β // b' ≠ b} = Nat.card β - 1 := by
  classical
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- **The count of the derivative is the derivative of the count.** A request with `n` answers
gives `n` requests of the derivative, each with `n - 1` answers. -/
theorem count_derivative [Finite P.A] [∀ a, Finite (P.B a)] :
    count (derivative P) = Polynomial.derivative (count P) := by
  classical
  have := Fintype.ofFinite P.A
  have := fun a => Fintype.ofFinite (P.B a)
  change ∑ᶠ x : Σ a, P.B a, Polynomial.X ^ Nat.card {b // b ≠ x.2} = _
  rw [finsum_eq_sum_of_fintype, count_eq_sum, map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [fun b => natCard_subtype_ne (β := P.B a) b]
  rw [Finset.sum_const, Finset.card_univ, Polynomial.derivative_X_pow, Nat.card_eq_fintype_card,
    nsmul_eq_mul, Polynomial.C_eq_natCast]

/-! ## Marks and their counts -/

open Display in
/-- The weighted count of the unmarked half of a display of marks, when each configuration keeps the
weight of its request: one term for each configuration, with the number of directions it does not
mark as exponent. -/
theorem countWith_unmarked_ofMarks [Fintype P.A] (config : P.A → Type uC)
    [∀ a, Fintype (config a)] (marked : (a : P.A) → config a → P.B a → Prop)
    (weight : P.A → R) :
    countWith (unmarked (ofMarks config marked)) (fun x => weight x.1) =
      ∑ a, ∑ c : config a, Polynomial.monomial (Nat.card {b : P.B a // ¬ marked a c b})
        (weight a) := by
  change ∑ᶠ x : Σ a, config a, _ = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.card_congr (ofMarksUnmarkedBEquiv config marked ⟨a, c⟩)]

open Display in
/-- The count of the unmarked half of a display of marks: one term for each configuration, with
the number of directions it does not mark as exponent. -/
theorem count_unmarked_ofMarks [Fintype P.A] (config : P.A → Type uC) [∀ a, Fintype (config a)]
    (marked : (a : P.A) → config a → P.B a → Prop) :
    count (unmarked (ofMarks config marked)) =
      ∑ a, ∑ c : config a, Polynomial.X ^ Nat.card {b : P.B a // ¬ marked a c b} := by
  simpa only [countWith_one, Polynomial.X_pow_eq_monomial] using
    countWith_unmarked_ofMarks config marked (fun _ => (1 : ℕ))

private theorem natCard_subtype_not_mem_range {β : Type*} [Finite β] {k : ℕ} (f : Fin k ↪ β) :
    Nat.card {b : β // ¬ b ∈ Set.range f} = Nat.card β - k := by
  classical
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Fintype.card_congr (Equiv.ofInjective f f.injective).symm, Fintype.card_fin]

private theorem natCard_subtype_not_mem_finset {β : Type*} [Finite β] (s : Finset β) :
    Nat.card {b : β // ¬ b ∈ s} = Nat.card β - s.card := by
  classical
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_coe]

open Display in
/-- **`k` ordered marks are counted by the `k`-th derivative.** A request with `n` answers has
`n (n - 1) ⋯ (n - k + 1)` ways to place `k` ordered marks, each leaving `n - k` answers. -/
theorem count_unmarked_embeddingsOfCard [Finite P.A] [∀ a, Finite (P.B a)] (k : ℕ) :
    count (unmarked (embeddingsOfCard (P := P) fun _ => k)) =
      (Polynomial.derivative)^[k] (count P) := by
  classical
  have := Fintype.ofFinite P.A
  have := fun a => Fintype.ofFinite (P.B a)
  rw [embeddingsOfCard, count_unmarked_ofMarks, count_eq_sum, Polynomial.iterate_derivative_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [fun c : Fin k ↪ P.B a => natCard_subtype_not_mem_range c]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Polynomial.iterate_derivative_X_pow_eq_smul, Nat.card_eq_fintype_card, Nat.cast_id]

open Display in
/-- **Sets of `k` marks are counted by the `k`-th Hasse derivative**, when each set keeps the weight
of its request. A request with `n` answers has `n.choose k` sets of `k` marks, each leaving `n - k`
answers. -/
theorem countWith_unmarked_subsetsOfCard [Finite P.A] [∀ a, Finite (P.B a)]
    (weight : P.A → R) (k : ℕ) :
    countWith (unmarked (subsetsOfCard (P := P) fun _ => k)) (fun x => weight x.1) =
      Polynomial.hasseDeriv k (P.countWith weight) := by
  classical
  have := Fintype.ofFinite P.A
  have := fun a => Fintype.ofFinite (P.B a)
  rw [subsetsOfCard, countWith_unmarked_ofMarks, countWith_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun s _ => by rw [natCard_subtype_not_mem_finset, s.property]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
    Polynomial.hasseDeriv_monomial, Nat.card_eq_fintype_card, Polynomial.smul_monomial,
    nsmul_eq_mul]

open Display in
/-- `countWith_unmarked_subsetsOfCard` for the plain count: sets of `k` marks are counted by the
`k`-th Hasse derivative. -/
theorem count_unmarked_subsetsOfCard [Finite P.A] [∀ a, Finite (P.B a)] (k : ℕ) :
    count (unmarked (subsetsOfCard (P := P) fun _ => k)) = Polynomial.hasseDeriv k (count P) := by
  simpa only [countWith_one] using
    countWith_unmarked_subsetsOfCard (P := P) (fun _ => (1 : ℕ)) k

/-- Ordered marks are counted `k!` times as often as sets of marks. -/
theorem count_unmarked_embeddingsOfCard_eq_factorial_smul [Finite P.A] [∀ a, Finite (P.B a)]
    (k : ℕ) :
    count (Display.unmarked (Display.embeddingsOfCard (P := P) fun _ => k)) =
      k.factorial • count (Display.unmarked (Display.subsetsOfCard (P := P) fun _ => k)) := by
  rw [count_unmarked_embeddingsOfCard, count_unmarked_subsetsOfCard,
    ← Polynomial.factorial_smul_hasseDeriv]
  rfl

/-! ## Partial derivatives -/

section Partial

variable {σ : Type uσ}

/-- The partial derivative of an interface whose answers have sorts, in the sort `i`: a request
with one marked answer of sort `i`, whose answers are the other answers. -/
@[expose] def partialDerivative (P : PFunctor.{uA, uB}) (sort : (a : P.A) → P.B a → σ) (i : σ) :
    PFunctor.{max uA uB, uB} :=
  ⟨{x : P.Idx // sort x.1 x.2 = i}, fun x => {b : P.B x.val.1 // b ≠ x.val.2}⟩

/-- **The derivative is the sum of the partial derivatives.** A marked answer has one sort. -/
def derivativeEquivSigma (P : PFunctor.{uA, uB}) (sort : (a : P.A) → P.B a → σ) :
    derivative P ≃ₚ sigma (partialDerivative P sort) where
  equivA := (_root_.Equiv.sigmaFiberEquiv fun x : P.Idx => sort x.1 x.2).symm
  equivB _ := _root_.Equiv.refl _

/-- For a sum of two interfaces with answers sorted by summand, the partial derivative in the
first summand is the derivative of the first interface: a hole at a request of `P`. -/
def partialDerivativeSumInlEquiv (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) :
    partialDerivative (HAdd.hAdd P Q) (fun a _ => a.isLeft) true ≃ₚ derivative P where
  equivA :=
    { toFun := fun x => match x with
        | ⟨⟨Sum.inl a, b⟩, _⟩ => ⟨a, b⟩
        | ⟨⟨Sum.inr _, _⟩, h⟩ => absurd h (by simp)
      invFun := fun x => ⟨⟨Sum.inl x.1, x.2⟩, rfl⟩
      left_inv := fun x => match x with
        | ⟨⟨Sum.inl _, _⟩, _⟩ => rfl
        | ⟨⟨Sum.inr _, _⟩, h⟩ => absurd h (by simp)
      right_inv := fun _ => rfl }
  equivB := fun x => match x with
    | ⟨⟨Sum.inl _, _⟩, _⟩ => _root_.Equiv.refl _
    | ⟨⟨Sum.inr _, _⟩, h⟩ => absurd h (by simp)

/-- The sorts of the answers of a partial derivative: those of the original answers. -/
@[expose] def partialDerivativeSort (sort : (a : P.A) → P.B a → σ) (i : σ) :
    (x : (partialDerivative P sort i).A) → (partialDerivative P sort i).B x → σ :=
  fun x b => sort x.val.1 b.val

/-- The degree of a request with sorted answers: the number of its answers of each sort. -/
@[expose] noncomputable def degree (sort : (a : P.A) → P.B a → σ) (a : P.A) : σ →₀ ℕ :=
  ∑ᶠ b, Finsupp.single (sort a b) 1

/-- The count of an interface with sorted answers: the sum over requests of the monomial that
has, for each sort, the number of answers of that sort as exponent. It is a polynomial in the
sorts when there are finitely many requests and answers. -/
@[expose] noncomputable def mvCount (P : PFunctor.{uA, uB}) (sort : (a : P.A) → P.B a → σ) :
    MvPolynomial σ ℕ :=
  ∑ᶠ a, MvPolynomial.monomial (degree sort a) 1

theorem degree_eq_sum (sort : (a : P.A) → P.B a → σ) (a : P.A) [Fintype (P.B a)] :
    degree sort a = ∑ b, Finsupp.single (sort a b) 1 :=
  finsum_eq_sum_of_fintype _

theorem degree_apply (sort : (a : P.A) → P.B a → σ) (a : P.A) [Finite (P.B a)] (i : σ) :
    degree sort a i = Nat.card {b // sort a b = i} := by
  classical
  have := Fintype.ofFinite (P.B a)
  rw [degree_eq_sum, sum_apply]
  simp only [Finsupp.single_apply, eq_comm (a := i)]
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Marking an answer of sort `i` removes one from the degree in `i`. -/
theorem degree_partialDerivativeSort (sort : (a : P.A) → P.B a → σ) (i : σ) [∀ a, Finite (P.B a)]
    (x : (partialDerivative P sort i).A) :
    degree (partialDerivativeSort sort i) x = degree sort x.val.1 - Finsupp.single i 1 := by
  classical
  have := fun a => Fintype.ofFinite (P.B a)
  change ∑ᶠ b : {b // b ≠ x.val.2}, Finsupp.single (sort x.val.1 b.val) 1 = _
  rw [finsum_eq_sum_of_fintype, degree_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ x.val.2,
    x.property, add_tsub_cancel_left]

variable {S : Type*} [CommSemiring S]

/-- Give each request its own weight and count its answers separately by sort. -/
@[expose] noncomputable def mvCountWith (P : PFunctor.{uA, uB})
    (sort : (a : P.A) → P.B a → σ) (weight : P.A → S) : MvPolynomial σ S :=
  ∑ᶠ a, MvPolynomial.monomial (degree sort a) (weight a)

@[simp] theorem mvCountWith_one (sort : (a : P.A) → P.B a → σ) :
    mvCountWith P sort (fun _ => (1 : ℕ)) = mvCount P sort := rfl

/-- The joint coefficient is the total weight at the prescribed counts of all sorts. -/
theorem coeff_mvCountWith [Fintype P.A] [DecidableEq σ] (sort : (a : P.A) → P.B a → σ)
    (w : P.A → S) (d : σ →₀ ℕ) :
    (mvCountWith P sort w).coeff d = ∑ a ∈ Finset.univ.filter (degree sort · = d), w a := by
  simp only [mvCountWith, finsum_eq_sum_of_fintype, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_filter, eq_comm]

/-- Setting every variable to one forgets all counts. -/
theorem eval_mvCountWith_one [Fintype P.A] (sort : (a : P.A) → P.B a → σ) (w : P.A → S) :
    MvPolynomial.eval (fun _ => 1) (mvCountWith P sort w) = ∑ a, w a := by
  simp [mvCountWith, finsum_eq_sum_of_fintype, MvPolynomial.eval_monomial, Finsupp.prod]

/-- Identifying all variables counts the total number of answers. -/
theorem mvCountWith_diagonal [Finite P.A] [∀ a, Finite (P.B a)]
    (sort : (a : P.A) → P.B a → σ) (w : P.A → S) :
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) (mvCountWith P sort w) =
      countWith P w := by
  classical
  have := fun a => Fintype.ofFinite (P.B a)
  have := Fintype.ofFinite P.A
  rw [mvCountWith, finsum_eq_sum_of_fintype, map_sum, countWith_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, degree_eq_sum,
    ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ => pow_add _)]
  simp [Finsupp.prod_single_index, Nat.card_eq_fintype_card, Polynomial.C_mul_X_pow_eq_monomial]

/-- Differentiate in two distinct sorts to count pairs with one member of each sort. -/
theorem eval_pderiv_pderiv_mvCountWith [Fintype P.A] (sort : (a : P.A) → P.B a → σ)
    (w : P.A → S) {i j : σ} (h : i ≠ j) :
    MvPolynomial.eval (fun _ => 1)
      (MvPolynomial.pderiv j (MvPolynomial.pderiv i (mvCountWith P sort w))) =
      ∑ a, w a * (degree sort a i : S) * degree sort a j := by
  classical
  simp [mvCountWith, finsum_eq_sum_of_fintype, MvPolynomial.eval_monomial, Finsupp.prod,
    Finsupp.tsub_apply, Finsupp.single_eq_of_ne h.symm]

/-- A marked answer retains the weight of its request. -/
theorem pderiv_mvCountWith [Finite P.A] [∀ a, Finite (P.B a)]
    (sort : (a : P.A) → P.B a → σ) (w : P.A → S) (i : σ) :
    MvPolynomial.pderiv i (mvCountWith P sort w) =
      mvCountWith (partialDerivative P sort i) (partialDerivativeSort sort i)
        (fun x => w x.val.1) := by
  classical
  have := Fintype.ofFinite P.A
  have := fun a => Fintype.ofFinite (P.B a)
  rw [mvCountWith, finsum_eq_sum_of_fintype, map_sum, mvCountWith]
  simp only [degree_partialDerivativeSort]
  change _ = ∑ᶠ x : {x : Σ a, P.B a // sort x.1 x.2 = i},
    MvPolynomial.monomial (degree sort x.val.1 - Finsupp.single i 1) (w x.val.1)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (Finset.univ.filter fun x : Σ a, P.B a => sort x.1 x.2 = i) (by simp)
      (fun x => MvPolynomial.monomial (degree sort x.1 - Finsupp.single i 1) (w x.1)),
    Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.pderiv_monomial, degree_apply]
  change _ = ∑ b, if sort a b = i then
    MvPolynomial.monomial (degree sort a - Finsupp.single i 1) (w a) else 0
  rw [← Finset.sum_filter, Finset.sum_const, MvPolynomial.smul_monomial, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

/-- **The count of a partial derivative is the partial derivative of the count.** -/
theorem pderiv_mvCount [Finite P.A] [∀ a, Finite (P.B a)] (sort : (a : P.A) → P.B a → σ)
    (i : σ) :
    MvPolynomial.pderiv i (mvCount P sort) =
      mvCount (partialDerivative P sort i) (partialDerivativeSort sort i) := by
  simpa only [mvCountWith_one] using pderiv_mvCountWith sort (fun _ => (1 : ℕ)) i

end Partial

end PFunctor

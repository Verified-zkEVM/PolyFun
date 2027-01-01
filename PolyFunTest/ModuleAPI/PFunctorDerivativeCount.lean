/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Derivative.Count
import PolyFun.PFunctor.Derivative.Universal

/-!
# Counts, partial derivatives and the universal property through ordinary imports

The bodies of `PFunctor.count`, `PFunctor.countWith`, `PFunctor.partialDerivative`,
`PFunctor.partialDerivativeSort`, `PFunctor.degree`, `PFunctor.mvCount`,
`PFunctor.Display.embeddingsOfCard`, `PFunctor.Lens.factorOf` and `PFunctor.Lens.plugOf` are public,
and the first examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose interfaces live in `Type`: the count of the
derivative, of ordered and unordered marks, with weights too, of a partial derivative, and the
correspondence between cartesian lenses out of `Q * y` and cartesian lenses to the derivative.
-/

universe uA uB uA₂ uB₂ uσ

namespace PolyFunTest.ModuleAPI.PFunctorDerivativeCount

open PFunctor
open scoped Polynomial

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {σ : Type uσ}

example : count P = ∑ᶠ a, Polynomial.X ^ Nat.card (P.B a) :=
  rfl

example {R : Type*} [Semiring R] (weight : P.A → R) :
    countWith P weight = ∑ᶠ a, Polynomial.monomial (Nat.card (P.B a)) (weight a) :=
  rfl

example (sort : (a : P.A) → P.B a → σ) (i : σ) :
    (partialDerivative P sort i).A = {x : P.Idx // sort x.1 x.2 = i} :=
  rfl

example (sort : (a : P.A) → P.B a → σ) (i : σ) (x : (partialDerivative P sort i).A) :
    (partialDerivative P sort i).B x = {b : P.B x.val.1 // b ≠ x.val.2} :=
  rfl

example (sort : (a : P.A) → P.B a → σ) (i : σ) (x : (partialDerivative P sort i).A)
    (b : (partialDerivative P sort i).B x) :
    partialDerivativeSort sort i x b = sort x.val.1 b.val :=
  rfl

example (sort : (a : P.A) → P.B a → σ) (a : P.A) :
    degree sort a = ∑ᶠ b, Finsupp.single (sort a b) 1 :=
  rfl

example (sort : (a : P.A) → P.B a → σ) :
    mvCount P sort = ∑ᶠ a, MvPolynomial.monomial (degree sort a) 1 :=
  rfl

example (k : P.A → ℕ) :
    Display.embeddingsOfCard k =
      Display.ofMarks (fun a => Fin (k a) ↪ P.B a) fun _ f b => b ∈ Set.range f :=
  rfl

variable {Q : PFunctor.{uA₂, uB₂}}

example (l : Lens (Q * y.{uA₂, uB₂}) P) (hl : l.IsCartesian) (q : Q.A) :
    (Lens.factorOf l hl).toFunA q = ⟨l.toFunA (q, PUnit.unit), Lens.holeOf l hl q⟩ :=
  rfl

example [∀ a, DecidableEq (P.B a)] (g : Lens Q (derivative P)) :
    Lens.plugOf P g = Lens.derivativePlug P ∘ₗ (g ×ₗ Lens.id y.{uA₂, uB₂}) :=
  rfl

end Bodies

/-! ## Interfaces in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [Finite P.A] [∀ a, Finite (P.B a)]

example : count (derivative P) = Polynomial.derivative (count P) :=
  count_derivative

example (k : ℕ) :
    count (Display.embeddingsOfCard (P := P) fun _ => k).unmarked =
      Polynomial.derivative^[k] (count P) :=
  count_unmarked_embeddingsOfCard k

example (k : ℕ) :
    count (Display.subsetsOfCard (P := P) fun _ => k).unmarked =
      Polynomial.hasseDeriv k (count P) :=
  count_unmarked_subsetsOfCard k

example {R : Type} [Semiring R] (weight : P.A → R) (k : ℕ) :
    countWith (Display.subsetsOfCard (P := P) fun _ => k).unmarked (fun s => weight s.1) =
      Polynomial.hasseDeriv k (countWith P weight) :=
  countWith_unmarked_subsetsOfCard weight k

example {σ : Type} (sort : (a : P.A) → P.B a → σ) (i : σ) :
    MvPolynomial.pderiv i (mvCount P sort) =
      mvCount (partialDerivative P sort i) (partialDerivativeSort sort i) :=
  pderiv_mvCount sort i

noncomputable example (P Q : PFunctor.{0, 0}) [∀ a, DecidableEq (P.B a)] :
    {l : Lens (Q * y.{0, 0}) P // l.IsCartesian} ≃ {g : Lens Q (derivative P) // g.IsCartesian} :=
  Lens.cartesianDerivativeEquiv P Q

example (P Q : PFunctor.{0, 0}) [∀ a, DecidableEq (P.B a)] (l : Lens (Q * y.{0, 0}) P)
    (hl : l.IsCartesian) : Lens.plugOf P (Lens.factorOf l hl) = l :=
  Lens.plugOf_factorOf l hl

example {σ S : Type} [CommSemiring S] (sort : (a : P.A) → P.B a → σ)
    (w : P.A → S) (i : σ) :
    MvPolynomial.pderiv i (mvCountWith P sort w) =
      mvCountWith (partialDerivative P sort i) (partialDerivativeSort sort i)
        (fun x => w x.val.1) :=
  pderiv_mvCountWith sort w i

example {σ S : Type} [CommSemiring S] (sort : (a : P.A) → P.B a → σ)
    (w : P.A → S) :
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) (mvCountWith P sort w) =
      countWith P w :=
  mvCountWith_diagonal sort w

end Consumer

-- Only the request of weight three offers both sorts. Its two answers give just one
-- pair, even though the other request contributes two more answers of the first sort.
example :
    MvPolynomial.eval (fun _ => 1)
      (MvPolynomial.pderiv true (MvPolynomial.pderiv false
        (mvCountWith (⟨Bool, fun _ => Bool⟩ : PFunctor.{0, 0})
          (fun a b => a && b) (fun a => if a then (3 : ℕ) else 5)))) = 3 := by
  rw [eval_pderiv_pderiv_mvCountWith _ _ (by decide)]
  simp [degree, finsum_eq_sum_of_fintype, Finsupp.single_apply]

end PolyFunTest.ModuleAPI.PFunctorDerivativeCount

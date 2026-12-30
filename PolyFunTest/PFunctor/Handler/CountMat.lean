/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/
module

public import PolyFun.PFunctor.Handler.Stateful.CountMat

/-!
# Examples for handlers certified by count matrices

Regression tests: a one-shape Diller–Nahm morphism built from a matrix has that matrix as its
count matrix, co-Kleisli composition multiplies count matrices at a concrete matrix, and the
costed handler of a composite is the composite of the costed handlers.
-/

@[expose] public section

namespace PFunctor.CountMatTest

open PFunctor

/-- The one-shape morphism on `Bool` in which each direction demands `true` twice. -/
def twiceTrue : Lens (bang (y^Bool : PFunctor.{0, 0})) (y^Bool : PFunctor.{0, 0}) :=
  Lens.ofCountMat fun _ j => if j then 2 else 0

/-- Its count matrix has `2` at `(false, true)`. -/
example : twiceTrue.countMat PUnit.unit false true = 2 := by
  simp [twiceTrue]

/-- The co-Kleisli square has `4` at `(false, true)`: the product of count matrices. -/
example : (Lens.bangComp twiceTrue twiceTrue).countMat PUnit.unit false true = 4 := by
  rw [Lens.countMat_bangComp]
  decide

/-- The demand of a composite costed handler is the product of the demand matrices. -/
example {P Q R : PFunctor.{0, 0}} {c : P.A → Bool → ℕ} {e : Q.A → Bool → ℕ}
    {f : R.A → Bool → ℕ} (D₂ : Handler.Counted Q R e f)
    (D₁ : Handler.Counted P Q c e) :
    Matrix.of ((D₂.comp D₁).lens.demand ℕ) =
      Matrix.of (D₁.lens.demand ℕ) * Matrix.of (D₂.lens.demand ℕ) :=
  Lens.demand_bangComp_eq_mul _ _

/-- The composite of costed handlers has the composite exchange. -/
example {P Q R : PFunctor.{0, 0}} {c : P.A → Bool → ℕ} {e : Q.A → Bool → ℕ}
    {f : R.A → Bool → ℕ} (D₂ : Handler.Counted Q R e f)
    (D₁ : Handler.Counted P Q c e) :
    (D₂.comp D₁).toCosted = D₂.toCosted.comp D₁.toCosted :=
  Handler.Counted.toCosted_comp D₂ D₁

/-- One Boolean-valued request. -/
abbrev Read : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- A miss asks the underlying request and remembers the answer. Hits are free. -/
def cached : Handler.Stateful (FreeM Read) (Option Bool) Read where
  toFun _ := StateT.mk fun state => match state with
    | some b => pure (b, state)
    | none => FreeM.liftBind () fun b => pure (b, some b)

/-- Count only underlying reads. -/
def reads : Read.A → Unit → ℕ := fun _ _ => 1

/-- One read costs at most one underlying read, even on a miss. -/
def cachedBudget : Handler.Stateful.Counted Read Read (Option Bool) reads reads :=
  .ofNatDemand cached (fun _ _ => 1) (by
    intro a s
    cases s <;> simp only [Finset.univ_unique, PUnit.default_eq_unit, Nat.cast_one, nsmul_eq_mul,
      Finset.sum_singleton]
    · exact ⟨by rw [zero_add]; exact le_rfl, fun _ => by rw [zero_add]; exact le_rfl⟩
    · exact zero_le)

private theorem cachedMatrix : Matrix.of (cachedBudget.lens.demand ℕ) =
    (1 : Matrix Unit Unit ℕ) := by
  ext i j
  cases i
  cases j
  simp [cachedBudget, Handler.Stateful.Counted.ofNatDemand, Lens.demand]

example (p : FreeM Read Bool) (s : Option Bool) (n : ℕ)
    (h : p.IsChargeBound reads (fun _ => n)) :
    (cached.run p s).IsChargeBound reads (fun _ => n) := by
  change (cachedBudget.handler.run p s).IsChargeBound reads (fun _ => n)
  simpa only [cachedMatrix, Matrix.vecMul_one] using cachedBudget.isChargeBound_run h s

example (p : FreeM Read Bool) (s : Option Bool × Option Bool) (n : ℕ)
    (h : p.IsChargeBound reads (fun _ => n)) :
    ((cached.link cached).run p s).IsChargeBound reads (fun _ => n) := by
  change ((cachedBudget.handler.link cachedBudget.handler).run p s).IsChargeBound reads (fun _ => n)
  simpa only [cachedMatrix, one_mul, Matrix.vecMul_one] using
    cachedBudget.isChargeBound_run_link cachedBudget h s

end PFunctor.CountMatTest

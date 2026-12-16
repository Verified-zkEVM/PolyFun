/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Cost

/-!
# First-order arities of the operations of D

Numbers with truncated subtraction of a pair and a test for zero into `sum unit unit`, and one
call that compares a pair. The tests compute:

* the denotation of `sub (x, y)` at `(5, 3)`, and its cost, the price of subtraction at the pair
  (`Tm.cost_prim`);
* the branch that `case (isZero x) y x` takes at `x = 0` and at `x = 3`, a `case` on a value of
  `sum unit unit` that a primitive computes;
* the charge of the comparison at the pair (`Tm.cost_query`);
* words with reversal, with operations between ground codes only (`Ground.ofBase`,
  `Effect.ofBase`): no operation from a ground type into the unit, and the evaluator of a reversal
  and a call reads the word itself.

They fail if a primitive or a call stops taking a pair built in the term, or if its price or
charge is taken at anything but the data of its argument. They fail if `case` stops branching on
the result of a primitive into a sum. They fail if `Ground.ofBase` admits an operation from a
ground type into the unit, or stops reducing to its operations at the ground codes.
-/

public section

namespace PolyFunTest.CostDFirstOrderArity

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor

/-! ## Numbers with a binary operation and a test -/

/-- The operations on numbers: truncated subtraction of a pair, and the test for zero. -/
inductive NumOp : FOTy Unit → FOTy Unit → Type
  /-- Truncated subtraction of a pair. -/
  | sub : NumOp (.prod (.base ()) (.base ())) (.base ())
  /-- The test for zero, left for zero. -/
  | isZero : NumOp (.base ()) (.sum .unit .unit)

/-- The function of an operation on numbers. -/
@[expose] def NumOp.apply :
    {a b : FOTy Unit} → NumOp a b → a.den (fun _ => ℕ) → b.den (fun _ => ℕ)
  | _, _, .sub, (x, y) => x - y
  | _, _, .isZero, x => if x = 0 then .inl PUnit.unit else .inr PUnit.unit

/-- Numbers, with subtraction and the test for zero. -/
abbrev nums : Ground.{0} := ⟨Unit, fun _ => ℕ, NumOp, NumOp.apply⟩

/-- One call, which compares a pair of numbers. -/
abbrev compareCall : Effect nums :=
  ⟨Unit, fun _ => .prod (.base ()) (.base ()), fun _ => .sum .unit .unit⟩

/-- The context of two numbers. -/
abbrev ctx : List (Ty nums.G) := [.base (), .base ()]

/-- The environment of two numbers. -/
@[expose] def env {Q : PFunctor.{0, 0}} (x y : ℕ) : Env (Val nums Q) ctx :=
  Env.cons (show Val nums Q (.base ()) from x) (Env.cons (show Val nums Q (.base ()) from y)
    Env.empty)

/-- `sub (x, y)`. -/
def subTerm : Tm compareCall ctx (.base ()) :=
  Tm.prim (B := nums) NumOp.sub (Tm.pair (Tm.var .zero) (Tm.var (.succ .zero)))

/-- `case (isZero x) y x`. -/
def zeroTerm : Tm compareCall ctx (.base ()) :=
  Tm.case (Tm.prim (B := nums) NumOp.isZero (Tm.var .zero)) (Tm.var (.succ (.succ .zero)))
    (Tm.var (.succ .zero))

/-- `compare (x, y)`. -/
def compareTerm : Tm compareCall ctx (.sum .unit .unit) :=
  Tm.query () (Tm.pair (Tm.var .zero) (Tm.var (.succ .zero)))

/-- Subtraction reads the pair in order. -/
example : subTerm.den (env 5 3) = pure 2 := rfl

/-- Subtraction is charged its price at the pair. -/
example (q : compareCall.toPFunctor.A → ℕ∞) (π : Price nums ℕ∞) (x y : ℕ) :
    subTerm.cost q π (env x y) = π.prim NumOp.sub (x, y) := by
  rw [subTerm, Tm.cost_prim]
  rfl

/-- `case` branches on the test for zero: left at `0`. -/
example : zeroTerm.den (env 0 7) = pure 7 := rfl

/-- `case` branches on the test for zero: right at `3`. -/
example : zeroTerm.den (env 3 7) = pure 3 := rfl

/-- The comparison is charged at the pair. -/
example (q : compareCall.toPFunctor.A → ℕ∞) (π : Price nums ℕ∞) (x y : ℕ) :
    compareTerm.cost q π (env x y) = q ⟨(), (x, y)⟩ := by
  rw [compareTerm, Tm.cost_query]
  rfl

/-! ## Operations between ground codes -/

/-- Words with reversal, an operation between ground codes. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => x.reverse

/-- One call from words to words. -/
abbrev oneCall : Effect words := Effect.ofBase Unit (fun _ => ()) (fun _ => ())

/-- `Ground.ofBase` has no operation from a ground type into the unit. -/
example (p : words.Prim (.base ()) .unit) : False := PEmpty.elim p

/-- `query () (reverse x)`. -/
def revQuery : Tm oneCall [.base ()] (.base ()) :=
  Tm.query () (Tm.prim (a := .base ()) () (Tm.var .zero))

/-- The evaluator of `query () (reverse x)` ticks the price of reversal at `x` and calls at the
reversed word: the conversions of the word and the answer reduce away, leaving a `pure` bind on the
answer. -/
example (π : Price words ℕ) (x : List Bool) :
    revQuery.eval π (Env.cons (show Val words _ (.base ()) from x) Env.empty) =
      tick (π.prim (a := .base ()) (b := .base ()) () x) >>= fun _ =>
        call (P := oneCall.toPFunctor) ⟨(), x.reverse⟩ >>= fun y => pure y :=
  rfl

end PolyFunTest.CostDFirstOrderArity

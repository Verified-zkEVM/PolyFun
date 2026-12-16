/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.IPFunctor.Scoped.CostD.Realization
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
public import PolyFunFrontierTest.CostDLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Binary arithmetic at bit-length prices meets the realization theorem

The ground `arith` has two codes. A number is a natural number, in binary (`encNat`). A pair code
holds a pair of numbers as one ground value, encoded as the framed first number followed by the
second (`encPair encNat encNat`), which is also the encoding of the arity `num × num` (`numPair`).
The input and the result of a term that `isPPTOn_den_of_costUnder_le` takes have ground codes, so
the input pair has the pair code. So does the state of the Fibonacci loop: its last value is the
result of the term, and the loop is `CostDLoop.loop`, whose state has a ground code. The primitives
are `split`, which reads a pair code as `num × num`; addition, truncated subtraction and
multiplication from `num × num` to a number; the test for zero from a number to `unit + unit`;
and the step `(a, b) ↦ (b, a + b)` of the Fibonacci recurrence from a pair code to a pair code.
None of the terms here calls an operation, so the hypotheses on the handler hold vacuously;
`CostDCompile`'s coin loop meets them at a call.

A binary operation is priced by the binary lengths of its two arguments, added (`pairLength`).
This is less than the length of the encoded pair, whose frame doubles the length of the first
number. The test for zero is priced by the binary length of its argument, and `split` by the
length of the encoded pair, which is also the length of its result. The prices `price k` charge a
step one unit and the Fibonacci step `k` times `pairLength`. The certificates are cslib-frontier's
`ComputableInPolyTime.binary_add`, `ComputableInPolyTime.binary_sub`,
`ComputableInPolyTime.binary_mul`, and `ComputableInPolyTime.binary_lt'` for the test for zero
(`op_polyTime`); `split` leaves the encoded word as it is. At `k = 3` the price covers the length
of a sum up to one digit (`length_encNat_add_le_add`), those of a product and a difference with no
constant (`length_encNat_mul_le`, `length_encNat_mono`), that of the result of a test for zero up
to its tag bit, and that of a Fibonacci step up to two digits (`length_enc_apply_le`). The frame of
the result of a Fibonacci step doubles the length of `b`, so at `k ≤ 2` no constant covers its
length beyond the price (`not_fibStep_hprimOut`).

At `price 3` and binary counts, three kinds of term meet every hypothesis of
`isPPTOn_den_of_costUnder_le`:

* each binary operation applied to the two numbers of the input pair, `op (split x)`
  (`binTerm_isPPTOn`);
* `let y = split x in add (mul y, sub y)`, an addition of two computed numbers paired in the term
  (`mulAddSub_isPPTOn`);
* `let y = split x in case (isZero (sub y)) (snd y) (fst y)`, the larger of the two numbers, which
  branches on the result of a primitive into `unit + unit` (`maxTerm_isPPTOn`).

They fail if the theorem comes to need prices that cover the length of the encoded argument, if a
primitive stops taking the data of a first-order arity built from computed values, or if a
primitive into a sum stops meeting the hypotheses.

Exponentiation has a ground of its own, `powGround`, whose argument code is a base in binary framed
before an exponent in unary. There it is polynomial-time, by `ComputableInPolyTime.binary_pow`.
Priced by the lengths of its arguments (`powPrice`), exponentiation of the input costs at most the
length of the input (`costUnder_eval_powTerm`, `powTerm_polyBounded`). But no constant covers the
binary length of `a ^ e` beyond that price (`not_pow_hprimOut`): at `a = 2 ^ k` the length of
`a ^ e` is `e * k + 1`. An example applies `isPPTOn_den_of_costUnder_le` to this term, taking the
price hypothesis as its premise, so the term meets every other hypothesis. At the lengths of its
arguments, then, the price hypothesis is the one hypothesis that rejects this polynomial-time
primitive. `CostDCompile`'s doubling loop also fails only the price hypothesis, but is not strict
PPT. The example fails if the theorem gains a hypothesis that this term cannot meet.

The loop `iter n (λ s. fibStep s) x` (`fibLoop`) runs the Fibonacci step `n` times at unary counts.
Each round costs the step and the price of the Fibonacci step at the state
(`CostDLoop.costUnder_eval_loop`). The numbers can gain a digit in each round, since a sum has at
most one digit more than its longer summand (`Nat.size_add_le_max`), so after `i` rounds each has
at most `pairLength x + i` binary digits (`length_iterate_fibStep`). Hence `n` rounds cost at most
`n * (1 + 6 * (pairLength x + n))` (`costUnder_eval_fibLoop_le`), and the loop meets every
hypothesis of the theorem (`fibLoop_isPPTOn`). This fails if the theorem gains a hypothesis that
this loop cannot meet. Unlike the loops of `CostDCompile`, its state is a pair of binary numbers,
and its step is priced by a multiple of their binary lengths rather than by the length of the
encoded state.
-/

public section

namespace PolyFunFrontierTest.CostDArith

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor PFunctor.StepClass
  Turing.MultiTapeTM PolyFunFrontierTest.CostDLoop
open Cslib.Probability (IsPPTOn)

/-! ## Numbers, pairs and their primitives -/

/-- The ground codes: a number and a pair of numbers. -/
inductive Code : Type
  /-- A number. -/
  | num
  /-- A pair of numbers, as one ground value. -/
  | pair

/-- A number is a natural number, and a pair is a pair of them. -/
abbrev Code.den : Code → Type
  | .num => ℕ
  | .pair => ℕ × ℕ

/-- The arity `num × num` of two numbers. -/
abbrev numPair : FOTy Code := .prod (.base .num) (.base .num)

/-- The step of the Fibonacci recurrence. -/
abbrev fibStep (x : ℕ × ℕ) : ℕ × ℕ := (x.2, x.1 + x.2)

/-- The primitives. -/
inductive Op : FOTy Code → FOTy Code → Type
  /-- The two numbers of a pair code. -/
  | split : Op (.base .pair) numPair
  /-- Addition. -/
  | add : Op numPair (.base .num)
  /-- Truncated subtraction of the second number from the first. -/
  | sub : Op numPair (.base .num)
  /-- Multiplication. -/
  | mul : Op numPair (.base .num)
  /-- The test for zero, left at zero. -/
  | isZero : Op (.base .num) (.sum .unit .unit)
  /-- The step of the Fibonacci recurrence. -/
  | fibStep : Op (.base .pair) (.base .pair)

/-- What each primitive computes. -/
@[expose] def Op.apply : {a b : FOTy Code} → Op a b → a.den Code.den → b.den Code.den
  | _, _, .split, x => x
  | _, _, .add, x => x.1 + x.2
  | _, _, .sub, x => x.1 - x.2
  | _, _, .mul, x => x.1 * x.2
  | _, _, .isZero, x => if x = 0 then .inl PUnit.unit else .inr PUnit.unit
  | _, _, .fibStep, x => CostDArith.fibStep x

/-- Numbers and pairs of numbers, with the primitives `Op`. -/
abbrev arith : Ground.{0} where
  G := Code
  den := Code.den
  Prim := Op
  apply := Op.apply

/-- Numbers in binary, and pairs as the framed first number followed by the second. -/
@[expose] def enc : (g : Code) → g.den ↪ List Bool
  | .num => encNat
  | .pair => encPair encNat encNat

/-- The binary lengths of the two numbers of a pair, added. -/
abbrev pairLength (x : ℕ × ℕ) : ℕ := (encNat x.1).length + (encNat x.2).length

/-- `split` costs the length of the encoded pair, a binary operation `pairLength` of its argument,
the test for zero the binary length of its argument, and the Fibonacci step `k` times
`pairLength`. -/
@[expose] def Op.price (k : ℕ) : {a b : FOTy Code} → Op a b → a.den Code.den → ℕ
  | _, _, .split, x => (encPair encNat encNat x).length
  | _, _, .add, x => pairLength x
  | _, _, .sub, x => pairLength x
  | _, _, .mul, x => pairLength x
  | _, _, .isZero, x => (encNat x).length
  | _, _, .fibStep, x => k * pairLength x

/-- A step at one unit, and a primitive at `Op.price k`. -/
@[expose] def price (k : ℕ) : Price arith ℕ∞ := ⟨1, fun p x => (Op.price k p x : ℕ∞)⟩

/-- The test for zero is polynomial-time: a number is not zero when zero is less than it. -/
theorem isZero_polyTime :
    ComputableInPolyTime (Op.apply Op.isZero) encNat (encSum encUnit encUnit) := by
  have h : ComputableInPolyTime
      (fun x : ℕ => if decide (0 < x) then (Sum.inr PUnit.unit : Unit ⊕ Unit) else
        Sum.inl PUnit.unit) encNat (encSum encUnit encUnit) :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) ComputableInPolyTime.id')
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  convert h using 1
  funext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · simp [Op.apply, hx, hx.ne']

/-- Each primitive is polynomial-time at the binary encodings, by cslib-frontier's `binary_add`,
`binary_sub`, `binary_mul` and `binary_lt'`, for `split` as the identity on the encoded word, and
for the Fibonacci step the second projection paired with `binary_add`. -/
theorem op_polyTime : ∀ {a b : FOTy Code} (p : Op a b),
    ComputableInPolyTime p.apply (encData (B := arith) enc a) (encData (B := arith) enc b)
  | _, _, .split => ComputableInPolyTime.of_eq fun _ => rfl
  | _, _, .add => ComputableInPolyTime.binary_add
  | _, _, .sub => ComputableInPolyTime.binary_sub
  | _, _, .mul => ComputableInPolyTime.binary_mul
  | _, _, .isZero => isZero_polyTime
  | _, _, .fibStep =>
    (ComputableInPolyTime.snd encNat encNat).prod ComputableInPolyTime.binary_add

/-- The result of each primitive is at most a constant longer than its price at `k = 3`: one digit
for a sum, none for `split`, a difference or a product, the tag bit for a test for zero, and two
digits for the Fibonacci step. -/
theorem length_enc_apply_le : ∀ {a b : FOTy Code} (p : Op a b), ∃ c : ℕ, ∀ x : a.den Code.den,
    (encData (B := arith) enc b (p.apply x)).length ≤ p.price 3 x + c
  | _, _, .split => ⟨0, fun _ => Nat.le_add_right _ _⟩
  | _, _, .add => ⟨1, fun x => length_encNat_add_le_add x.1 x.2⟩
  | _, _, .sub => ⟨0, fun x => by
      have := length_encNat_mono (Nat.sub_le x.1 x.2)
      simp only [encData, enc, Op.apply, Op.price, pairLength]
      omega⟩
  | _, _, .mul => ⟨0, fun x => length_encNat_mul_le x.1 x.2⟩
  | _, _, .isZero => ⟨1, fun x => by
      change (encSum encUnit encUnit (if x = 0 then .inl PUnit.unit else .inr PUnit.unit)).length ≤
        (encNat x).length + 1
      rw [length_encSum]
      split <;> simp⟩
  | _, _, .fibStep => ⟨2, fun x => by
      have := length_encNat_add_le_add x.1 x.2
      simp only [encData, enc, Op.apply, fibStep, Op.price, pairLength, length_encPair]
      omega⟩

/-- `length_enc_apply_le` in the form of the price hypothesis of `isPPTOn_den_of_costUnder_le`. -/
theorem price_covers {a b : FOTy Code} (p : Op a b) : ∃ c : ℕ, ∀ x : a.den Code.den,
    ((encData (B := arith) enc b (p.apply x)).length : ℕ∞) ≤ (price 3).prim p x + c :=
  (length_enc_apply_le p).imp fun _ hc x =>
    (Nat.cast_le.mpr (hc x)).trans_eq (Nat.cast_add _ _)

/-- The price hypothesis fails for the Fibonacci step at `price k`, `k ≤ 2`: the frame of the first
number of its result doubles the length of `b`, and no constant covers that beyond the price. -/
theorem not_fibStep_hprimOut {k : ℕ} (hk : k ≤ 2) :
    ¬ ∃ c : ℕ, ∀ x : ℕ × ℕ,
      ((enc .pair (arith.apply Op.fibStep x)).length : ℕ∞) ≤ (price k).prim Op.fibStep x + c := by
  rintro ⟨c, h⟩
  have := h (0, 2 ^ c)
  have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size, Nat.size_zero]
  simp only [price, Op.price, enc, Op.apply, fibStep, length_encPair, zero_add, pairLength,
    length_encNat_two_pow, h0] at this
  norm_cast at this
  have := Nat.mul_le_mul_right (c + 1) hk
  omega

/-- A bound linear in the length of the encoded input pair is polynomial in the length of the
encoded input, counter included: the encoded pair is at most as long as the encoded input. -/
theorem polyBounded_input {f : ℕ × ℕ × ℕ → ℕ} {c : ℕ}
    (hf : ∀ p, f p ≤ c * (encPair encNat encNat p.2).length + c) :
    PolyBounded (fun p => (encPair encNat (enc .pair) p).length) f :=
  (((PolyBounded.const c).mul PolyBounded.self).add (PolyBounded.const c)).mono fun p =>
    (hf p).trans (by
      have : (encPair encNat encNat p.2).length ≤ (encPair encNat (enc .pair) p).length := by
        rw [length_encPair (p := p)]
        simp only [enc]
        omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c this) c)

/-! ## A binary operation on the input pair -/

/-- The operation `op` applied to the two numbers of the input pair, `op (split x)`. The counter is
not read. -/
@[expose] def binTerm (op : Op numPair (.base .num)) :
    Tm (noCalls arith) [.nat, .base .pair] (.base .num) :=
  Tm.prim (B := arith) op (Tm.prim (B := arith) Op.split (Tm.var (.succ .zero)))

/-- `op (split x)` costs the prices of `split` and `op` at the input pair, along any answers of the
calls, of which it makes none. -/
theorem costUnder_eval_binTerm
    {allows : (x : (noCalls arith).toPFunctor.A) → (noCalls arith).toPFunctor.B x → Prop}
    (π : Price arith ℕ∞) (op : Op numPair (.base .num)) (p : ℕ × ℕ × ℕ) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      ((binTerm op).eval π (counterEnv p.1 p.2)) = π.prim Op.split p.2 + π.prim op p.2 := by
  rw [binTerm, Tm.eval_prim, Tm.eval_prim, Tm.eval_var, pure_bind, bind_assoc,
    costUnder_tick_bind, pure_bind, costUnder_tick_bind, FreeM.costUnder_pure, add_zero]
  rfl

/-- Addition, subtraction and multiplication of the two numbers of the input pair, priced by
`pairLength`, meet every hypothesis of `isPPTOn_den_of_costUnder_le` at binary counts, with a step
price of one. -/
theorem binTerm_isPPTOn (op : Op numPair (.base .num)) :
    IsPPTOn (encPair encNat (encPair encNat encNat)) encNat
      fun p : ℕ × ℕ × ℕ => ((binTerm op).den (counterEnv p.1 p.2)).liftM (noHandler arith) :=
  isPPTOn_den_of_costUnder_le (B := arith) (E := noCalls arith) enc isNatRep_encNat
    (noHandler arith) (binTerm op) (.prim _ (.prim _ (.var _))) (fun e => e.elim)
    (fun p _ => op_polyTime p) (price 3) (fun _ => 0) (.inl le_rfl) (fun p _ => price_covers p)
    (fun e => e.elim)
    (bound := fun p => (encPair encNat encNat p.2).length + pairLength p.2)
    (polyBounded_input (c := 2) fun p => by
      simp only [length_encPair, pairLength]
      omega)
    fun p => by
      rw [costUnder_eval_binTerm]
      cases op <;> exact le_of_eq (Nat.cast_add _ _).symm

/-! ## An addition of two computed numbers -/

/-- `let y = split x in add (mul y, sub y)`: the product of the two numbers of the input pair plus
their difference. The counter is not read. -/
@[expose] def mulAddSub : Tm (noCalls arith) [.nat, .base .pair] (.base .num) :=
  Tm.letE (Tm.prim (B := arith) Op.split (Tm.var (.succ .zero)))
    (Tm.prim (B := arith) Op.add
      (Tm.pair (Tm.prim (B := arith) Op.mul (Tm.var .zero))
        (Tm.prim (B := arith) Op.sub (Tm.var .zero))))

theorem mulAddSub_firstOrder : mulAddSub.FirstOrder :=
  .letE numPair.firstOrder_toTy (.prim _ (.var _))
    (.prim _ (.pair (.prim _ (.var _)) (.prim _ (.var _))))

/-- The addition reads the pair of the product and the difference. -/
example : mulAddSub.den (counterEnv 0 (5, 3)) = pure 17 := rfl

/-- The evaluator ticks `split`, the step of the `letE`, the product, the difference, and the
addition at the pair of the two computed numbers. -/
theorem eval_mulAddSub (π : Price arith ℕ∞) (n : ℕ) (x : ℕ × ℕ) :
    mulAddSub.eval π (counterEnv n x) =
      tick (π.prim Op.split x) >>= fun _ => tick π.step >>= fun _ =>
        tick (π.prim Op.mul x) >>= fun _ => tick (π.prim Op.sub x) >>= fun _ =>
          tick (π.prim Op.add (x.1 * x.2, x.1 - x.2)) >>= fun _ =>
            pure (x.1 * x.2 + (x.1 - x.2)) :=
  rfl

/-- At `price 3`, the term costs at most four times the length of the encoded input pair, plus one:
the addition is charged the binary lengths of the product and the difference, which are at most
those of the two numbers and of the first. -/
theorem costUnder_eval_mulAddSub_le
    {allows : (x : (noCalls arith).toPFunctor.A) → (noCalls arith).toPFunctor.B x → Prop}
    (p : ℕ × ℕ × ℕ) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      (mulAddSub.eval (price 3) (counterEnv p.1 p.2)) ≤
        ((4 * (encPair encNat encNat p.2).length + 1 : ℕ) : ℕ∞) := by
  rw [eval_mulAddSub, costUnder_tick_bind, costUnder_tick_bind, costUnder_tick_bind,
    costUnder_tick_bind, costUnder_tick_bind, FreeM.costUnder_pure, add_zero]
  have hmul := length_encNat_mul_le p.2.1 p.2.2
  have hsub := length_encNat_mono (Nat.sub_le p.2.1 p.2.2)
  have hlen := length_encPair (enc₁ := encNat) (enc₂ := encNat) p.2
  change ((((encPair encNat encNat p.2).length : ℕ) : ℕ∞) + (1 + ((pairLength p.2 : ℕ) +
    ((pairLength p.2 : ℕ) + ((pairLength (p.2.1 * p.2.2, p.2.1 - p.2.2) : ℕ) : ℕ∞))))) ≤ _
  norm_cast
  simp only [pairLength] at hmul hsub ⊢
  omega

/-- Adding two computed numbers meets every hypothesis of `isPPTOn_den_of_costUnder_le` at binary
counts. -/
theorem mulAddSub_isPPTOn :
    IsPPTOn (encPair encNat (encPair encNat encNat)) encNat
      fun p : ℕ × ℕ × ℕ => (mulAddSub.den (counterEnv p.1 p.2)).liftM (noHandler arith) :=
  isPPTOn_den_of_costUnder_le (B := arith) (E := noCalls arith) enc isNatRep_encNat
    (noHandler arith) mulAddSub mulAddSub_firstOrder (fun e => e.elim)
    (fun p _ => op_polyTime p) (price 3) (fun _ => 0) (.inl le_rfl) (fun p _ => price_covers p)
    (fun e => e.elim) (bound := fun p => 4 * (encPair encNat encNat p.2).length + 1)
    (polyBounded_input (c := 4) fun p => by omega) costUnder_eval_mulAddSub_le

/-! ## A branch on a test for zero -/

/-- `let y = split x in case (isZero (sub y)) (snd y) (fst y)`: the larger of the two numbers of the
input pair. The counter is not read. -/
@[expose] def maxTerm : Tm (noCalls arith) [.nat, .base .pair] (.base .num) :=
  Tm.letE (Tm.prim (B := arith) Op.split (Tm.var (.succ .zero)))
    (Tm.case (Tm.prim (B := arith) Op.isZero (Tm.prim (B := arith) Op.sub (Tm.var .zero)))
      (Tm.snd (Tm.var (.succ .zero))) (Tm.fst (Tm.var (.succ .zero))))

theorem maxTerm_firstOrder : maxTerm.FirstOrder :=
  .letE numPair.firstOrder_toTy (.prim _ (.var _))
    (.case trivial trivial (.prim _ (.prim _ (.var _))) (.snd (.var _)) (.fst (.var _)))

/-- `case` takes the left branch when the first number is not larger. -/
example : maxTerm.den (counterEnv 0 (3, 5)) = pure 5 := rfl

/-- `case` takes the right branch when the first number is larger. -/
example : maxTerm.den (counterEnv 0 (5, 3)) = pure 5 := rfl

/-- The evaluator ticks `split`, the step of the `letE`, the difference, the test for zero and the
step of the `case`, then takes the branch of the side of the test. -/
theorem eval_maxTerm (π : Price arith ℕ∞) (n : ℕ) (x : ℕ × ℕ) :
    maxTerm.eval π (counterEnv n x) =
      tick (π.prim Op.split x) >>= fun _ => tick π.step >>= fun _ =>
        tick (π.prim Op.sub x) >>= fun _ => tick (π.prim Op.isZero (x.1 - x.2)) >>= fun _ =>
          tick π.step >>= fun _ =>
            Sum.elim (fun _ => pure x.2) (fun _ => pure x.1)
              (Val.ofData (Q := Ticked (noCalls arith).toPFunctor ℕ∞) (.sum .unit .unit)
                (arith.apply Op.isZero (x.1 - x.2))) := by
  rw [maxTerm, Tm.eval_letE]
  simp only [Tm.eval_case]
  rfl

/-- Both branches are free, so the term costs the same on either side of the test. -/
theorem costUnder_eval_maxTerm
    {allows : (x : (noCalls arith).toPFunctor.A) → (noCalls arith).toPFunctor.B x → Prop}
    (π : Price arith ℕ∞) (p : ℕ × ℕ × ℕ) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      (maxTerm.eval π (counterEnv p.1 p.2)) =
      π.prim Op.split p.2 + (π.step + (π.prim Op.sub p.2 +
        (π.prim Op.isZero (p.2.1 - p.2.2) + π.step))) := by
  rw [eval_maxTerm, costUnder_tick_bind, costUnder_tick_bind, costUnder_tick_bind,
    costUnder_tick_bind, costUnder_tick_bind]
  cases arith.apply Op.isZero (p.2.1 - p.2.2) <;>
    simp only [Val.ofData, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      FreeM.costUnder_pure, add_zero]

/-- Branching on a test for zero meets every hypothesis of `isPPTOn_den_of_costUnder_le` at binary
counts. -/
theorem maxTerm_isPPTOn :
    IsPPTOn (encPair encNat (encPair encNat encNat)) encNat
      fun p : ℕ × ℕ × ℕ => (maxTerm.den (counterEnv p.1 p.2)).liftM (noHandler arith) :=
  isPPTOn_den_of_costUnder_le (B := arith) (E := noCalls arith) enc isNatRep_encNat
    (noHandler arith) maxTerm maxTerm_firstOrder (fun e => e.elim)
    (fun p _ => op_polyTime p) (price 3) (fun _ => 0) (.inl le_rfl) (fun p _ => price_covers p)
    (fun e => e.elim) (bound := fun p => 3 * (encPair encNat encNat p.2).length + 2)
    (polyBounded_input (c := 3) fun p => by omega) fun p => by
      rw [costUnder_eval_maxTerm]
      have hsub := length_encNat_mono (Nat.sub_le p.2.1 p.2.2)
      have hlen := length_encPair (enc₁ := encNat) (enc₂ := encNat) p.2
      change ((((encPair encNat encNat p.2).length : ℕ) : ℕ∞) + (1 + ((pairLength p.2 : ℕ) +
        (((encNat (p.2.1 - p.2.2)).length : ℕ) + 1)))) ≤ _
      norm_cast
      simp only [pairLength]
      omega

/-! ## Exponentiation fails the price hypothesis -/

/-- The codes of exponentiation: a number, and a base with an exponent. -/
inductive PowCode : Type
  /-- A number. -/
  | num
  /-- A base and an exponent. -/
  | powArg

/-- A number is a natural number, and a base with an exponent is a pair of them. -/
abbrev PowCode.den : PowCode → Type
  | .num => ℕ
  | .powArg => ℕ × ℕ

/-- The one primitive. -/
inductive PowOp : FOTy PowCode → FOTy PowCode → Type
  /-- A base raised to an exponent. -/
  | pow : PowOp (.base .powArg) (.base .num)

/-- What exponentiation computes. -/
@[expose] def PowOp.apply : {a b : FOTy PowCode} → PowOp a b → a.den PowCode.den → b.den PowCode.den
  | _, _, .pow, x => x.1 ^ x.2

/-- Numbers, and bases with exponents, with exponentiation. -/
abbrev powGround : Ground.{0} where
  G := PowCode
  den := PowCode.den
  Prim := PowOp
  apply := PowOp.apply

/-- Numbers in binary, and a base in binary framed before an exponent in unary. -/
@[expose] def powEnc : (g : PowCode) → g.den ↪ List Bool
  | .num => encNat
  | .powArg => encPair encNat encUnary

/-- Exponentiation costs the binary length of the base and the exponent, which is the length of the
exponent in unary. -/
@[expose] def PowOp.price : {a b : FOTy PowCode} → PowOp a b → a.den PowCode.den → ℕ
  | _, _, .pow, x => (encNat x.1).length + x.2

/-- A step at one unit, and exponentiation at `PowOp.price`. -/
@[expose] def powPrice : Price powGround ℕ∞ := ⟨1, fun p x => (PowOp.price p x : ℕ∞)⟩

/-- Exponentiation of the ground input. The counter is not read. -/
@[expose] def powTerm : Tm (noCalls powGround) [.nat, .base .powArg] (.base .num) :=
  Tm.prim (B := powGround) PowOp.pow (Tm.var (.succ .zero))

/-- Exponentiation of the input costs the binary length of the base and the exponent, along any
answers of the calls, of which it makes none. -/
theorem costUnder_eval_powTerm
    {allows : (x : (noCalls powGround).toPFunctor.A) → (noCalls powGround).toPFunctor.B x → Prop}
    (p : ℕ × ℕ × ℕ) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      (powTerm.eval powPrice (counterEnv p.1 p.2)) =
        (((encNat p.2.1).length + p.2.2 : ℕ) : ℕ∞) := by
  rw [powTerm, Tm.eval_prim, Tm.eval_var, pure_bind, costUnder_tick_bind,
    FreeM.costUnder_pure, add_zero]
  rfl

/-- The cost of exponentiation of the input is at most the length of the input. -/
theorem powTerm_polyBounded :
    PolyBounded (fun p => (encPair encNat (powEnc .powArg) p).length)
      fun p : ℕ × ℕ × ℕ => (encNat p.2.1).length + p.2.2 :=
  PolyBounded.self.mono fun p => by
    simp only [powEnc, length_encPair, encUnary_apply, List.length_replicate]
    omega

/-- The price hypothesis fails for exponentiation at `powPrice`: no constant covers the length of
`a ^ e` beyond the binary length of `a` and the exponent `e`. -/
theorem not_pow_hprimOut :
    ¬ ∃ c : ℕ, ∀ x : ℕ × ℕ, ((powEnc .num (powGround.apply PowOp.pow x)).length : ℕ∞) ≤
      powPrice.prim PowOp.pow x + c := by
  rintro ⟨c, h⟩
  have := h (2 ^ (c + 3), 2)
  simp only [powEnc, PowOp.apply, powPrice, PowOp.price] at this
  norm_cast at this
  rw [← pow_mul, length_encNat_two_pow, length_encNat_two_pow] at this
  omega

example (hout : ∃ c : ℕ, ∀ x : ℕ × ℕ, ((powEnc .num (powGround.apply PowOp.pow x)).length : ℕ∞) ≤
      powPrice.prim PowOp.pow x + c) :
    IsPPTOn (encPair encNat (encPair encNat encUnary)) encNat
      fun p : ℕ × ℕ × ℕ => (powTerm.den (counterEnv p.1 p.2)).liftM (noHandler powGround) :=
  isPPTOn_den_of_costUnder_le (B := powGround) (E := noCalls powGround) powEnc isNatRep_encNat
    (noHandler powGround) powTerm (.prim _ (.var _)) (fun e => e.elim)
    (fun p _ => by cases p; exact ComputableInPolyTime.binary_pow) powPrice (fun _ => 0)
    (.inl le_rfl) (fun p _ => by cases p; exact hout) (fun e => e.elim) powTerm_polyBounded
    fun p => (costUnder_eval_powTerm p).le

/-! ## The Fibonacci loop -/

/-- `iter n (λ s. fibStep s) x`, over the pair code. -/
@[expose] def fibLoop : Tm (noCalls arith) [.nat, .base .pair] (.base .pair) :=
  loop (B := arith) Op.fibStep

/-- After `i` rounds from `x`, each number has at most `pairLength x + i` binary digits. -/
theorem length_iterate_fibStep (x : ℕ × ℕ) : ∀ i : ℕ,
    (encNat (fibStep^[i] x).1).length ≤ pairLength x + i ∧
      (encNat (fibStep^[i] x).2).length ≤ pairLength x + i
  | 0 => by simp only [Function.iterate_zero, id, pairLength]; omega
  | i + 1 => by
    obtain ⟨h₁, h₂⟩ := length_iterate_fibStep x i
    have := Nat.size_add_le_max (fibStep^[i] x).1 (fibStep^[i] x).2
    simp only [← length_encNat_eq_size] at this
    rw [Function.iterate_succ_apply']
    dsimp only
    omega

/-- From `x`, `n` rounds cost at most `n * (1 + 6 * (pairLength x + n))`. -/
theorem costUnder_eval_fibLoop_le
    {allows : (x : (noCalls arith).toPFunctor.A) → (noCalls arith).toPFunctor.B x → Prop}
    (p : ℕ × ℕ × ℕ) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      (fibLoop.eval (price 3) (counterEnv p.1 p.2)) ≤
        ((p.1 * (1 + 6 * (pairLength p.2 + p.1)) : ℕ) : ℕ∞) := by
  rw [fibLoop, costUnder_eval_loop]
  calc ∑ i ∈ Finset.range p.1,
        ((price 3).step + (price 3).prim Op.fibStep ((arith.apply Op.fibStep)^[i] p.2))
      ≤ ∑ _i ∈ Finset.range p.1, ((1 + 6 * (pairLength p.2 + p.1) : ℕ) : ℕ∞) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i < p.1 := Finset.mem_range.mp hi
        obtain ⟨h₁, h₂⟩ := length_iterate_fibStep p.2 i
        have : 1 + 3 * pairLength (fibStep^[i] p.2) ≤ 1 + 6 * (pairLength p.2 + p.1) := by
          dsimp only [pairLength] at h₁ h₂ ⊢
          omega
        change (1 : ℕ∞) + ((3 * pairLength (fibStep^[i] p.2) : ℕ) : ℕ∞) ≤ _
        exact_mod_cast this
    _ = ((p.1 * (1 + 6 * (pairLength p.2 + p.1)) : ℕ) : ℕ∞) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- The Fibonacci loop at unary counts, with the step priced at three times `pairLength`, meets
every hypothesis of `isPPTOn_den_of_costUnder_le`. -/
theorem fibLoop_isPPTOn :
    IsPPTOn (encPair encUnary (encPair encNat encNat)) (encPair encNat encNat)
      fun p : ℕ × ℕ × ℕ => (fibLoop.den (counterEnv p.1 p.2)).liftM (noHandler arith) :=
  isPPTOn_den_of_costUnder_le (B := arith) (E := noCalls arith) enc isNatRep_encUnary
    (noHandler arith) fibLoop (loop_firstOrder _) (fun e => e.elim) (fun p _ => op_polyTime p)
    (price 3) (fun _ => 0) (.inr fun n => (size_encUnary n).ge) (fun p _ => price_covers p)
    (fun e => e.elim) (bound := fun p => p.1 * (1 + 6 * (pairLength p.2 + p.1)))
    ((PolyBounded.self.mono fun p => by
        simp only [enc, length_encPair, encUnary_apply, List.length_replicate]
        omega).mul
      ((PolyBounded.const 1).add ((PolyBounded.const 6).mul (PolyBounded.self.mono fun p => by
        simp only [enc, length_encPair, encUnary_apply, List.length_replicate, pairLength]
        omega))))
    costUnder_eval_fibLoop_le

end PolyFunFrontierTest.CostDArith

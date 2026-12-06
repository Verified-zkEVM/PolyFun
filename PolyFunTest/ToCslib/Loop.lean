/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Control.ForIn
public import ToCslib.Control.Loop.Array
public import ToCslib.Control.Loop.While

/-!
# Canaries for the loop-to-fold layer

Lemmas of `ToCslib.Control.Loop.{Basic,While,Array}` and `ToCslib.Data.{Array,ByteArray}` are
checked on small `Id.run do` programs and concrete containers: folds and congruences whose
hypotheses hold only on the iterated elements, `while` loops as `do` elaborates them, and
read-after-write and size lemmas under `simp`. The `loop_norm` simp set is run on programs as `do`
elaborates them: a range loop, an `if` and a dependent `if` inside a loop, nested loops over a pair
state, and a loop over a byte array. ToCslib's `PureForIn` instances for `Vector` and `ByteArray`
are found from another module, and `decide` evaluates a byte loop.
-/

@[expose] public section

namespace PolyFunTest.ToCslib.Loop

/-!
## Legacy ranges as lists

`simp` decides membership on both sides of a range's exclusive bound. This example fails if
`mem_mk_one_iff` loses `@[simp]`.
-/

example : 3 ∈ [2:5] ∧ 5 ∉ [2:5] := by simp

/-!
## Folds from bodies that yield on the iterated elements

Each lemma turns a loop into a fold when the body yields on every iterated element, even though it
would stop on other inputs. These examples fail if a lemma's hypothesis is strengthened to all
inputs.
-/

/-- A body that is a yield only on the elements of the list. -/
example (xs : List Nat) (h : ∀ a ∈ xs, a < 10) :
    Id.run (forIn xs 0 fun a b => if a < 10 then pure (.yield (b + a)) else pure (.done 0)) =
      xs.foldl (· + ·) 0 :=
  List.idRun_forIn_eq_foldl (· + ·) fun a ha b => by simp [h a ha]

/-- The body divides by the index, which the range keeps positive. -/
example (n : Nat) :
    Id.run (forIn [1:n] 0 fun i acc =>
      if i = 0 then pure (.done 0) else pure (.yield (acc + n / i))) =
      (List.range' 1 (n - 1)).foldl (fun acc i => acc + n / i) 0 :=
  Std.Legacy.Range.idRun_forIn_eq_foldl _ fun i hi _ acc => by simp [Nat.pos_iff_ne_zero.1 hi]

/-- In the monad `Option`, a loop over an array is a fold over `ForIn.toList`. -/
example (xs : Array Nat) (h : ∀ a ∈ xs, a < 10) :
    forIn (m := Option) xs 0 (fun a b => if a < 10 then pure (.yield (b + a)) else pure (.done 0)) =
      pure (xs.toList.foldl (· + ·) 0) := by
  rw [Std.Internal.forIn_eq_pure_foldl_toList xs (· + ·) fun a ha b => by
    simp [h a (by simpa using ha)], Std.Internal.ForIn.toList_array]

/-- A loop over a vector is a fold over its list, through ToCslib's `PureForIn` instance. -/
example (v : Vector Nat 3) (h : ∀ a ∈ v, a < 10) :
    Id.run (forIn v 0 fun a b => if a < 10 then pure (.yield (b + a)) else pure (.done 0)) =
      v.toList.foldl (· + ·) 0 := by
  rw [Std.Internal.idRun_forIn_eq_foldl_toList v (· + ·) fun a ha b => by
    simp [h a (by simpa using ha)], Std.Internal.ForIn.toList_vector]

/-! ## Congruence -/

example (xs : List Nat) (h : ∀ a ∈ xs, a ≠ 0) :
    forIn (m := Id) xs 0 (fun a b => if a = 0 then pure (.done b) else pure (.yield (b + a))) =
      forIn xs 0 fun a b => pure (.yield (b + a)) :=
  List.forIn_congr fun a ha b => by simp [h a ha]

example (n : Nat) :
    forIn (m := Id) [0:n] 0 (fun i b => if i < n then pure (.yield (b + i)) else pure (.done b)) =
      forIn [0:n] 0 fun i b => pure (.yield (b + i)) :=
  Std.Legacy.Range.forIn_congr fun i hi b => by simp [hi.upper]

example (xs : Array Nat) (h : ∀ a ∈ xs, a ≠ 0) :
    forIn (m := Id) xs 0 (fun a b => if a = 0 then pure (.done b) else pure (.yield (b + a))) =
      forIn xs 0 fun a b => pure (.yield (b + a)) :=
  Std.Internal.forIn_congr_toList xs fun a ha b => by
    simp [h a (by simpa using ha)]

/-!
## Concatenation

A loop over `xs ++ ys` splits into two loops when the body yields on `xs`, even if it stops on
`ys`. This example fails if the yield hypothesis of `forIn_append_of_yield` is extended to `ys`.
-/

/-- Add each element until one is at least five. -/
def stopAtFive (a b : Nat) : Id (ForInStep Nat) :=
  if a < 5 then pure (.yield (b + a)) else pure (.done b)

example (ys : List Nat) :
    forIn ([1, 2] ++ ys) 0 stopAtFive =
      forIn [1, 2] 0 stopAtFive >>= fun b => forIn ys b stopAtFive :=
  List.forIn_append_of_yield [1, 2] ys 0 (fun a b => pure (b + a)) fun a ha b => by
    have : a < 5 := by simp at ha; omega
    simp [stopAtFive, this]

/-!
## Folds through a sequence of states

`foldl_range'_eq_of_trace` needs its step equation only below the bound. This example fails if the
bound is dropped from the hypothesis.
-/

example (n : Nat) : (List.range' 0 n).foldl (fun acc x => if x < n then acc + 1 else 0) 0 = n :=
  List.foldl_range'_eq_of_trace _ id 0 n 1 fun i hi => by simp [hi]

/-!
## Normalization

`simp only [loop_norm]` turns `do` loops into folds: a range loop, an `if` and a dependent `if` in
the body, and nested loops over a pair state. Each example fails if a rewrite it needs leaves
`loop_norm`.
-/

/-- Push the indices of a range. -/
def rangeArray (n : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [0:n] do
    a := a.push i
  return a

example (n : Nat) : rangeArray n = (List.range n).foldl (fun a i => a.push i) #[] := by
  simp only [rangeArray, loop_norm]

/-- Sum the even indices of a range, with an `if` in the body. -/
def sumEven (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [2:n] do
    if i % 2 = 0 then s := s + i
  return s

example (n : Nat) :
    sumEven n = (List.range' 2 (n - 2)).foldl (fun s i => if i % 2 = 0 then s + i else s) 0 := by
  simp only [sumEven, loop_norm]

/-- Two nested loops over a pair state: write into an array and count the writes. -/
def fillCount (k n : Nat) : Array Nat × Nat := Id.run do
  let mut a := Array.replicate (k * n) 0
  let mut c := 0
  for i in [0:k] do
    for j in [0:n] do
      a := a.set! (i * n + j) (i + j)
      c := c + 1
  return (a, c)

example (k n : Nat) :
    fillCount k n = (Array.ofFn fun t : Fin (k * n) => t / n + t % n, k * n) := by
  simp only [fillCount, loop_norm]
  refine Prod.ext ?_ ?_
  · simp only [loop_norm]
    exact Array.foldl_foldl_set!_range_eq_ofFn (fun i j => i + j) (by simp)
  · simp only [loop_norm]
    simp [Nat.mul_comm]

/-- Sum the indices of a range that a dependent `if` admits. -/
def sumBelow (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if h : i < n then s := s + (⟨i, h⟩ : Fin n).val
  return s

example (n : Nat) :
    sumBelow n =
      (List.range n).foldl (fun s i => if h : i < n then s + (⟨i, h⟩ : Fin n).val else s) 0 := by
  simp only [sumBelow, loop_norm]

attribute [-loop_norm] dite_pure_yield in
/-- Control: without `dite_pure_yield`, `loop_norm` does not normalize the dependent `if`. -/
example (n : Nat) :
    sumBelow n =
      (List.range n).foldl (fun s i => if h : i < n then s + (⟨i, h⟩ : Fin n).val else s) 0 := by
  fail_if_success (simp only [sumBelow, loop_norm]; done)
  simp only [sumBelow, loop_norm, dite_pure_yield]

/-! ## `while` loops -/

/-- Halve until one remains, counting the steps. -/
def halvings (n : Nat) : Nat × Nat := Id.run do
  let mut x := n
  let mut k := 0
  while x > 1 do
    x := x / 2
    k := k + 1
  return (x, k)

example : halvings 8 = (1, 3) := by
  simp only [halvings, Id.run_bind, Id.run_pure, Prod.eta]
  exact congrArg Id.run (Lean.Loop.forIn_eq_of_trace (n := 3) (fun i => (8 / 2 ^ i, i))
    (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl) rfl)

/-- The final value is at most one, by the measure `x`. -/
example (n : Nat) : (halvings n).1 ≤ 1 := by
  simp only [halvings, Id.run_bind, Id.run_pure]
  apply Lean.Loop.idRun_forIn_of_measure (fun _ => True) (fun s : Nat × Nat => s.1 ≤ 1)
    (fun s : Nat × Nat => s.1) trivial
  intro ⟨x, k⟩ _
  by_cases hx : 1 < x
  · simp only [gt_iff_lt, hx, ↓reduceIte]
    exact ⟨trivial, Nat.div_lt_self (by omega) (by decide)⟩
  · simp only [gt_iff_lt, hx, ↓reduceIte]
    exact Nat.le_of_not_lt hx

/-! ## Arrays -/

example (xs : Array Nat) (i j v : Nat) (h : i ≠ j) : (xs.set! i v)[j]! = xs[j]! := by simp [h]

example (xs : Array Nat) (j v : Nat) (h : j < xs.size) : (xs.push v)[j]! = xs[j]! := by simp [h]

example (xs : Array Nat) (j d v : Nat) (h : j < xs.size) :
    (xs.push v)[j]? = xs[j]? ∧ (xs.push v).getD j d = xs.getD j d := by
  simp [h]

/-!
## Byte arrays

Read-after-write lemmas fire under `simp`, the generic fold lemma finds ToCslib's `PureForIn`
instance for `ByteArray`, `decide` runs a byte loop in increasing order, and `loop_norm` turns a
byte loop into a fold. These examples fail if an attribute or the instance is lost, or if
`ByteArray.forIn` stops reducing.
-/

example (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) (hij : i ≠ j) :
    (b.set! i v)[i]? = some v ∧ (b.set! i v)[j]? = b[j]? := by
  simp [hi, hij]

example (b : ByteArray) (j : Nat) (v : UInt8) (h : j < b.size) :
    (b.push v)[b.size]? = some v ∧ (b.push v)[j]? = b[j]? ∧ (b.push v)[j]! = b[j]! :=
  ⟨ByteArray.getElem?_push_size, ByteArray.getElem?_push_lt h, by simp [h]⟩

/-- In the monad `Option`, a byte loop is a fold over its list, through ToCslib's `PureForIn`
instance for `ByteArray`. -/
example (b : ByteArray) :
    forIn (m := Option) b 0 (fun x s => pure (.yield (s + x.toNat))) =
      pure (b.toList.foldl (fun s x => s + x.toNat) 0) := by
  rw [Std.Internal.forIn_eq_pure_foldl_toList b (fun s x => s + x.toNat) fun _ _ _ => rfl,
    Std.Internal.ForIn.toList_byteArray]

/-- The loop visits the bytes in increasing order. -/
example : Id.run (forIn (⟨#[1, 2, 3]⟩ : ByteArray) [] fun x acc => pure (.yield (x :: acc))) =
    [3, 2, 1] := by
  decide

/-- Sum the bytes; `loop_norm` turns the byte loop into a fold over its list. -/
def byteSum (b : ByteArray) : Nat := Id.run do
  let mut s := 0
  for x in b do
    s := s + x.toNat
  return s

example (b : ByteArray) : byteSum b = b.toList.foldl (fun s x => s + x.toNat) 0 := by
  simp only [byteSum, loop_norm]

/-! ## Fills -/

example (l : List Nat) (a : Array Nat) :
    (l.foldl (fun a x => a.set! (2 * x) x) a).size = a.size := by
  simp

/-!
## Builders

A bit packer written as nested `for` loops normalizes with `loop_norm`, and
`foldl_foldl_push_eq_append` then closes it. This example fails if a range rewrite leaves
`loop_norm` or the lemma stops matching the loop's shape.
-/

/-- A bit packer as nested `for` loops over ranges: for each value, push its low `w` bits. -/
def packBits (vals : Array Nat) (w : Nat) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  for i in [0:vals.size] do
    let v := vals.getD i 0
    for bit in [0:w] do
      acc := acc.push ((v / 2 ^ bit) % 2)
  return acc

example (vals : Array Nat) (w : Nat) :
    packBits vals w = ((List.range vals.size).flatMap fun i =>
      (List.range w).map fun bit => vals.getD i 0 / 2 ^ bit % 2).toArray := by
  simp only [packBits, loop_norm]
  rw [List.foldl_foldl_push_eq_append (List.range vals.size) (fun _ => List.range w)
    (fun i bit => vals.getD i 0 / 2 ^ bit % 2), Array.empty_append]

end PolyFunTest.ToCslib.Loop

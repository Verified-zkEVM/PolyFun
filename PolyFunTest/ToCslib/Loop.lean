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
elaborates them: a range loop, an `if` inside a loop, nested loops over a pair state, and a loop
over a byte array.
-/

@[expose] public section

namespace PolyFunTest.ToCslib.Loop

/-! ## Legacy ranges as lists -/

example : 3 ∈ [2:5] ∧ 5 ∉ [2:5] := by simp

/-! ## Bodies that only yield -/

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

/-! ## Normalization -/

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

/-! ## Byte arrays -/

example (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) (hij : i ≠ j) :
    (b.set! i v)[i]? = some v ∧ (b.set! i v)[j]? = b[j]? := by
  simp [hi, hij]

example (b : ByteArray) (j : Nat) (v : UInt8) (h : j < b.size) :
    (b.push v)[b.size]? = some v ∧ (b.push v)[j]? = b[j]? ∧ (b.push v)[j]! = b[j]! :=
  ⟨ByteArray.getElem?_push_size, ByteArray.getElem?_push_lt h, by simp [h]⟩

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

/-! ## Builders -/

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

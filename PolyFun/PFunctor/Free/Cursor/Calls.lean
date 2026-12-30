/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Two specifications that differ on a set of operations

Two specifications `Φ₀` and `Φ₁` that agree off a set `charged` of operations read a program
differently only at the calls of those operations. This file compares the two readings one call
at a time.

Cut the program before call `k` of the operations in `charged`
(`PFunctor.FreeM.Cursor.atCallOf`), read the run up to the cut by `Φ₀` and the run after the call
by `Φ₁`. Reading the call itself by `Φ₁` gives the program in which the first `k` calls are read by
`Φ₀` and the others by `Φ₁`. Reading the call by `Φ₀` gives the same with `k + 1` calls. So the cut
programs interpolate between the two readings, and no counter in a state is needed to describe
them.

## Main definitions

* `PFunctor.FreeM.Cursor.atCallOf`: the rule that stops before call `n` of a set of operations.
* `PFunctor.FreeM.Path.cutAtCallOf` finds that call in a complete path in one traversal.
* `PFunctor.FreeM.CallsExactly`: every run of a program makes a given number of calls of a set of
  operations.
* `PFunctor.FreeM.wpFoldHead`: the value of a program whose first request is read by one
  specification and whose later requests are read by another.
* `PFunctor.FreeM.wpFoldCut`: the value of a program cut before a call, with one specification
  for the run up to the cut, one for the call at the cut and one for the run after it.
* `PFunctor.FreeM.cutAt`: the program cut before a call, which runs up to the call and returns
  the program that is left.

## Main statements

* `PFunctor.TraceList.occurrences_eq_occurrencesOf`: the calls of one operation are the calls of
  the set that holds only it.
* `PFunctor.FreeM.Cursor.atCall_eq_atCallOf`: the rule that stops before a call of one operation
  is the rule for that set.
* `PFunctor.FreeM.Cursor.mem_support_takeUntil_atCallOf`: a run to call `n` can stop at every cursor
  that stands at such a call.
* `PFunctor.FreeM.wpFoldCut_liftBind_zero`, `PFunctor.FreeM.wpFoldCut_liftBind_succ`,
  `PFunctor.FreeM.wpFoldCut_liftBind_of_not`: the value of a cut, one request at a time.
* `PFunctor.FreeM.cutAt_liftBind_zero`, `PFunctor.FreeM.cutAt_liftBind_succ`,
  `PFunctor.FreeM.cutAt_liftBind_of_not`: the program cut, one request at a time.
* `PFunctor.FreeM.cutAt_bind_id`: a program cut, followed by what is left, is the program.
* `PFunctor.FreeM.wpFoldCut_eq_wpFold_cutAt`: the value of a cut is a fold over the program cut.
* `PFunctor.FreeM.wpFold_add_sum_wpFoldCut`: for a program that calls the operations in `charged`
  at most `q` times, the two readings differ by a sum over `k < q` of the two readings of call
  `k`.
-/

public section

universe uA uB v w

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}

/-- An additive specification distributes over a term plus a finite sum. -/
theorem OpSpec.Additive.apply_add_sum [AddCommMonoid l] {Φ : OpSpec P l} (hΦ : Φ.Additive)
    {ι : Type*} (a : P.A) (s : Finset ι) (g : ι → P.B a → l) (f : P.B a → l) :
    Φ a (fun b => f b + ∑ i ∈ s, g i b) = Φ a f + ∑ i ∈ s, Φ a (g i) := by
  induction s using Finset.cons_induction generalizing f with
  | empty => simp only [Finset.sum_empty, add_zero]
  | cons i s hi ih =>
    simp only [Finset.sum_cons, ← add_assoc]
    rw [ih fun b => f b + g i b, hΦ a]

/-! ## Counting the calls of a set of operations in a trace -/

namespace TraceList

variable (charged : P.A → Prop) [DecidablePred charged]

/-- Number of events of an erased execution trace at the operations in `charged`. -/
@[expose] def occurrencesOf (events : TraceList P) : ℕ :=
  events.toList.countP fun (event : P.Idx) => decide (charged event.1)

/-- The calls of one operation are the calls of the set that holds only it. -/
theorem occurrences_eq_occurrencesOf [DecidableEq P.A] (target : P.A) (events : TraceList P) :
    occurrences target events = occurrencesOf (· = target) events :=
  rfl

@[simp]
theorem occurrencesOf_one : occurrencesOf charged (1 : TraceList P) = 0 :=
  rfl

/-- Counts add under concatenation of traces. -/
@[simp]
theorem occurrencesOf_mul (first second : TraceList P) :
    occurrencesOf charged (first * second) =
      occurrencesOf charged first + occurrencesOf charged second := by
  simp only [occurrencesOf, FreeMonoid.toList_mul, List.countP_append]

/-- Counting after prepending an event tests only its operation. -/
theorem occurrencesOf_of_mul (event : P.Idx) (tail : TraceList P) :
    occurrencesOf charged (FreeMonoid.of event * tail) =
      occurrencesOf charged tail + if charged event.1 then 1 else 0 := by
  simp only [occurrencesOf, FreeMonoid.toList_of_mul, List.countP_cons, decide_eq_true_eq]

/-- Prepending an answer to an operation in `charged` adds one occurrence. -/
theorem occurrencesOf_cons_of_pos {a : P.A} (h : charged a) (answer : P.B a)
    (tail : TraceList P) :
    occurrencesOf charged (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail) =
      occurrencesOf charged tail + 1 :=
  (occurrencesOf_of_mul charged ⟨a, answer⟩ tail).trans (congrArg (_ + ·) (ite_eq_left h))

/-- An answer to an operation outside `charged` does not contribute to the count. -/
theorem occurrencesOf_cons_of_neg {a : P.A} (h : ¬ charged a) (answer : P.B a)
    (tail : TraceList P) :
    occurrencesOf charged (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail) =
      occurrencesOf charged tail :=
  (occurrencesOf_of_mul charged ⟨a, answer⟩ tail).trans (congrArg (_ + ·) (ite_eq_right h))

end TraceList

namespace FreeM

/-! ## The rule that stops before a call of a set of operations -/

namespace Cursor

variable (charged : P.A → Prop) [DecidablePred charged]

/-- The rule that stops before call `n` of the operations in `charged`: the residual program
starts with an operation in `charged`, and the prefix holds `n` calls of such operations. -/
@[expose] def atCallOf (n : ℕ) {program : FreeM P α} (cursor : Cursor program) : Bool :=
  (head? cursor.residual).any (fun a => decide (charged a)) &&
    decide (TraceList.occurrencesOf charged cursor.trace = n)

theorem atCallOf_root_pure (n : ℕ) (x : α) :
    atCallOf charged n (Cursor.root (pure x : FreeM P α)) = false :=
  rfl

theorem atCallOf_root_zero {a : P.A} (h : charged a) (next : P.B a → FreeM P α) :
    atCallOf charged 0 (Cursor.root (FreeM.liftBind a next)) = true := by
  change (decide (charged a) && decide (0 = 0)) = true
  simp [h]

theorem atCallOf_root_succ (n : ℕ) (a : P.A) (next : P.B a → FreeM P α) :
    atCallOf charged (n + 1) (Cursor.root (FreeM.liftBind a next)) = false := by
  change (decide (charged a) && decide (0 = n + 1)) = false
  simp

theorem atCallOf_root_of_not {a : P.A} (h : ¬ charged a) (n : ℕ) (next : P.B a → FreeM P α) :
    atCallOf charged n (Cursor.root (FreeM.liftBind a next)) = false := by
  change (decide (charged a) && decide (0 = n)) = false
  simp [h]

/-- Below an answer to an operation in `charged`, call `n + 1` of the node is call `n` of the
subtree. -/
theorem atCallOf_down_succ {a : P.A} (h : charged a) {next : P.B a → FreeM P α} (n : ℕ)
    (answer : P.B a) (cursor : Cursor (next answer)) :
    atCallOf charged (n + 1) (Cursor.down answer cursor) = atCallOf charged n cursor := by
  change ((head? cursor.residual).any (fun a => decide (charged a)) &&
    decide (TraceList.occurrencesOf charged
      (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * cursor.trace) = n + 1)) = _
  rw [TraceList.occurrencesOf_cons_of_pos charged h]
  exact congrArg (_ && ·) (decide_eq_decide.2 Nat.succ_inj)

/-- Below an answer to an operation outside `charged`, the calls keep their indices. -/
theorem atCallOf_down_of_not {a : P.A} (h : ¬ charged a) {next : P.B a → FreeM P α} (n : ℕ)
    (answer : P.B a) (cursor : Cursor (next answer)) :
    atCallOf charged n (Cursor.down answer cursor) = atCallOf charged n cursor := by
  change ((head? cursor.residual).any (fun a => decide (charged a)) &&
    decide (TraceList.occurrencesOf charged
      (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * cursor.trace) = n)) = _
  rw [TraceList.occurrencesOf_cons_of_neg charged h]
  rfl

/-- Below an answer to an operation in `charged`, the trace holds one more call. -/
theorem occurrencesOf_trace_down_of_pos {a : P.A} (h : charged a) {next : P.B a → FreeM P α}
    (answer : P.B a) (cursor : Cursor (next answer)) :
    TraceList.occurrencesOf charged (Cursor.down answer cursor).trace =
      TraceList.occurrencesOf charged cursor.trace + 1 :=
  TraceList.occurrencesOf_cons_of_pos charged h answer cursor.trace

/-- Below an answer to an operation outside `charged`, the trace holds the same calls. -/
theorem occurrencesOf_trace_down_of_not {a : P.A} (h : ¬ charged a) {next : P.B a → FreeM P α}
    (answer : P.B a) (cursor : Cursor (next answer)) :
    TraceList.occurrencesOf charged (Cursor.down answer cursor).trace =
      TraceList.occurrencesOf charged cursor.trace :=
  TraceList.occurrencesOf_cons_of_neg charged h answer cursor.trace

/-- A run to call `n` of the operations in `charged` can stop at every cursor that stands at such
a call: no earlier cursor on the way stands at call `n`. -/
theorem mem_support_takeUntil_atCallOf {x : FreeM P α} {n : ℕ} {c : Cursor x}
    (hc : atCallOf charged n c = true) :
    c ∈ MonadAttach.support (takeUntil x (atCallOf charged n)) := by
  refine mem_support_takeUntil_iff.2 ⟨Or.inl hc, ?_⟩
  rintro ⟨r, s⟩ e rfl hd
  simp only [atCallOf, Bool.and_eq_true, decide_eq_true_eq] at hc hd
  obtain ⟨hhead, hd⟩ := hd
  cases r with
  | pure _ => cases hhead
  | liftBind a next =>
    have ha : charged a := of_decide_eq_true hhead
    revert e
    refine forall_liftBind_iff.2 ⟨fun _ => (comp_root _).symm, fun b e he => ?_⟩
    have hlt := occurrencesOf_trace_down_of_pos charged ha b e
    have hc := he.2
    rw [trace_comp, TraceList.occurrencesOf_mul, hd, hlt] at hc
    omega

end Cursor

/-- The rule that stops before call `n` of one operation is the rule for the set that holds only
it. -/
theorem Cursor.atCall_eq_atCallOf [DecidableEq P.A] (target : P.A) (n : ℕ) {x : FreeM P α} :
    Cursor.atCall target n (program := x) = Cursor.atCallOf (· = target) n := by
  funext cursor
  rw [Cursor.atCall, Cursor.atCallOf, TraceList.occurrences_eq_occurrencesOf, Bool.decide_and]
  cases head? cursor.residual <;> simp

namespace Path

variable (charged : P.A → Prop) [DecidablePred charged]

/-- Cut a path just before the zero-based `n`th charged call, or at the end if there are
too few such calls. Carrying the remaining count avoids rescanning the prefix. -/
@[expose] def cutAtCallOf : (program : FreeM P α) → ℕ → Path program → Pointed program
  | .pure x, _, p => ⟨Cursor.root (FreeM.pure x), p⟩
  | .liftBind a next, n, ⟨b, p⟩ =>
    if charged a then
      match n with
      | 0 => ⟨Cursor.root (FreeM.liftBind a next), (⟨b, p⟩ : Path (FreeM.liftBind a next))⟩
      | k + 1 => (cutAtCallOf (next b) k p).down b
    else (cutAtCallOf (next b) n p).down b

/-- The single traversal returns the same cursor and suffix as the stopping rule. -/
theorem cutAtCallOf_eq_cut (program : FreeM P α) (n : ℕ) (p : Path program) :
    cutAtCallOf charged program n p = cut program (Cursor.atCallOf charged n) p := by
  induction program using FreeM.rec generalizing n with
  | pure => rfl
  | liftBind a next ih =>
    obtain ⟨b, p⟩ := p
    by_cases h : charged a
    · cases n with
      | zero =>
        rw [cutAtCallOf, ite_eq_left h, cut_of_stop (Cursor.atCallOf_root_zero charged h next)]
      | succ n =>
        rw [cutAtCallOf, ite_eq_left h,
          cut_of_not_stop (Cursor.atCallOf_root_succ charged n a next)]
        simp only [ih, Cursor.atCallOf_down_succ charged h]
    · rw [cut_of_not_stop (Cursor.atCallOf_root_of_not charged h n next)]
      cases n <;> simp only [cutAtCallOf, ite_eq_right h, ih, Cursor.atCallOf_down_of_not charged h]

/-- Counting only one operation implements the stopping rule for that operation. -/
theorem cutAtCallOf_eq_cut_atCall [DecidableEq P.A] (target : P.A) (program : FreeM P α)
    (n : ℕ) (p : Path program) :
    cutAtCallOf (· = target) program n p = cut program (Cursor.atCall target n) p := by
  rw [Cursor.atCall_eq_atCallOf, cutAtCallOf_eq_cut]

end Path

/-! ## Programs that make a fixed number of calls -/

/-- Every run of the program makes exactly `n` calls of the operations in `charged`. -/
inductive CallsExactly (charged : P.A → Prop) : FreeM P α → ℕ → Prop
  | /-- A finished program makes no call. -/
    pure (x : α) : CallsExactly charged (FreeM.pure x) 0
  | /-- A call of an operation in `charged` adds one to the count of every continuation. -/
    charged {a : P.A} (h : charged a) {next : P.B a → FreeM P α} {n : ℕ}
      (hnext : ∀ b, CallsExactly charged (next b) n) :
      CallsExactly charged (FreeM.liftBind a next) (n + 1)
  | /-- A call of any other operation leaves the count of the continuations. -/
    other {a : P.A} (h : ¬ charged a) {next : P.B a → FreeM P α} {n : ℕ}
      (hnext : ∀ b, CallsExactly charged (next b) n) :
      CallsExactly charged (FreeM.liftBind a next) n

namespace CallsExactly

variable {charged : P.A → Prop}

/-- A sequence makes the calls of its first part and then those of its second part. -/
theorem bind {β : Type*} {y : FreeM P β} {n : ℕ} (hy : CallsExactly charged y n)
    {f : β → FreeM P α} {m : ℕ} (hf : ∀ b, CallsExactly charged (f b) m) :
    CallsExactly charged (y.bind f) (m + n) := by
  induction hy with
  | pure x => exact hf x
  | charged h _ ih => exact .charged h ih
  | other h _ ih => exact .other h ih

/-- Changing the result of a program does not change its calls. -/
theorem map {β : Type*} {y : FreeM P β} {n : ℕ} (hy : CallsExactly charged y n) (f : β → α) :
    CallsExactly charged (FreeM.map f y) n := by
  induction hy with
  | pure x => exact .pure (f x)
  | charged h _ ih => exact .charged h ih
  | other h _ ih => exact .other h ih

end CallsExactly

/-! ## The value of a program whose first request is read apart -/

/-- The value of a program whose first request is read by `Ψ` and whose later requests are read
by `Φ`. -/
@[expose] def wpFoldHead (Ψ Φ : OpSpec P l) : FreeM P α → (α → l) → l
  | .pure x, post => post x
  | .liftBind a next, post => Ψ a fun b => wpFold Φ (next b) post

@[simp]
theorem wpFoldHead_pure (Ψ Φ : OpSpec P l) (x : α) (post : α → l) :
    wpFoldHead Ψ Φ (pure x : FreeM P α) post = post x :=
  rfl

theorem wpFoldHead_liftBind (Ψ Φ : OpSpec P l) (a : P.A) (next : P.B a → FreeM P α)
    (post : α → l) :
    wpFoldHead Ψ Φ (FreeM.liftBind a next) post = Ψ a fun b => wpFold Φ (next b) post :=
  rfl

/-- Reading the first request by the specification that reads the rest is the fold. -/
theorem wpFoldHead_self (Φ : OpSpec P l) : (x : FreeM P α) → (post : α → l) →
    wpFoldHead Φ Φ x post = wpFold Φ x post
  | .pure _, _ => rfl
  | .liftBind _ _, _ => rfl

/-- The fold over a run that does not stop at its first request reads that request and goes on
below each answer. -/
theorem wpFold_takeUntil_liftBind_of_not_stop (Φ : OpSpec P l) {a : P.A}
    {next : P.B a → FreeM P α} {stop : Cursor (FreeM.liftBind a next) → Bool}
    (h : stop (Cursor.root (FreeM.liftBind a next)) = false)
    (post : Cursor (FreeM.liftBind a next) → l) :
    wpFold Φ (takeUntil (FreeM.liftBind a next) stop) post =
      Φ a fun b => wpFold Φ (takeUntil (next b) fun cursor => stop (Cursor.down b cursor))
        fun cursor => post (Cursor.down b cursor) := by
  rw [takeUntil_liftBind_of_not_stop h, wpFold_liftBind]
  exact congrArg (Φ a) (funext fun b => wpFold_map' Φ _ _ _)

/-! ## The value of a program cut before a call -/

section Cut

variable (Φ₀ Ψ Φ₁ : OpSpec P l) {charged : P.A → Prop} [DecidablePred charged]

variable (charged) in
/-- The value of a program cut before call `k` of the operations in `charged`: `Φ₀` reads the run
up to the cut, `Ψ` reads the call at the cut and `Φ₁` reads the run after it. A run that ends
before the cut is read by `Φ₀` alone. -/
@[expose] def wpFoldCut (k : ℕ) (x : FreeM P α) (post : α → l) : l :=
  wpFold Φ₀ (takeUntil x (Cursor.atCallOf charged k)) fun cursor =>
    wpFoldHead Ψ Φ₁ cursor.residual post

variable (charged) in
/-- The value of a cut is the fold over the run to the cut of the value of what is left there. -/
theorem wpFoldCut_eq_wpFold_takeUntil (k : ℕ) (x : FreeM P α) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k x post =
      wpFold Φ₀ (takeUntil x (Cursor.atCallOf charged k)) fun cursor =>
        wpFoldHead Ψ Φ₁ cursor.residual post :=
  rfl

variable (charged) in
@[simp]
theorem wpFoldCut_pure (k : ℕ) (r : α) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k (pure r : FreeM P α) post = post r :=
  rfl

/-- A cut before call `0` at a call of an operation in `charged` reads that call by `Ψ` and the
rest by `Φ₁`. -/
theorem wpFoldCut_liftBind_zero {a : P.A} (h : charged a) (next : P.B a → FreeM P α)
    (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged 0 (FreeM.liftBind a next) post =
      Ψ a fun b => wpFold Φ₁ (next b) post := by
  rw [wpFoldCut, takeUntil_liftBind_of_stop (Cursor.atCallOf_root_zero charged h next)]
  rfl

/-- A cut before call `k + 1` passes a call of an operation in `charged`, which `Φ₀` reads, and
goes on to call `k` of each continuation. -/
theorem wpFoldCut_liftBind_succ {a : P.A} (h : charged a) (k : ℕ) (next : P.B a → FreeM P α)
    (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged (k + 1) (FreeM.liftBind a next) post =
      Φ₀ a fun b => wpFoldCut Φ₀ Ψ Φ₁ charged k (next b) post := by
  rw [wpFoldCut,
    wpFold_takeUntil_liftBind_of_not_stop Φ₀ (Cursor.atCallOf_root_succ charged k a next)]
  simp only [Cursor.atCallOf_down_succ charged h, Cursor.residual_down]
  rfl

/-- A cut passes a call of an operation outside `charged`, which `Φ₀` reads, and keeps its
index. -/
theorem wpFoldCut_liftBind_of_not {a : P.A} (h : ¬ charged a) (k : ℕ)
    (next : P.B a → FreeM P α) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.liftBind a next) post =
      Φ₀ a fun b => wpFoldCut Φ₀ Ψ Φ₁ charged k (next b) post := by
  rw [wpFoldCut,
    wpFold_takeUntil_liftBind_of_not_stop Φ₀ (Cursor.atCallOf_root_of_not charged h k next)]
  simp only [Cursor.atCallOf_down_of_not charged h, Cursor.residual_down]
  rfl

/-- Changing the result of a program changes the value of a cut only through `post`. -/
theorem wpFoldCut_map {β : Type*} (f : α → β) (k : ℕ) (x : FreeM P α) (post : β → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.map f x) post =
      wpFoldCut Φ₀ Ψ Φ₁ charged k x fun a => post (f a) := by
  induction x using FreeM.rec generalizing k with
  | pure r => rfl
  | liftBind a next ih =>
    change wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.liftBind a fun b => FreeM.map f (next b)) post = _
    by_cases hc : charged a
    · cases k with
      | zero =>
        rw [wpFoldCut_liftBind_zero _ _ _ hc, wpFoldCut_liftBind_zero _ _ _ hc]
        exact congrArg (Ψ a) (funext fun b => wpFold_map' Φ₁ f (next b) post)
      | succ k =>
        rw [wpFoldCut_liftBind_succ _ _ _ hc, wpFoldCut_liftBind_succ _ _ _ hc]
        exact congrArg (Φ₀ a) (funext fun b => ih b k)
    · rw [wpFoldCut_liftBind_of_not _ _ _ hc, wpFoldCut_liftBind_of_not _ _ _ hc]
      exact congrArg (Φ₀ a) (funext fun b => ih b k)

end Cut

/-! ## A program cut before a call -/

section CutAt

variable (charged : P.A → Prop) [DecidablePred charged]

/-- The program cut before call `k` of the operations in `charged`: it runs `x` up to that call
and returns the program that is left, which starts with that call. A run that ends before the cut
returns its result as a program. -/
@[expose] def cutAt (k : ℕ) (x : FreeM P α) : FreeM P (FreeM P α) :=
  FreeM.map Cursor.residual (takeUntil x (Cursor.atCallOf charged k))

@[simp]
theorem cutAt_pure (k : ℕ) (r : α) : cutAt charged k (pure r : FreeM P α) = pure (pure r) :=
  rfl

/-- A program cut, followed by what is left, is the program. -/
theorem cutAt_bind_id (k : ℕ) (x : FreeM P α) : (cutAt charged k x).bind id = x := by
  rw [cutAt, FreeM.bind_map]
  exact takeUntil_bind_residual x _

variable {charged}

/-- A program cut before call `0` at a call of an operation in `charged` returns the program. -/
theorem cutAt_liftBind_zero {a : P.A} (h : charged a) (next : P.B a → FreeM P α) :
    cutAt charged 0 (FreeM.liftBind a next) = pure (FreeM.liftBind a next) := by
  rw [cutAt, takeUntil_liftBind_of_stop (Cursor.atCallOf_root_zero charged h next)]
  rfl

/-- A program cut before call `k + 1` passes a call of an operation in `charged` and goes on to
call `k` of each continuation. -/
theorem cutAt_liftBind_succ {a : P.A} (h : charged a) (k : ℕ) (next : P.B a → FreeM P α) :
    cutAt charged (k + 1) (FreeM.liftBind a next) =
      FreeM.liftBind a fun b => cutAt charged k (next b) := by
  rw [cutAt, takeUntil_liftBind_of_not_stop (Cursor.atCallOf_root_succ charged k a next),
    FreeM.map_liftBind]
  refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
  rw [FreeM.map_map]
  simp only [Function.comp_def, Cursor.atCallOf_down_succ charged h, Cursor.residual_down]
  rfl

/-- A program cut passes a call of an operation outside `charged` and keeps its index. -/
theorem cutAt_liftBind_of_not {a : P.A} (h : ¬ charged a) (k : ℕ) (next : P.B a → FreeM P α) :
    cutAt charged k (FreeM.liftBind a next) =
      FreeM.liftBind a fun b => cutAt charged k (next b) := by
  rw [cutAt, takeUntil_liftBind_of_not_stop (Cursor.atCallOf_root_of_not charged h k next),
    FreeM.map_liftBind]
  refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
  rw [FreeM.map_map]
  simp only [Function.comp_def, Cursor.atCallOf_down_of_not charged h, Cursor.residual_down]
  rfl

variable (charged) in
/-- The value of a cut is the fold, over the program cut there, of the value of what is left,
cut before its first call. -/
theorem wpFoldCut_eq_wpFold_cutAt (Φ₀ Ψ Φ₁ : OpSpec P l) (k : ℕ) (x : FreeM P α)
    (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k x post =
      wpFold Φ₀ (cutAt charged k x) fun rest => wpFoldCut Φ₀ Ψ Φ₁ charged 0 rest post := by
  induction x using FreeM.rec generalizing k with
  | pure r => rfl
  | liftBind a next ih =>
    by_cases hc : charged a
    · cases k with
      | zero =>
        rw [cutAt_liftBind_zero hc]
        rfl
      | succ k =>
        rw [wpFoldCut_liftBind_succ _ _ _ hc, cutAt_liftBind_succ hc, wpFold_liftBind]
        exact congrArg (Φ₀ a) (funext fun b => ih b k)
    · rw [wpFoldCut_liftBind_of_not _ _ _ hc, cutAt_liftBind_of_not hc, wpFold_liftBind]
      exact congrArg (Φ₀ a) (funext fun b => ih b k)

end CutAt

/-! ## The sum over the calls of a set of operations -/

/-- Two specifications that agree off the operations in `charged` differ by a sum over the calls
of those operations. Summand `k` cuts the program before call `k`, reads the run up to the cut by
`Φ₀` and the run after the call by `Φ₁`. On the left the call is read by `Φ₀`, and on the right
by `Φ₁`. -/
theorem wpFold_add_sum_wpFoldCut [AddCommMonoid l] {Φ₀ : OpSpec P l}
    (hΦ₀ : Φ₀.Additive) (Φ₁ : OpSpec P l) (charged : P.A → Prop) [DecidablePred charged]
    (hagree : ∀ a, ¬ charged a → Φ₁ a = Φ₀ a) (post : α → l) (x : FreeM P α) (q : ℕ)
    (h : IsRollBound x q (fun a budget => ¬ charged a ∨ 0 < budget)
      fun a budget => if charged a then budget - 1 else budget) :
    wpFold Φ₁ x post + ∑ k ∈ Finset.range q, wpFoldCut Φ₀ Φ₀ Φ₁ charged k x post =
      wpFold Φ₀ x post + ∑ k ∈ Finset.range q, wpFoldCut Φ₀ Φ₁ Φ₁ charged k x post := by
  induction x using FreeM.rec generalizing q with
  | pure r => rfl
  | liftBind a next ih =>
    rw [isRollBound_liftBind_iff] at h
    -- the two readings below the first request, summed over the cuts
    have key : ∀ q' : ℕ, (∀ b, IsRollBound (next b) q' (fun a budget => ¬ charged a ∨ 0 < budget)
          fun a budget => if charged a then budget - 1 else budget) →
        Φ₀ a (fun b => wpFold Φ₁ (next b) post) + ∑ k ∈ Finset.range q',
            Φ₀ a (fun b => wpFoldCut Φ₀ Φ₀ Φ₁ charged k (next b) post) =
          Φ₀ a (fun b => wpFold Φ₀ (next b) post) + ∑ k ∈ Finset.range q',
            Φ₀ a (fun b => wpFoldCut Φ₀ Φ₁ Φ₁ charged k (next b) post) := fun q' hq' => by
      rw [← hΦ₀.apply_add_sum, ← hΦ₀.apply_add_sum]
      exact congrArg (Φ₀ a) (funext fun b => ih b q' (hq' b))
    by_cases hc : charged a
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 :=
        Nat.exists_eq_succ_of_ne_zero (h.1.resolve_left (not_not_intro hc)).ne'
      rw [Finset.sum_range_succ', Finset.sum_range_succ', wpFoldCut_liftBind_zero _ _ _ hc,
        wpFoldCut_liftBind_zero _ _ _ hc]
      simp only [wpFoldCut_liftBind_succ _ _ _ hc, wpFold_liftBind]
      rw [add_comm (∑ k ∈ Finset.range q, _) (Φ₀ a _),
        key q fun b => by simpa only [hc, ↓reduceIte, Nat.add_sub_cancel] using h.2 b,
        add_left_comm, add_comm (Φ₁ a _)]
    · simp only [wpFoldCut_liftBind_of_not _ _ _ hc, wpFold_liftBind, hagree a hc]
      exact key q fun b => by simpa only [hc, ↓reduceIte] using h.2 b

end FreeM

end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Calls
public import PolyFun.PFunctor.Free.WP.StatePullback

/-!
# Cuts of a sequence and of a handled program

`PFunctor.FreeM.wpFoldCut` is the value of a program cut before call `k` of a set of operations.
This file says where that cut falls when the program is built from parts.

For a sequence `y.bind f`, the cut falls in the first part or after it. If it falls in `y`, the
value is the cut of `y`, and the specification for the run after the cut reads `f`. If it falls
after `y`, the specification for the run up to the cut reads `y`, and the cut moves into `f` with
the calls of `y` taken off its index.

For a program run through a handler, a call of the program is a program of the handler. When the
handler makes one call of the charged operations of its target for each charged operation of its
source, and none for the others, call `k` of the handled program falls inside the handler's
program for call `k` of the source program. The cut of the handled program is then the cut of the
source program, read by the pullbacks of the three specifications, where the call at the cut is
read by the cut of its handler.

## Main definitions

* `PFunctor.OpSpec.pullbackCut`, `PFunctor.OpSpec.statePullbackCut`: the specification of a
  source operation by the value of its handler's program cut before its first charged call.

## Main statements

* `PFunctor.FreeM.wpFoldCut_bind`: the cut of a sequence, with no assumption on its parts.
* `PFunctor.FreeM.wpFoldCut_bind_of_le`, `PFunctor.FreeM.wpFoldCut_bind_of_lt`: the two cases
  for a first part that makes a fixed number of charged calls.
* `PFunctor.FreeM.CallsExactly.liftM`: a handler that keeps the number of charged calls of each
  operation keeps the number of charged calls of a program.
* `PFunctor.FreeM.wpFoldCut_liftM`, `PFunctor.FreeM.wpFoldCut_run_liftM`: the cut of a program
  run through a handler, without and with a state.
* `PFunctor.FreeM.cutAt_bind_of_le`, `PFunctor.FreeM.cutAt_bind_of_lt`,
  `PFunctor.FreeM.cutAt_liftM`, `PFunctor.FreeM.cutAt_run_liftM`: the same statements for the
  program cut `PFunctor.FreeM.cutAt`, which returns what is left of the program.
-/

public section

universe uA uB uA₂ uB₂ v v' w

namespace PFunctor

namespace FreeM

/-! ## The cut of a sequence -/

section Bind

variable {P : PFunctor.{uA, uB}} {l : Type w} {α : Type v} {β : Type v'}
  (Φ₀ Ψ Φ₁ : OpSpec P l) {charged : P.A → Prop} [DecidablePred charged]

/-- The cut of a sequence: run the first part to the cut, then cut what is left of it, followed
by the second part, before the call that is left of the index. -/
theorem wpFoldCut_bind (y : FreeM P β) (f : β → FreeM P α) (k : ℕ) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k (y.bind f) post =
      wpFold Φ₀ (takeUntil y (Cursor.atCallOf charged k)) fun cursor =>
        wpFoldCut Φ₀ Ψ Φ₁ charged (k - TraceList.occurrencesOf charged cursor.trace)
          (cursor.residual.bind f) post := by
  induction y using FreeM.rec generalizing k with
  | pure r => rfl
  | liftBind a next ih =>
    by_cases hc : charged a
    · cases k with
      | zero =>
        rw [takeUntil_liftBind_of_stop (Cursor.atCallOf_root_zero charged hc next)]
        rfl
      | succ k =>
        rw [wpFold_takeUntil_liftBind_of_not_stop Φ₀
          (Cursor.atCallOf_root_succ charged k a next)]
        change wpFoldCut Φ₀ Ψ Φ₁ charged (k + 1)
          (FreeM.liftBind a fun b => (next b).bind f) post = _
        rw [wpFoldCut_liftBind_succ _ _ _ hc]
        refine congrArg (Φ₀ a) (funext fun b => ?_)
        rw [ih b k]
        simp only [Cursor.atCallOf_down_succ charged hc, Cursor.residual_down,
          Cursor.occurrencesOf_trace_down_of_pos charged hc, Nat.add_sub_add_right]
    · rw [wpFold_takeUntil_liftBind_of_not_stop Φ₀
        (Cursor.atCallOf_root_of_not charged hc k next)]
      change wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.liftBind a fun b => (next b).bind f) post = _
      rw [wpFoldCut_liftBind_of_not _ _ _ hc]
      refine congrArg (Φ₀ a) (funext fun b => ?_)
      rw [ih b k]
      simp only [Cursor.atCallOf_down_of_not charged hc, Cursor.residual_down,
        Cursor.occurrencesOf_trace_down_of_not charged hc]

/-- A cut that falls after the first part of a sequence passes it: `Φ₀` reads the first part, and
the cut of the second part loses the calls made in the first. -/
theorem wpFoldCut_bind_of_le {y : FreeM P β} {n : ℕ} (hy : CallsExactly charged y n)
    (f : β → FreeM P α) {k : ℕ} (hk : n ≤ k) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k (y.bind f) post =
      wpFold Φ₀ y fun b => wpFoldCut Φ₀ Ψ Φ₁ charged (k - n) (f b) post := by
  induction hy generalizing k with
  | pure x => rfl
  | @charged a h next n _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    change wpFoldCut Φ₀ Ψ Φ₁ charged (k + 1) (FreeM.liftBind a fun b => (next b).bind f) post = _
    rw [wpFoldCut_liftBind_succ _ _ _ h, wpFold_liftBind, Nat.add_sub_add_right]
    exact congrArg (Φ₀ a) (funext fun b => ih b (Nat.le_of_succ_le_succ hk))
  | @other a h next n _ ih =>
    change wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.liftBind a fun b => (next b).bind f) post = _
    rw [wpFoldCut_liftBind_of_not _ _ _ h, wpFold_liftBind]
    exact congrArg (Φ₀ a) (funext fun b => ih b hk)

/-- A cut that falls inside the first part of a sequence is a cut of the first part, and `Φ₁`
reads the second part. -/
theorem wpFoldCut_bind_of_lt {y : FreeM P β} {n : ℕ} (hy : CallsExactly charged y n)
    (f : β → FreeM P α) {k : ℕ} (hk : k < n) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ charged k (y.bind f) post =
      wpFoldCut Φ₀ Ψ Φ₁ charged k y fun b => wpFold Φ₁ (f b) post := by
  induction hy generalizing k with
  | pure x => exact absurd hk (Nat.not_lt_zero k)
  | @charged a h next n _ ih =>
    change wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.liftBind a fun b => (next b).bind f) post = _
    cases k with
    | zero =>
      rw [wpFoldCut_liftBind_zero _ _ _ h, wpFoldCut_liftBind_zero _ _ _ h]
      exact congrArg (Ψ a) (funext fun b => wpFold_bind' Φ₁ (next b) f post)
    | succ k =>
      rw [wpFoldCut_liftBind_succ _ _ _ h, wpFoldCut_liftBind_succ _ _ _ h]
      exact congrArg (Φ₀ a) (funext fun b => ih b (Nat.lt_of_succ_lt_succ hk))
  | @other a h next n _ ih =>
    change wpFoldCut Φ₀ Ψ Φ₁ charged k (FreeM.liftBind a fun b => (next b).bind f) post = _
    rw [wpFoldCut_liftBind_of_not _ _ _ h, wpFoldCut_liftBind_of_not _ _ _ h]
    exact congrArg (Φ₀ a) (funext fun b => ih b hk)

end Bind

/-! ## The program cut of a sequence -/

section BindProgram

variable {P : PFunctor.{uA, uB}} {α : Type v} {β : Type v'} {charged : P.A → Prop}
  [DecidablePred charged]

/-- A program cut that falls after the first part of a sequence runs the first part and cuts the
second, with the calls of the first part taken off its index. -/
theorem cutAt_bind_of_le {y : FreeM P β} {n : ℕ} (hy : CallsExactly charged y n)
    (f : β → FreeM P α) {k : ℕ} (hk : n ≤ k) :
    cutAt charged k (y.bind f) = y.bind fun b => cutAt charged (k - n) (f b) := by
  induction hy generalizing k with
  | pure x => rfl
  | @charged a h next n _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    change cutAt charged (k + 1) (FreeM.liftBind a fun b => (next b).bind f) =
      FreeM.liftBind a fun b => (next b).bind fun b' => cutAt charged (k + 1 - (n + 1)) (f b')
    rw [cutAt_liftBind_succ h, Nat.add_sub_add_right]
    exact congrArg (FreeM.liftBind a) (funext fun b => ih b (Nat.le_of_succ_le_succ hk))
  | @other a h next n _ ih =>
    change cutAt charged k (FreeM.liftBind a fun b => (next b).bind f) =
      FreeM.liftBind a fun b => (next b).bind fun b' => cutAt charged (k - n) (f b')
    rw [cutAt_liftBind_of_not h]
    exact congrArg (FreeM.liftBind a) (funext fun b => ih b hk)

/-- A program cut that falls inside the first part of a sequence is the cut of the first part,
and the second part follows what is left. -/
theorem cutAt_bind_of_lt {y : FreeM P β} {n : ℕ} (hy : CallsExactly charged y n)
    (f : β → FreeM P α) {k : ℕ} (hk : k < n) :
    cutAt charged k (y.bind f) = FreeM.map (fun rest => rest.bind f) (cutAt charged k y) := by
  induction hy generalizing k with
  | pure x => exact absurd hk (Nat.not_lt_zero k)
  | @charged a h next n _ ih =>
    change cutAt charged k (FreeM.liftBind a fun b => (next b).bind f) = _
    cases k with
    | zero =>
      rw [cutAt_liftBind_zero h, cutAt_liftBind_zero h]
      rfl
    | succ k =>
      rw [cutAt_liftBind_succ h, cutAt_liftBind_succ h, FreeM.map_liftBind]
      exact congrArg (FreeM.liftBind a) (funext fun b => ih b (Nat.lt_of_succ_lt_succ hk))
  | @other a h next n _ ih =>
    change cutAt charged k (FreeM.liftBind a fun b => (next b).bind f) = _
    rw [cutAt_liftBind_of_not h, cutAt_liftBind_of_not h, FreeM.map_liftBind]
    exact congrArg (FreeM.liftBind a) (funext fun b => ih b hk)

end BindProgram

/-! ## The cut of a program run through a handler -/

section Handler

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {l : Type w} {α : Type uB}

/-- Pull a cut back along a handler: a call at `a` is specified by the value of its
implementation cut before its first call of the operations in `charged`. -/
@[expose] def _root_.PFunctor.OpSpec.pullbackCut (handler : (a : P.A) → FreeM Q (P.B a))
    (Φ₀ Ψ Φ₁ : OpSpec Q l) (charged : Q.A → Prop) [DecidablePred charged] : OpSpec P l :=
  fun a post => wpFoldCut Φ₀ Ψ Φ₁ charged 0 (handler a) post

/-- A handler that makes one charged call for each charged operation of its source, and none for
the others, keeps the number of charged calls of a program. -/
theorem CallsExactly.liftM (handler : (a : P.A) → FreeM Q (P.B a)) {chargedP : P.A → Prop}
    [DecidablePred chargedP] {chargedQ : Q.A → Prop}
    (hh : ∀ a, CallsExactly chargedQ (handler a) (if chargedP a then 1 else 0))
    {x : FreeM P α} {n : ℕ} (hx : CallsExactly chargedP x n) :
    CallsExactly chargedQ (x.liftM handler) n := by
  induction hx with
  | pure r => exact .pure r
  | @charged a h next n _ ih =>
    have h1 : CallsExactly chargedQ (handler a) 1 := by simpa only [h, ↓reduceIte] using hh a
    exact h1.bind ih
  | @other a h next n _ ih =>
    have h0 : CallsExactly chargedQ (handler a) 0 := by simpa only [h, ↓reduceIte] using hh a
    exact h0.bind ih

variable (handler : (a : P.A) → FreeM Q (P.B a)) (Φ₀ Ψ Φ₁ : OpSpec Q l)
  (chargedP : P.A → Prop) [DecidablePred chargedP] (chargedQ : Q.A → Prop)
  [DecidablePred chargedQ]

/-- **The cut of a handled program.** If the handler makes one charged call for each charged
operation of its source and none for the others, the value of the handled program cut before
charged call `k` is the value of the source program cut before its charged call `k`. The three
specifications are pulled back along the handler, and the call at the cut is read by the cut of
its handler. -/
theorem wpFoldCut_liftM
    (hh : ∀ a, CallsExactly chargedQ (handler a) (if chargedP a then 1 else 0))
    (k : ℕ) (x : FreeM P α) (post : α → l) :
    wpFoldCut Φ₀ Ψ Φ₁ chargedQ k (x.liftM handler) post =
      wpFoldCut (Φ₀.pullback handler) (OpSpec.pullbackCut handler Φ₀ Ψ Φ₁ chargedQ)
        (Φ₁.pullback handler) chargedP k x post := by
  induction x generalizing k with
  | pure r => rfl
  | lift_bind a next ih =>
    change wpFoldCut Φ₀ Ψ Φ₁ chargedQ k
        ((handler a).bind fun b => (next b).liftM handler) post =
      wpFoldCut (Φ₀.pullback handler) (OpSpec.pullbackCut handler Φ₀ Ψ Φ₁ chargedQ)
        (Φ₁.pullback handler) chargedP k (FreeM.liftBind a next) post
    by_cases hc : chargedP a
    · have h1 : CallsExactly chargedQ (handler a) 1 := by
        simpa only [hc, ↓reduceIte] using hh a
      cases k with
      | zero =>
        rw [wpFoldCut_bind_of_lt _ _ _ h1 _ Nat.zero_lt_one, wpFoldCut_liftBind_zero _ _ _ hc]
        simp only [wpFold_liftM]
        rfl
      | succ k =>
        rw [wpFoldCut_bind_of_le _ _ _ h1 _ (Nat.succ_le_succ (Nat.zero_le k)),
          wpFoldCut_liftBind_succ _ _ _ hc]
        exact congrArg (wpFold Φ₀ (handler a)) (funext fun b => ih b k)
    · have h0 : CallsExactly chargedQ (handler a) 0 := by
        simpa only [hc, ↓reduceIte] using hh a
      rw [wpFoldCut_bind_of_le _ _ _ h0 _ (Nat.zero_le k), wpFoldCut_liftBind_of_not _ _ _ hc]
      exact congrArg (wpFold Φ₀ (handler a)) (funext fun b => ih b k)

end Handler

/-! ## The cut of a program run through a stateful handler -/

section StatefulHandler

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {l : Type w} {α σ : Type uB}

/-- Pull a cut back along a stateful handler: a call at `a` in the state `s` is specified by the
value of its implementation, run from `s`, cut before its first call of the operations in
`charged`. -/
@[expose] def _root_.PFunctor.OpSpec.statePullbackCut
    (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a)) (Φ₀ Ψ Φ₁ : OpSpec Q l)
    (charged : Q.A → Prop) [DecidablePred charged] : OpSpec P (σ → l) :=
  fun a post s => wpFoldCut Φ₀ Ψ Φ₁ charged 0 ((handler a).run s) fun z => post z.1 z.2

variable (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a)) (Φ₀ Ψ Φ₁ : OpSpec Q l)
  (chargedP : P.A → Prop) [DecidablePred chargedP] (chargedQ : Q.A → Prop)
  [DecidablePred chargedQ]

/-- **The cut of a program run through a stateful handler.** If the handler makes one charged
call for each charged operation of its source and none for the others, from every state, the
value of the run cut before charged call `k` is the value of the source program cut before its
charged call `k`. The three specifications are pulled back along the handler, so they read a call
in a state, and the call at the cut is read by the cut of its handler. -/
theorem wpFoldCut_run_liftM
    (hh : ∀ a s, CallsExactly chargedQ ((handler a).run s) (if chargedP a then 1 else 0))
    (k : ℕ) (x : FreeM P α) (post : α → σ → l) (s : σ) :
    wpFoldCut Φ₀ Ψ Φ₁ chargedQ k ((x.liftM handler).run s) (fun z => post z.1 z.2) =
      wpFoldCut (Φ₀.statePullback handler) (OpSpec.statePullbackCut handler Φ₀ Ψ Φ₁ chargedQ)
        (Φ₁.statePullback handler) chargedP k x post s := by
  induction x generalizing k s with
  | pure r => rfl
  | lift_bind a next ih =>
    change wpFoldCut Φ₀ Ψ Φ₁ chargedQ k
        ((handler a >>= fun b => (next b).liftM handler).run s) (fun z => post z.1 z.2) =
      wpFoldCut (Φ₀.statePullback handler) (OpSpec.statePullbackCut handler Φ₀ Ψ Φ₁ chargedQ)
        (Φ₁.statePullback handler) chargedP k (FreeM.liftBind a next) post s
    rw [StateT.run_bind]
    change wpFoldCut Φ₀ Ψ Φ₁ chargedQ k (FreeM.bind ((handler a).run s)
      fun p : P.B a × σ => ((next p.1).liftM handler).run p.2) (fun z => post z.1 z.2) = _
    by_cases hc : chargedP a
    · have h1 : CallsExactly chargedQ ((handler a).run s) 1 := by
        simpa only [hc, ↓reduceIte] using hh a s
      cases k with
      | zero =>
        rw [wpFoldCut_bind_of_lt _ _ _ h1 _ Nat.zero_lt_one, wpFoldCut_liftBind_zero _ _ _ hc]
        simp only [wpFold_run_liftM]
        rfl
      | succ k =>
        rw [wpFoldCut_bind_of_le _ _ _ h1 _ (Nat.succ_le_succ (Nat.zero_le k)),
          wpFoldCut_liftBind_succ _ _ _ hc]
        exact congrArg (wpFold Φ₀ ((handler a).run s)) (funext fun p => ih p.1 k p.2)
    · have h0 : CallsExactly chargedQ ((handler a).run s) 0 := by
        simpa only [hc, ↓reduceIte] using hh a s
      rw [wpFoldCut_bind_of_le _ _ _ h0 _ (Nat.zero_le k), wpFoldCut_liftBind_of_not _ _ _ hc]
      exact congrArg (wpFold Φ₀ ((handler a).run s)) (funext fun p => ih p.1 k p.2)

end StatefulHandler

/-! ## The program cut of a handled program

The statements of this section return what is left of the source program as a result of the
handled one, so the source interface has its positions in the universe of its directions. -/

section HandlerProgram

variable {P : PFunctor.{uB, uB}} {Q : PFunctor.{uA₂, uB₂}} {α : Type uB}

/-- **The program cut of a handled program.** If the handler makes one charged call for each
charged operation of its source and none for the others, the handled program cut before charged
call `k` is the source program cut before its charged call `k` and run through the handler,
followed by the cut of what is left, run through the handler, before its first charged call. -/
theorem cutAt_liftM (handler : (a : P.A) → FreeM Q (P.B a)) (chargedP : P.A → Prop)
    [DecidablePred chargedP] (chargedQ : Q.A → Prop) [DecidablePred chargedQ]
    (hh : ∀ a, CallsExactly chargedQ (handler a) (if chargedP a then 1 else 0))
    (k : ℕ) (x : FreeM P α) :
    cutAt chargedQ k (x.liftM handler) =
      ((cutAt chargedP k x).liftM handler).bind fun rest =>
        cutAt chargedQ 0 (rest.liftM handler) := by
  induction x generalizing k with
  | pure r => rfl
  | lift_bind a next ih =>
    change cutAt chargedQ k ((handler a).bind fun b => (next b).liftM handler) =
      ((cutAt chargedP k (FreeM.liftBind a next)).liftM handler).bind fun rest =>
        cutAt chargedQ 0 (rest.liftM handler)
    have hstep : ∀ k, (FreeM.liftM handler
          (FreeM.liftBind a fun b => cutAt chargedP k (next b))).bind
          (fun rest => cutAt chargedQ 0 (rest.liftM handler)) =
        (handler a).bind fun b => cutAt chargedQ k ((next b).liftM handler) := by
      intro k
      change ((handler a).bind fun b => (cutAt chargedP k (next b)).liftM handler).bind _ = _
      rw [FreeM.bind_assoc]
      exact congrArg ((handler a).bind) (funext fun b => (ih b k).symm)
    by_cases hc : chargedP a
    · have h1 : CallsExactly chargedQ (handler a) 1 := by
        simpa only [hc, ↓reduceIte] using hh a
      cases k with
      | zero =>
        rw [cutAt_liftBind_zero hc]
        rfl
      | succ k =>
        rw [cutAt_bind_of_le h1 _ (Nat.succ_le_succ (Nat.zero_le k)), cutAt_liftBind_succ hc,
          hstep]
        rfl
    · have h0 : CallsExactly chargedQ (handler a) 0 := by
        simpa only [hc, ↓reduceIte] using hh a
      rw [cutAt_bind_of_le h0 _ (Nat.zero_le k), cutAt_liftBind_of_not hc, hstep]
      rfl

/-- **The program cut of a program run through a stateful handler.** If the handler makes one
charged call for each charged operation of its source and none for the others, from every state,
the run cut before charged call `k` is the run of the source program cut before its charged call
`k`, followed by the cut of the run of what is left, from the state reached, before its first
charged call. -/
theorem cutAt_run_liftM {σ : Type uB} (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a))
    (chargedP : P.A → Prop) [DecidablePred chargedP] (chargedQ : Q.A → Prop)
    [DecidablePred chargedQ]
    (hh : ∀ a s, CallsExactly chargedQ ((handler a).run s) (if chargedP a then 1 else 0))
    (k : ℕ) (x : FreeM P α) (s : σ) :
    cutAt chargedQ k ((x.liftM handler).run s) =
      (((cutAt chargedP k x).liftM handler).run s).bind fun z =>
        cutAt chargedQ 0 ((z.1.liftM handler).run z.2) := by
  induction x generalizing k s with
  | pure r => rfl
  | lift_bind a next ih =>
    change cutAt chargedQ k ((handler a >>= fun b => (next b).liftM handler).run s) =
      (((cutAt chargedP k (FreeM.liftBind a next)).liftM handler).run s).bind fun z =>
        cutAt chargedQ 0 ((z.1.liftM handler).run z.2)
    have hstep : ∀ k, ((FreeM.liftM handler
          (FreeM.liftBind a fun b => cutAt chargedP k (next b))).run s).bind
          (fun z => cutAt chargedQ 0 ((z.1.liftM handler).run z.2)) =
        ((handler a).run s).bind fun p =>
          cutAt chargedQ k (((next p.1).liftM handler).run p.2) := by
      intro k
      change ((handler a >>= fun b => (cutAt chargedP k (next b)).liftM handler).run s).bind _
        = _
      rw [StateT.run_bind]
      change (FreeM.bind ((handler a).run s) fun p : P.B a × σ =>
        ((cutAt chargedP k (next p.1)).liftM handler).run p.2).bind _ = _
      rw [FreeM.bind_assoc]
      exact congrArg (((handler a).run s).bind) (funext fun p => (ih p.1 k p.2).symm)
    by_cases hc : chargedP a
    · have h1 : CallsExactly chargedQ ((handler a).run s) 1 := by
        simpa only [hc, ↓reduceIte] using hh a s
      cases k with
      | zero =>
        rw [cutAt_liftBind_zero hc]
        rfl
      | succ k =>
        rw [StateT.run_bind]
        change cutAt chargedQ (k + 1) (FreeM.bind ((handler a).run s)
          fun p : P.B a × σ => ((next p.1).liftM handler).run p.2) = _
        rw [cutAt_bind_of_le h1 _ (Nat.succ_le_succ (Nat.zero_le k)), cutAt_liftBind_succ hc,
          hstep]
        rfl
    · have h0 : CallsExactly chargedQ ((handler a).run s) 0 := by
        simpa only [hc, ↓reduceIte] using hh a s
      rw [StateT.run_bind]
      change cutAt chargedQ k (FreeM.bind ((handler a).run s)
        fun p : P.B a × σ => ((next p.1).liftM handler).run p.2) = _
      rw [cutAt_bind_of_le h0 _ (Nat.zero_le k), cutAt_liftBind_of_not hc, hstep]
      rfl

end HandlerProgram

end FreeM

end PFunctor

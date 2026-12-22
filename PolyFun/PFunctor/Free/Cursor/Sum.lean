/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Bound
public import PolyFun.PFunctor.Free.Cursor.Stopping
public import PolyFun.PFunctor.Free.WP.Stopping
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs

/-!
# Sums over the cursors of a run

A cursor of a program is a position that a run may pass. This file reads a *charge* on cursors,
a value `c cursor` for every cursor, by a specification `Φ`: `PFunctor.FreeM.cursorSum Φ x c` adds
the charge at the root to the reading by `Φ` of the sums below each answer. When `Φ` integrates
against answer measures, it is the expected sum of the charges at the cursors that the run
passes.

Three readings of a program are sums over cursors:

* its value `wpFold Φ x post` is the sum of the charge that is `post` at the cursors whose
  residual is a leaf (`cursorSum_leafCharge`);
* a charge for each request is the charge that depends on the first request of the residual
  (`PFunctor.FreeM.headCharge`);
* a charge may also depend on the whole prefix, such as its length.

## Main statements

* `PFunctor.FreeM.cursorSum_add`, `PFunctor.FreeM.cursorSum_mono`: the sum is additive and
  monotone in the charge, for an additive and a monotone specification.
* `PFunctor.FreeM.cursorSum_eq_add_cursorSum_ahead`: the sum of a charge is its value at the
  root plus the sum of the charge that each cursor expects one step ahead.
* `PFunctor.FreeM.wpFold_takeUntil_le_cursorSum`: the charge at the cursor where a run stops is
  at most the sum of the charges along the run.
* `PFunctor.FreeM.wpFold_takeUntil_le_add_cursorSum_ahead`: a union bound along the run, for a
  monotone subadditive specification. The charge where a run stops is at most the charge at the
  root plus the sum of the charge each cursor expects one step ahead, before the stop.
* `PFunctor.FreeM.wpFold_withPath_le_cursorSum_ahead`: the same bound for a rule that holds at the
  end of a run.
* `PFunctor.FreeM.cursorSum_le_of_isRollBound`: charges for each request, bounded by a potential
  that drops by the charge at each allowed request.
* `PFunctor.FreeM.wpFold_add_cursorSum_stepThen`: two specifications differ by a sum over
  cursors. At each cursor the run so far is read by the first specification and the rest by the
  second, and the two sides differ in which of them reads the request at the cursor.
* `PFunctor.FreeM.wpFold_le_wpFold_add_cursorSum`: if the two readings of the request at each
  cursor differ by at most `ε cursor`, the values differ by at most the sum of `ε`.
-/

public section

universe uA uB v w

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}

/-- A specification is additive when each operation is additive in its continuation. -/
@[expose] protected def OpSpec.Additive [Add l] (Φ : OpSpec P l) : Prop :=
  ∀ (a : P.A) (k₁ k₂ : P.B a → l), Φ a (fun b => k₁ b + k₂ b) = Φ a k₁ + Φ a k₂

/-- A specification is subadditive when each operation is at most additive in its continuation. -/
@[expose] protected def OpSpec.Subadditive [Add l] [LE l] (Φ : OpSpec P l) : Prop :=
  ∀ (a : P.A) (k₁ k₂ : P.B a → l), Φ a (fun b => k₁ b + k₂ b) ≤ Φ a k₁ + Φ a k₂

theorem OpSpec.Additive.subadditive [Add l] [Preorder l] {Φ : OpSpec P l} (hΦ : Φ.Additive) :
    Φ.Subadditive :=
  fun a k₁ k₂ => (hΦ a k₁ k₂).le

namespace FreeM

/-! ## The sum of a charge over cursors -/

/-- The sum of a charge over the cursors of a program, read by the specification `Φ`: the charge
at the root, plus the reading by `Φ` of the sums below each answer. -/
@[expose] def cursorSum [Add l] (Φ : OpSpec P l) :
    (program : FreeM P α) → (Cursor program → l) → l
  | .pure x, c => c (Cursor.root (FreeM.pure x))
  | .liftBind a next, c =>
    c (Cursor.root (FreeM.liftBind a next)) +
      Φ a fun b => cursorSum Φ (next b) fun cursor => c (Cursor.down b cursor)

@[simp]
theorem cursorSum_pure [Add l] (Φ : OpSpec P l) (x : α)
    (c : Cursor (pure x : FreeM P α) → l) :
    cursorSum Φ (pure x) c = c (Cursor.root (pure x)) :=
  rfl

theorem cursorSum_liftBind [Add l] (Φ : OpSpec P l) (a : P.A) (next : P.B a → FreeM P α)
    (c : Cursor (FreeM.liftBind a next) → l) :
    cursorSum Φ (FreeM.liftBind a next) c =
      c (Cursor.root (FreeM.liftBind a next)) +
        Φ a fun b => cursorSum Φ (next b) fun cursor => c (Cursor.down b cursor) :=
  rfl

/-- The sum over cursors is additive in the charge. -/
theorem cursorSum_add [AddCommSemigroup l] {Φ : OpSpec P l} (hΦ : Φ.Additive) :
    (x : FreeM P α) → (c₁ c₂ : Cursor x → l) →
    cursorSum Φ x (fun cursor => c₁ cursor + c₂ cursor) = cursorSum Φ x c₁ + cursorSum Φ x c₂
  | .pure _, _, _ => rfl
  | .liftBind a next, c₁, c₂ => by
    simp only [cursorSum_liftBind]
    rw [funext fun b => cursorSum_add hΦ (next b) _ _, hΦ a, add_add_add_comm]

/-- The sum over cursors is monotone in the charge. -/
theorem cursorSum_mono [Add l] [Preorder l] [AddLeftMono l] [AddRightMono l] {Φ : OpSpec P l}
    (hΦ : Φ.Monotone) :
    (x : FreeM P α) → {c₁ c₂ : Cursor x → l} → (∀ cursor, c₁ cursor ≤ c₂ cursor) →
    cursorSum Φ x c₁ ≤ cursorSum Φ x c₂
  | .pure _, _, _, h => h _
  | .liftBind a next, _, _, h =>
    add_le_add (h _) (hΦ a fun b => cursorSum_mono hΦ (next b) fun _ => h _)

/-! ## Charges that depend on the residual -/

/-- The charge of a leaf: `post` at a leaf and zero at a request. -/
@[expose] def leafCharge [Zero l] (post : α → l) : FreeM P α → l
  | .pure x => post x
  | .liftBind _ _ => 0

/-- The charge of a request: `c a` at a request `a` and zero at a leaf. -/
@[expose] def headCharge [Zero l] (c : P.A → l) : FreeM P α → l
  | .pure _ => 0
  | .liftBind a _ => c a

/-- The value of a program is the sum over its cursors of the postcondition at the leaves. -/
theorem cursorSum_leafCharge [AddZeroClass l] (Φ : OpSpec P l) (post : α → l) :
    (x : FreeM P α) → cursorSum Φ x (fun cursor => leafCharge post cursor.residual) =
      wpFold Φ x post
  | .pure _ => rfl
  | .liftBind a next => by
    rw [cursorSum_liftBind, wpFold_liftBind]
    exact (zero_add _).trans
      (congrArg (Φ a) (funext fun b => cursorSum_leafCharge Φ post (next b)))

/-! ## One step ahead -/

/-- Extend a cursor at a request by one answer. -/
@[expose] def Cursor.Spine.snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) : Cursor program :=
  ⟨next b, spine.comp (.down b (.root (next b)))⟩

@[simp]
theorem Cursor.Spine.residual_snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) :
    (spine.snoc b).residual = next b :=
  rfl

@[simp]
theorem Cursor.Spine.length_snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) :
    (spine.snoc b).length = spine.length + 1 := by
  rw [Cursor.Spine.snoc, Cursor.length, Cursor.Spine.length_comp]
  rfl

theorem Cursor.Spine.trace_snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) :
    (spine.snoc b).trace = spine.trace * FreeMonoid.of (α := P.Idx) ⟨a, b⟩ := by
  rw [Cursor.Spine.snoc, Cursor.trace, Cursor.Spine.trace_comp]
  simp [Cursor.Spine.trace]

/-- The charge that a cursor expects one step ahead: at a request, the reading by `Φ` of the
charges at the cursors below each answer, and zero at a leaf. -/
@[expose] def Cursor.Spine.ahead [Zero l] (Φ : OpSpec P l) {program : FreeM P α}
    (c : Cursor program → l) : (residual : FreeM P α) → Cursor.Spine program residual → l
  | .pure _, _ => 0
  | .liftBind a next, spine =>
    Φ a fun b => c ⟨next b, spine.comp (.down b (.root (next b)))⟩

/-- The charge that a cursor expects one step ahead. -/
@[expose] def Cursor.ahead [Zero l] (Φ : OpSpec P l) {program : FreeM P α}
    (c : Cursor program → l) (cursor : Cursor program) : l :=
  Cursor.Spine.ahead Φ c cursor.residual cursor.spine

theorem Cursor.ahead_down [Zero l] (Φ : OpSpec P l) {a : P.A} {next : P.B a → FreeM P α}
    (c : Cursor (FreeM.liftBind a next) → l) (b : P.B a) (cursor : Cursor (next b)) :
    Cursor.ahead Φ c (Cursor.down b cursor) =
      Cursor.ahead Φ (fun cursor => c (Cursor.down b cursor)) cursor := by
  obtain ⟨residual, spine⟩ := cursor
  cases residual <;> rfl

/-- The sum of a charge is its value at the root plus the sum of the charge that each cursor
expects one step ahead. -/
theorem cursorSum_eq_add_cursorSum_ahead [AddCommMonoid l] {Φ : OpSpec P l} (hΦ : Φ.Additive) :
    (x : FreeM P α) → (c : Cursor x → l) →
    cursorSum Φ x c = c (Cursor.root x) + cursorSum Φ x (Cursor.ahead Φ c)
  | .pure _, _ => (add_zero _).symm
  | .liftBind a next, c => by
    rw [cursorSum_liftBind, cursorSum_liftBind]
    have ih := fun b =>
      cursorSum_eq_add_cursorSum_ahead hΦ (next b) fun cursor => c (Cursor.down b cursor)
    rw [funext ih, hΦ a]
    simp only [Cursor.ahead_down]
    rfl

/-! ## The charge where a run stops -/

/-- The charge at the cursor where a run stops is at most the sum of the charges along the
run. -/
theorem wpFold_takeUntil_le_cursorSum [AddCommMonoid l] [PartialOrder l]
    [CanonicallyOrderedAdd l] {Φ : OpSpec P l} (hΦ : Φ.Monotone) :
    (x : FreeM P α) → (stop : Cursor x → Bool) → (c : Cursor x → l) →
    wpFold Φ (takeUntil x stop) c ≤ cursorSum Φ x c
  | .pure _, _, _ => le_rfl
  | .liftBind a next, stop, c => by
    rw [cursorSum_liftBind]
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop h, wpFold_liftBind]
      refine le_add_left (hΦ a fun b => ?_)
      rw [wpFold_map']
      exact wpFold_takeUntil_le_cursorSum hΦ (next b) _ _
    · rw [takeUntil_liftBind_of_stop h]
      exact le_self_add

/-- **A union bound along the run.** For a monotone subadditive specification, the charge at the
cursor where a run stops is at most the charge at the root plus the sum, over the cursors where
the rule fails, of the charge that the cursor expects one step ahead. -/
theorem wpFold_takeUntil_le_add_cursorSum_ahead [AddCommMonoid l] [PartialOrder l]
    [CanonicallyOrderedAdd l] {Φ : OpSpec P l} (hmono : Φ.Monotone) (hsub : Φ.Subadditive) :
    (x : FreeM P α) → (stop : Cursor x → Bool) → (c : Cursor x → l) →
    wpFold Φ (takeUntil x stop) c ≤ c (Cursor.root x) +
      cursorSum Φ x fun cursor => if stop cursor then 0 else Cursor.ahead Φ c cursor
  | .pure _, _, _ => le_self_add
  | .liftBind a next, stop, c => by
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop h, wpFold_liftBind, cursorSum_liftBind, h]
      refine le_trans ?_ le_add_self
      refine (hmono a fun b => ?_).trans (hsub a _ _)
      rw [wpFold_map']
      refine (wpFold_takeUntil_le_add_cursorSum_ahead hmono hsub (next b) _ _).trans
        (le_of_eq ?_)
      simp only [Cursor.ahead_down]
      rfl
    · rw [takeUntil_liftBind_of_stop h]
      exact le_self_add

/-- **Charges for each request, bounded by a potential.** Let `V budget` be such that, at each
allowed request, its charge plus the reading of `V` at the reduced budget is at most `V` at the
budget. Then the sum of a charge at most the charge of each request is at most `V` at the starting
budget. -/
theorem cursorSum_le_of_isRollBound [AddCommMonoid l] [PartialOrder l] [IsOrderedAddMonoid l]
    [CanonicallyOrderedAdd l] {Φ : OpSpec P l} (hmono : Φ.Monotone) {B : Type*}
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) (e : P.A → l) (V : B → l)
    (hpot : ∀ (a : P.A) (budget : B), canRoll a budget →
      e a + Φ a (fun _ => V (cost a budget)) ≤ V budget) :
    (x : FreeM P α) → (c : Cursor x → l) →
    (∀ cursor, c cursor ≤ headCharge e cursor.residual) → (budget : B) →
    IsRollBound x budget canRoll cost → cursorSum Φ x c ≤ V budget
  | .pure _, _, h, _, _ => (h _).trans zero_le
  | .liftBind a next, c, h, budget, hbound => by
    rw [isRollBound_liftBind_iff] at hbound
    rw [cursorSum_liftBind]
    exact (add_le_add (h _) (hmono a fun b => cursorSum_le_of_isRollBound hmono canRoll cost e V
      hpot (next b) _ (fun cursor => h (Cursor.down b cursor)) _ (hbound.2 b))).trans
      (hpot a budget hbound.1)

/-- A run stops at once when the rule holds at the root. -/
theorem takeUntil_of_stop_root :
    (x : FreeM P α) → {stop : Cursor x → Bool} → stop (Cursor.root x) = true →
    takeUntil x stop = FreeM.pure (Cursor.root x)
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, h => takeUntil_liftBind_of_stop h

/-- If the rule holds at the end of a path, it holds where the path is cut: the path is cut
earlier at a cursor where the rule holds, or it is cut at its end. -/
theorem Path.stop_cut_of_stop_ofPath :
    (x : FreeM P α) → (stop : Cursor x → Bool) → (path : Path x) →
    stop (Cursor.ofPath x path) = true → stop (Path.cut x stop path).1 = true
  | .pure _, _, _, h => h
  | .liftBind a next, stop, ⟨answer, path⟩, h => by
    cases hroot : stop (Cursor.root (FreeM.liftBind a next))
    · rw [Path.cut_of_not_stop hroot]
      exact Path.stop_cut_of_stop_ofPath (next answer) (fun c => stop (Cursor.down answer c))
        path h
    · rw [Path.cut_of_stop hroot]
      exact hroot

/-- The trace of the cursor at the end of a path is the trace of the path. -/
theorem Cursor.trace_ofPath :
    (x : FreeM P α) → (path : Path x) → (Cursor.ofPath x path).trace = Path.trace x path
  | .pure _, _ => rfl
  | .liftBind a next, ⟨answer, tail⟩ => by
    change (Cursor.down answer (Cursor.ofPath (next answer) tail)).trace = _
    rw [Cursor.trace_down, Cursor.trace_ofPath (next answer) tail]
    rfl

/-- **A rule that holds at the end of a run.** For a monotone subadditive specification that reads
each constant as at most itself, the charge `v` at the end of a run where the rule holds is at
most the sum, over the cursors where the rule fails, of the charge each expects one step ahead.
The rule must fail at the root. -/
theorem wpFold_withPath_le_cursorSum_ahead [AddCommMonoid l] [PartialOrder l]
    [CanonicallyOrderedAdd l] {Φ : OpSpec P l} (hmono : Φ.Monotone) (hsub : Φ.Subadditive)
    (hconst : ∀ a t, Φ a (fun _ => t) ≤ t) (x : FreeM P α) (stop : Cursor x → Bool) (v : l)
    (hroot : stop (Cursor.root x) = false) :
    wpFold Φ (withPath x) (fun path => if stop (Cursor.ofPath x path) then v else 0) ≤
      cursorSum Φ x fun cursor =>
        if stop cursor then 0 else Cursor.ahead Φ (fun c => if stop c then v else 0) cursor :=
  calc wpFold Φ (withPath x) (fun path => if stop (Cursor.ofPath x path) then v else 0)
      ≤ wpFold Φ (withPath x) (fun path => if stop (Path.cut x stop path).1 then v else 0) := by
        refine wpFold_mono hmono _ fun path => ?_
        by_cases h : stop (Cursor.ofPath x path) = true
        · rw [ite_eq_left h, ite_eq_left (Path.stop_cut_of_stop_ofPath x stop path h)]
        · rw [ite_eq_right h]
          exact zero_le
    _ = wpFold Φ (takeUntil x stop) fun cursor =>
          wpFold Φ (withPath cursor.residual) fun _ => if stop cursor then v else 0 :=
        wpFold_withPath_cut Φ x stop fun pointed => if stop pointed.1 then v else 0
    _ ≤ wpFold Φ (takeUntil x stop) fun cursor => if stop cursor then v else 0 :=
        wpFold_mono hmono _ fun cursor => wpFold_const_le hmono (fun a => hconst a _) _
    _ ≤ _ := by
        refine (wpFold_takeUntil_le_add_cursorSum_ahead hmono hsub x stop _).trans (le_of_eq ?_)
        rw [hroot]
        exact zero_add _

/-! ## Two specifications -/

/-- The first request read by `Ψ` and the rest of the program by `Φ`. A leaf reads zero. -/
@[expose] def stepThen [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) : FreeM P α → l
  | .pure _ => 0
  | .liftBind a next => Ψ a fun b => wpFold Φ (next b) post

@[simp]
theorem stepThen_pure [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) (x : α) :
    stepThen Ψ Φ post (pure x : FreeM P α) = 0 :=
  rfl

theorem stepThen_liftBind [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) (a : P.A)
    (next : P.B a → FreeM P α) :
    stepThen Ψ Φ post (FreeM.liftBind a next) = Ψ a fun b => wpFold Φ (next b) post :=
  rfl

/-- Two specifications differ by a sum over cursors. At each cursor the run so far is read by
`Φ₀` and the rest by `Φ₁`; on the left the request at the cursor is read by `Φ₀`, and on the
right by `Φ₁`. -/
theorem wpFold_add_cursorSum_stepThen [AddCommMonoid l] {Φ₀ : OpSpec P l} (hΦ₀ : Φ₀.Additive)
    (Φ₁ : OpSpec P l) (post : α → l) :
    (x : FreeM P α) →
    wpFold Φ₁ x post + cursorSum Φ₀ x (fun cursor => stepThen Φ₀ Φ₁ post cursor.residual) =
      wpFold Φ₀ x post + cursorSum Φ₀ x (fun cursor => stepThen Φ₁ Φ₁ post cursor.residual)
  | .pure _ => rfl
  | .liftBind a next => by
    have ih := fun b => wpFold_add_cursorSum_stepThen hΦ₀ Φ₁ post (next b)
    simp only [cursorSum_liftBind, wpFold_liftBind, Cursor.residual_root, Cursor.residual_down,
      stepThen_liftBind]
    calc Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
          (Φ₀ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a fun b => cursorSum Φ₀ (next b) fun cursor =>
              stepThen Φ₀ Φ₁ post cursor.residual)
        = Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a (fun b => wpFold Φ₁ (next b) post +
              cursorSum Φ₀ (next b) fun cursor => stepThen Φ₀ Φ₁ post cursor.residual) := by
          rw [hΦ₀ a]
      _ = Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a (fun b => wpFold Φ₀ (next b) post +
              cursorSum Φ₀ (next b) fun cursor => stepThen Φ₁ Φ₁ post cursor.residual) := by
          rw [funext ih]
      _ = Φ₀ a (fun b => wpFold Φ₀ (next b) post) +
          (Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a fun b => cursorSum Φ₀ (next b) fun cursor =>
              stepThen Φ₁ Φ₁ post cursor.residual) := by
          rw [hΦ₀ a, add_left_comm]

/-- If the two readings of the request at each cursor differ by at most `ε cursor`, the values of
the program differ by at most the sum of `ε` over cursors, read by the first specification. -/
theorem wpFold_le_wpFold_add_cursorSum [AddCommMonoid l] [PartialOrder l] [IsOrderedAddMonoid l]
    [CanonicallyOrderedAdd l] {Φ₀ : OpSpec P l} (hmono : Φ₀.Monotone) (hadd : Φ₀.Additive)
    (Φ₁ : OpSpec P l) (post : α → l) :
    (x : FreeM P α) → (ε : Cursor x → l) →
    (∀ cursor : Cursor x, stepThen Φ₁ Φ₁ post cursor.residual ≤
      stepThen Φ₀ Φ₁ post cursor.residual + ε cursor) →
    wpFold Φ₁ x post ≤ wpFold Φ₀ x post + cursorSum Φ₀ x ε
  | .pure _, _, _ => le_self_add
  | .liftBind a next, ε, h => by
    have ih : ∀ b, wpFold Φ₁ (next b) post ≤
        wpFold Φ₀ (next b) post + cursorSum Φ₀ (next b) fun cursor => ε (Cursor.down b cursor) :=
      fun b => wpFold_le_wpFold_add_cursorSum hmono hadd Φ₁ post (next b) _
        fun cursor => h (Cursor.down b cursor)
    rw [cursorSum_liftBind, wpFold_liftBind, wpFold_liftBind]
    calc Φ₁ a (fun b => wpFold Φ₁ (next b) post)
        ≤ Φ₀ a (fun b => wpFold Φ₁ (next b) post) + ε (Cursor.root _) :=
          h (Cursor.root _)
      _ ≤ Φ₀ a (fun b => wpFold Φ₀ (next b) post +
            cursorSum Φ₀ (next b) fun cursor => ε (Cursor.down b cursor)) +
            ε (Cursor.root _) :=
          add_le_add_left (hmono a ih) _
      _ = Φ₀ a (fun b => wpFold Φ₀ (next b) post) + (ε (Cursor.root _) +
            Φ₀ a fun b => cursorSum Φ₀ (next b) fun cursor => ε (Cursor.down b cursor)) := by
          rw [hadd a, add_assoc, add_comm (ε _)]

/-! ## A run read by two stateful specifications, up to a stopping rule

A specification with carrier `S → l` reads a request in a state. The statements below compare two
such specifications on one program. A rule `stop` on cursors and states marks where the comparison
ends: before it the two readings of each request differ by at most `ε`, and at it the second
reading is worth at most `v`. -/

section Stateful

variable {S : Type*}

/-- The sum of the charge `c` over the cursors of a run before `stop` first holds, plus `v` at the
cursor and state where it first holds. -/
@[expose] def cursorSumUntil [Add l] (Φ : OpSpec P (S → l)) :
    (x : FreeM P α) → (Cursor x → S → Bool) → (c v : Cursor x → S → l) → S → l
  | .pure r, stop, c, v, s =>
    if stop (Cursor.root (FreeM.pure r)) s then v (Cursor.root (FreeM.pure r)) s
    else c (Cursor.root (FreeM.pure r)) s
  | .liftBind a next, stop, c, v, s =>
    if stop (Cursor.root (FreeM.liftBind a next)) s then v (Cursor.root (FreeM.liftBind a next)) s
    else c (Cursor.root (FreeM.liftBind a next)) s +
      Φ a (fun b => cursorSumUntil Φ (next b) (fun k => stop (Cursor.down b k))
        (fun k => c (Cursor.down b k)) fun k => v (Cursor.down b k)) s

theorem cursorSumUntil_of_stop [Add l] (Φ : OpSpec P (S → l)) :
    (x : FreeM P α) → {stop : Cursor x → S → Bool} → (c v : Cursor x → S → l) → {s : S} →
    stop (Cursor.root x) s = true → cursorSumUntil Φ x stop c v s = v (Cursor.root x) s
  | .pure _, _, _, _, _, h => by rw [cursorSumUntil, ite_eq_left h]
  | .liftBind _ _, _, _, _, _, h => by rw [cursorSumUntil, ite_eq_left h]

theorem cursorSumUntil_pure_of_not_stop [Add l] (Φ : OpSpec P (S → l)) {r : α}
    {stop : Cursor (FreeM.pure r : FreeM P α) → S → Bool}
    (c v : Cursor (FreeM.pure r : FreeM P α) → S → l) {s : S}
    (h : stop (Cursor.root (FreeM.pure r)) s = false) :
    cursorSumUntil Φ (FreeM.pure r) stop c v s = c (Cursor.root (FreeM.pure r)) s := by
  rw [cursorSumUntil, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem cursorSumUntil_liftBind_of_not_stop [Add l] (Φ : OpSpec P (S → l)) {a : P.A}
    {next : P.B a → FreeM P α} {stop : Cursor (FreeM.liftBind a next) → S → Bool}
    (c v : Cursor (FreeM.liftBind a next) → S → l) {s : S}
    (h : stop (Cursor.root (FreeM.liftBind a next)) s = false) :
    cursorSumUntil Φ (FreeM.liftBind a next) stop c v s =
      c (Cursor.root (FreeM.liftBind a next)) s +
        Φ a (fun b => cursorSumUntil Φ (next b) (fun k => stop (Cursor.down b k))
          (fun k => c (Cursor.down b k)) fun k => v (Cursor.down b k)) s := by
  rw [cursorSumUntil, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- With a rule that never holds, the sum runs over every cursor. -/
theorem cursorSumUntil_false [Add l] (Φ : OpSpec P (S → l)) :
    (x : FreeM P α) → (c v : Cursor x → S → l) →
    cursorSumUntil Φ x (fun _ _ => false) c v = cursorSum Φ x c
  | .pure _, _, _ => rfl
  | .liftBind a next, c, v => by
    funext s
    rw [cursorSumUntil_liftBind_of_not_stop Φ c v rfl, cursorSum_liftBind]
    exact congrArg (fun k => c (Cursor.root _) s + Φ a k s)
      (funext fun b => cursorSumUntil_false Φ (next b) _ _)

/-- A sum of zero charges with zero worth is zero, for a specification that reads zero as zero. -/
theorem cursorSumUntil_eq_zero [AddMonoid l] {Φ : OpSpec P (S → l)}
    (hzero : ∀ a s, Φ a (fun _ _ => 0) s = 0) :
    (x : FreeM P α) → (stop : Cursor x → S → Bool) → (c v : Cursor x → S → l) →
    (∀ cursor s, c cursor s = 0) → (∀ cursor s, v cursor s = 0) → (s : S) →
    cursorSumUntil Φ x stop c v s = 0
  | .pure r, stop, c, v, hc, hv, s => by
    cases h : stop (Cursor.root (FreeM.pure r)) s
    · rw [cursorSumUntil_pure_of_not_stop Φ c v h, hc]
    · rw [cursorSumUntil_of_stop Φ _ c v h, hv]
  | .liftBind a next, stop, c, v, hc, hv, s => by
    cases h : stop (Cursor.root (FreeM.liftBind a next)) s
    · have hnext : (fun b => cursorSumUntil Φ (next b) (fun k => stop (Cursor.down b k))
          (fun k => c (Cursor.down b k)) fun k => v (Cursor.down b k)) = fun _ _ => 0 :=
        funext fun b => funext fun s' => cursorSumUntil_eq_zero hzero (next b) _ _ _
          (fun k => hc (Cursor.down b k)) (fun k => hv (Cursor.down b k)) s'
      rw [cursorSumUntil_liftBind_of_not_stop Φ c v h, hc, zero_add, hnext, hzero]
    · rw [cursorSumUntil_of_stop Φ _ c v h, hv]

/-- The sum up to a stopping rule splits into the charges before the rule holds and the worth
where it first holds. -/
theorem cursorSumUntil_eq_add [AddCommMonoid l] {Φ : OpSpec P (S → l)} (hadd : Φ.Additive) :
    (x : FreeM P α) → (stop : Cursor x → S → Bool) → (c v : Cursor x → S → l) → (s : S) →
    cursorSumUntil Φ x stop c v s =
      cursorSumUntil Φ x stop c (fun _ _ => 0) s + cursorSumUntil Φ x stop (fun _ _ => 0) v s
  | .pure r, stop, c, v, s => by
    cases h : stop (Cursor.root (FreeM.pure r)) s
    · simp only [cursorSumUntil_pure_of_not_stop Φ _ _ h, add_zero]
    · simp only [cursorSumUntil_of_stop Φ _ _ _ h, zero_add]
  | .liftBind a next, stop, c, v, s => by
    cases h : stop (Cursor.root (FreeM.liftBind a next)) s
    · have ih := fun b => funext
        (cursorSumUntil_eq_add hadd (next b) (fun k => stop (Cursor.down b k))
          (fun k => c (Cursor.down b k)) fun k => v (Cursor.down b k))
      simp only [cursorSumUntil_liftBind_of_not_stop Φ _ _ h]
      rw [funext ih]
      change _ + Φ a (fun b => _ + _) s = _
      rw [hadd a, Pi.add_apply, zero_add, add_assoc]
    · simp only [cursorSumUntil_of_stop Φ _ _ _ h, zero_add]

/-- **Two specifications, up to a stopping rule.** At each request reached before `stop` holds,
suppose the second reading of the request is at most `ε` more than the first reading of it, where
the first reading sees `v` at the answers and states at which `stop` holds and the second value
of what is left elsewhere. Then the second value of the program is at most the first value plus
the sum, read by the first specification, of `ε` over the cursors before `stop` first holds and of
`v` where it first holds. -/
theorem wpFold_le_wpFold_add_cursorSumUntil [AddCommMonoid l] [PartialOrder l]
    [IsOrderedAddMonoid l] [CanonicallyOrderedAdd l] {Φ₀ : OpSpec P (S → l)}
    (hmono : Φ₀.Monotone) (hadd : Φ₀.Additive) (Φ₁ : OpSpec P (S → l)) (post : α → S → l) :
    (x : FreeM P α) → (stop : Cursor x → S → Bool) → (ε v : Cursor x → S → l) →
    (∀ (a : P.A) (next : P.B a → FreeM P α) (spine : Cursor.Spine x (FreeM.liftBind a next))
      (s : S), stop ⟨_, spine⟩ s = false →
      Φ₁ a (fun b => wpFold Φ₁ (next b) post) s ≤
        Φ₀ a (fun b s' => if stop (spine.snoc b) s' then v (spine.snoc b) s'
          else wpFold Φ₁ (next b) post s') s + ε ⟨_, spine⟩ s) →
    (s : S) → (stop (Cursor.root x) s = true → wpFold Φ₁ x post s ≤ v (Cursor.root x) s) →
    wpFold Φ₁ x post s ≤ wpFold Φ₀ x post s + cursorSumUntil Φ₀ x stop ε v s
  | .pure _, _, _, _, _, _, _ => le_self_add
  | .liftBind a next, stop, ε, v, hstep, s, hroot => by
    cases h : stop (Cursor.root (FreeM.liftBind a next)) s
    · have ih : ∀ b s',
          (if stop (Cursor.down b (Cursor.root (next b))) s' then
            v (Cursor.down b (Cursor.root (next b))) s' else wpFold Φ₁ (next b) post s') ≤
          wpFold Φ₀ (next b) post s' +
            cursorSumUntil Φ₀ (next b) (fun k => stop (Cursor.down b k))
              (fun k => ε (Cursor.down b k)) (fun k => v (Cursor.down b k)) s' := by
        intro b s'
        cases hb : stop (Cursor.down b (Cursor.root (next b))) s'
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact wpFold_le_wpFold_add_cursorSumUntil hmono hadd Φ₁ post (next b) _ _ _
            (fun a' next' spine => hstep a' next' (Cursor.Spine.down b spine)) s'
            fun hb' => absurd (hb.symm.trans hb') Bool.false_ne_true
        · rw [cursorSumUntil_of_stop Φ₀ (next b) _ _ hb]
          simp only [↓reduceIte]
          exact le_add_self
      rw [cursorSumUntil_liftBind_of_not_stop Φ₀ ε v h, wpFold_liftBind, wpFold_liftBind]
      calc Φ₁ a (fun b => wpFold Φ₁ (next b) post) s
          ≤ Φ₀ a (fun b s' => if stop (Cursor.down b (Cursor.root (next b))) s' then
              v (Cursor.down b (Cursor.root (next b))) s' else wpFold Φ₁ (next b) post s') s +
              ε (Cursor.root _) s :=
            hstep a next (Cursor.Spine.root _) s h
        _ ≤ Φ₀ a (fun b => wpFold Φ₀ (next b) post +
              cursorSumUntil Φ₀ (next b) (fun k => stop (Cursor.down b k))
                (fun k => ε (Cursor.down b k)) fun k => v (Cursor.down b k)) s +
              ε (Cursor.root _) s :=
            add_le_add_left (hmono a (fun b s' => ih b s') s) _
        _ = _ := by
            rw [hadd a, Pi.add_apply, add_assoc, add_comm (Φ₀ a _ s) (ε _ s)]
    · rw [cursorSumUntil_of_stop Φ₀ _ ε v h]
      exact (hroot h).trans le_add_self

/-- The comparison up to a stopping rule, from two separate hypotheses: where `stop` holds the
second reading of what is left is at most `v`, and elsewhere the two readings of the request at
the cursor differ by at most `ε`. -/
theorem wpFold_le_wpFold_add_cursorSumUntil_of_stepThen_le [AddCommMonoid l] [PartialOrder l]
    [IsOrderedAddMonoid l] [CanonicallyOrderedAdd l] {Φ₀ : OpSpec P (S → l)}
    (hmono : Φ₀.Monotone) (hadd : Φ₀.Additive) (Φ₁ : OpSpec P (S → l)) (post : α → S → l)
    (x : FreeM P α) (stop : Cursor x → S → Bool) (ε v : Cursor x → S → l)
    (hstop : ∀ cursor s, stop cursor s = true → wpFold Φ₁ cursor.residual post s ≤ v cursor s)
    (hstep : ∀ cursor s, stop cursor s = false → stepThen Φ₁ Φ₁ post cursor.residual s ≤
      stepThen Φ₀ Φ₁ post cursor.residual s + ε cursor s) (s : S) :
    wpFold Φ₁ x post s ≤ wpFold Φ₀ x post s + cursorSumUntil Φ₀ x stop ε v s :=
  wpFold_le_wpFold_add_cursorSumUntil hmono hadd Φ₁ post x stop ε v
    (fun a next spine s hs => (hstep ⟨_, spine⟩ s hs).trans
      (add_le_add_left (hmono a (fun b s' => by
        cases hb : stop (spine.snoc b) s'
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl
        · simp only [↓reduceIte]; exact hstop (spine.snoc b) s' hb) s) _))
    s (hstop _ s)

/-- If every state where `bad` holds reads at least `c` from continuations that are at least `c`
on such states, then stopping at the first such state with worth `c` reads at most the value of
the program with `c` on the final states where `bad` holds. -/
theorem cursorSumUntil_const_le_wpFold [AddCommMonoid l] [PartialOrder l]
    [CanonicallyOrderedAdd l] {Φ : OpSpec P (S → l)} (hmono : Φ.Monotone) (bad : S → Bool)
    (c : l)
    (habs : ∀ (a : P.A) (k : P.B a → S → l) (s : S), bad s = true →
      (∀ b s', bad s' = true → c ≤ k b s') → c ≤ Φ a k s) :
    (x : FreeM P α) → (s : S) →
    cursorSumUntil Φ x (fun _ s => bad s) (fun _ _ => 0) (fun _ _ => c) s ≤
      wpFold Φ x (fun _ s => if bad s then c else 0) s := by
  have hbad : (x : FreeM P α) → (s : S) → bad s = true →
      c ≤ wpFold Φ x (fun _ s => if bad s then c else 0) s := by
    intro x
    induction x using FreeM.rec with
    | pure r => intro s hs; exact (ite_eq_left hs).ge
    | liftBind a next ih => intro s hs; exact habs a _ s hs fun b s' hs' => ih b s' hs'
  intro x
  induction x using FreeM.rec with
  | pure r =>
    intro s
    cases h : bad s
    · rw [cursorSumUntil_pure_of_not_stop Φ _ _ h]; exact zero_le
    · rw [cursorSumUntil_of_stop Φ _ _ _ h]; exact hbad _ s h
  | liftBind a next ih =>
    intro s
    cases h : bad s
    · rw [cursorSumUntil_liftBind_of_not_stop Φ _ _ h, zero_add]
      exact hmono a (fun b => ih b) s
    · rw [cursorSumUntil_of_stop Φ _ _ _ h]; exact hbad _ s h

/-- **Charges before a stopping rule, bounded by a potential.** Let `V budget` be a function of
the state such that, at each allowed request in a state where `bad` fails, the charge of the
request plus the reading of `V` at the reduced budget is at most `V` at the budget. Then the sum
of the charges over the cursors before `bad` first holds is at most `V` at the starting budget. -/
theorem cursorSumUntil_headCharge_le_of_isRollBound [AddCommMonoid l] [PartialOrder l]
    [IsOrderedAddMonoid l] [CanonicallyOrderedAdd l] {Φ : OpSpec P (S → l)} (hmono : Φ.Monotone)
    {B : Type*} (canRoll : P.A → B → Prop) (cost : P.A → B → B) (bad : S → Bool)
    (e : P.A → S → l) (V : B → S → l)
    (hpot : ∀ (a : P.A) (budget : B) (s : S), canRoll a budget → bad s = false →
      e a s + Φ a (fun _ => V (cost a budget)) s ≤ V budget s) :
    (x : FreeM P α) → (budget : B) → IsRollBound x budget canRoll cost → (s : S) →
    cursorSumUntil Φ x (fun _ s => bad s) (fun cursor => headCharge e cursor.residual)
      (fun _ _ => 0) s ≤ V budget s := by
  intro x
  induction x using FreeM.rec with
  | pure r =>
    intro budget _ s
    cases h : bad s
    · rw [cursorSumUntil_pure_of_not_stop Φ _ _ h]; exact zero_le
    · rw [cursorSumUntil_of_stop Φ _ _ _ h]; exact zero_le
  | liftBind a next ih =>
    intro budget hbound s
    cases h : bad s
    · rw [isRollBound_liftBind_iff] at hbound
      rw [cursorSumUntil_liftBind_of_not_stop Φ _ _ h]
      exact (add_le_add_right
        (hmono a (fun b => ih b (cost a budget) (hbound.2 b)) s) _).trans
        (hpot a budget s hbound.1 h)
    · rw [cursorSumUntil_of_stop Φ _ _ _ h]; exact zero_le

end Stateful

end FreeM

end PFunctor

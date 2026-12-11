/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Control.Monad.Writer
public import PolyFun.Control.Monad.ExactWP
public import Std.WP

/-!
# `WriterT` on core's weakest-precondition stack

This file lifts a `WPMonad` interpretation of a monad `m` to Mathlib's `WriterT ω m`, as core
does for `StateT`, `ReaderT`, `ExceptT` and `OptionT`. The assertion carrier `ω → Pred` takes
the log written so far. The interpretation appends the computation's output to that log before
passing it to the postcondition. In a `bind`, the first computation's log precedes the
continuation's log. At the empty log, the postcondition sees just the computation's output.
A postcondition that ignores its log argument gives the log-oblivious interpretation.

## Main definitions

- `WriterT.wpInstOf`: the `WP` interpretation of a writer computation, the base interpretation of
  its run with the accumulated log passed to the postcondition.
- `WriterT.wpMonadOf`: the `WPMonad` for explicit empty and append operations and their laws.
  It needs no `Monoid` instance on the log type.
- `WriterT.MonoidWP.instWPMonad`: the scoped interpretation for a log in a monoid.
- `WriterT.AppendWP.instWPMonad`: the scoped interpretation for a log combined by `++` from `∅`.
- `WriterT.instExactWPMonadWpMonadOf`: over an exact base, the writer interpretation is exact.

## Main statements

- `WriterT.lawfulMonad_monad` gives lawfulness over a lawful base when the empty log is a
  two-sided unit for an associative append.
- `Std.WP.Spec.tell_WriterT` specifies right multiplication of a monoid log by the output.
- `Std.WP.Spec.tell_WriterT_append` specifies appending the output to an append-based log.

## Implementation notes

Importing this file does not choose a writer interpretation. A client selects one with
`open scoped WriterT.MonoidWP` or `open scoped WriterT.AppendWP`, or installs an explicit
interpretation locally. The scope `WriterT.AppendWP` asks for core's `Std.Associative` and
`Std.LawfulIdentity` on `++` and `∅`, and also supplies the writer's `LawfulMonad` instance
(`WriterT.AppendWP.instLawfulMonad`, built from `WriterT.lawfulMonad_monad`).

`WriterT.instExactWPMonadWpMonadOf` provides exactness over an exact base for
`WriterT.wpMonadOf`. The global instance applies under either scope and with a local
interpretation.
The `@[spec]` rules for `tell`, `monadLift`, `mk` and `run` are registered in the same two scopes,
beside the entailments they wrap. Core's `vcgen` then uses them where the corresponding
writer scope is open.
-/

public section

universe u v w z

open Std.WP
open scoped Lean.Order

namespace WriterT

variable {m : Type u → Type v} {ω : Type u} {Pred : Type w} {EPred : Type z}
  [Assertion Pred] [Assertion EPred] {α β : Type u}

/-- `WriterT`'s `WP` interpretation: the base interpretation of the run, with the postcondition
told the log accumulated so far. -/
@[expose, instance_reducible]
def wpInstOf (append : ω → ω → ω) [WP (m (α × ω)) (α × ω) Pred EPred] :
    WP (WriterT ω m α) α (ω → Pred) EPred :=
  WP.ofApply (fun x post epost w => wp x.run (fun p => post p.1 (append w p.2)) epost)
    fun x _ _ _ _ hpost hepost w =>
      WP.wp_monotone (x := x.run) (fun p => hpost p.1 (append w p.2)) hepost

/-- The explicit writer interpretation exposes its accumulated-log equation. Not `@[simp]`: the
scoped readings state their own equations on core's `wp` (`WriterT.wp_apply_eq`,
`WriterT.AppendWP.wp_apply_eq`). -/
theorem wpInstOf_apply_eq (append : ω → ω → ω) [WP (m (α × ω)) (α × ω) Pred EPred]
    (x : WriterT ω m α) (post : α → ω → Pred) (epost : EPred) (w : ω) :
    (wpInstOf append).wp x post epost w =
      wp x.run (fun p => post p.1 (append w p.2)) epost :=
  congrFun (WP.ofApply_wp _ _ x post epost) w

/-! ## Lawful writer monads -/

/-- The writer monad of explicit log operations is lawful when `empty` is a two-sided unit of an
associative `append`. -/
theorem lawfulMonad_monad [Monad m] [LawfulMonad m] (empty : ω) (append : ω → ω → ω)
    (left_id : ∀ w, append empty w = w) (right_id : ∀ w, append w empty = w)
    (assoc : ∀ a b c, append (append a b) c = append a (append b c)) :
    @LawfulMonad (WriterT ω m) (WriterT.monad empty append) :=
  letI := WriterT.monad (M := m) empty append
  LawfulMonad.mk'
    (bind_pure_comp := fun _ _ => by ext; simp [right_id])
    (id_map := fun _ => by ext; simp)
    (pure_bind := fun _ _ => by ext; simp [left_id])
    (bind_assoc := fun _ _ _ => by ext; simp [assoc])

namespace AppendWP

/-- `List`'s identity for `++` at the spelling `∅` of the writer monad's empty log. Core states it
at `[]`, and instance search does not re-abstract the identity, an `outParam`, in the hypotheses
of the instances below, so they need the `∅` form. -/
scoped instance instLawfulIdentityListAppend {β : Type u} :
    Std.LawfulIdentity (α := List β) (· ++ ·) ∅ :=
  inferInstanceAs (Std.LawfulIdentity (α := List β) (· ++ ·) [])

/-- The writer monad of an append-based log is lawful. -/
scoped instance instLawfulMonad [Monad m] [LawfulMonad m] [EmptyCollection ω] [Append ω]
    [Std.Associative (α := ω) (· ++ ·)] [Std.LawfulIdentity (α := ω) (· ++ ·) ∅] :
    LawfulMonad (WriterT ω m) :=
  lawfulMonad_monad ∅ (· ++ ·) Std.LawfulLeftIdentity.left_id Std.LawfulRightIdentity.right_id
    Std.Associative.assoc

end AppendWP

variable [Monad m] [WPMonad m Pred EPred]

/-- Interpret a writer with explicit log operations. The lawfulness witness must use the
same `WriterT.monad empty append`; no monoid instance is installed on the log type. -/
@[expose, instance_reducible]
def wpMonadOf (empty : ω) (append : ω → ω → ω)
    (right_id : ∀ w, append w empty = w)
    (assoc : ∀ a b c, append (append a b) c = append a (append b c))
    [@LawfulMonad (WriterT ω m) (WriterT.monad empty append)] :
    letI := WriterT.monad (M := m) empty append
    WPMonad (WriterT ω m) (ω → Pred) EPred := by
  letI := WriterT.monad (M := m) empty append
  exact {
    toLawfulMonad := inferInstance
    toWP _ := wpInstOf append
    pure_le_wp_pure := fun {α} x post epost w => by
      rw [wpInstOf_apply_eq]
      change post x w ⊑ wp (pure (x, empty) : m (α × ω))
        (fun p => post p.1 (append w p.2)) epost
      simpa only [right_id] using
        WPMonad.le_wp_pure (m := m) (x, empty) (fun p => post p.1 (append w p.2)) epost
    bind_le_wp_bind := fun {α β} x f post epost w => by
      simp only [wpInstOf_apply_eq]
      change wp x.run (fun p => wp (f p.1).run
        (fun q => post q.1 (append (append w p.2) q.2)) epost) epost ⊑
          wp (x.run >>= fun p => (fun q : β × ω => (q.1, append p.2 q.2)) <$> (f p.1).run)
            (fun q => post q.1 (append w q.2)) epost
      refine Lean.Order.PartialOrder.rel_trans (WP.wp_monotone_post (x := x.run) fun p => ?_)
        (WPMonad.wp_wp_le_wp_bind x.run _ _ epost)
      simpa only [assoc] using WPMonad.wp_le_wp_map (fun q : β × ω => (q.1, append p.2 q.2))
        (f p.1).run (fun q => post q.1 (append w q.2)) epost }

/-- Over an exact base interpretation, the explicit writer interpretation is exact. -/
instance instExactWPMonadWpMonadOf [ExactWPMonad m Pred EPred] (empty : ω) (append : ω → ω → ω)
    (right_id : ∀ w, append w empty = w)
    (assoc : ∀ a b c, append (append a b) c = append a (append b c))
    [@LawfulMonad (WriterT ω m) (WriterT.monad empty append)] :
    letI := WriterT.monad (M := m) empty append
    @ExactWPMonad (WriterT ω m) (ω → Pred) EPred _ _ _
      (wpMonadOf empty append right_id assoc) := by
  let := WriterT.monad (M := m) empty append
  let := wpMonadOf (m := m) (Pred := Pred) (EPred := EPred) empty append right_id assoc
  exact ExactWPMonad.of_eq
    (fun {α} x post epost => by
      funext w
      rw [wpInstOf_apply_eq]
      change wp (pure (x, empty) : m (α × ω)) (fun p => post p.1 (append w p.2)) epost = post x w
      rw [ExactWPMonad.wp_pure, right_id])
    (fun {α β} x f post epost => by
      funext w
      simp only [wpInstOf_apply_eq]
      change wp (x.run >>= fun p => (fun q : β × ω => (q.1, append p.2 q.2)) <$> (f p.1).run)
          (fun q => post q.1 (append w q.2)) epost =
        wp x.run (fun p => wp (f p.1).run
          (fun q => post q.1 (append (append w p.2) q.2)) epost) epost
      simp only [ExactWPMonad.wp_bind, ExactWPMonad.wp_map, assoc])

/-- Writing a log fragment extends the accumulated log with the chosen append operation. -/
theorem le_wp_tell_of (append : ω → ω → ω) (out : ω)
    (post : PUnit → ω → Pred) (epost : EPred) :
    (fun w => post ⟨⟩ (append w out)) ⊑
      (wpInstOf append).wp (MonadWriter.tell out : WriterT ω m PUnit) post epost :=
  fun w => by
    rw [wpInstOf_apply_eq]
    exact WPMonad.le_wp_pure (m := m) (⟨⟩, out) (fun p => post p.1 (append w p.2)) epost

/-- Lifting with the chosen empty log leaves the accumulated prefix unchanged. -/
theorem le_wp_liftTell_of (empty : ω) (append : ω → ω → ω)
    (right_id : ∀ w, append w empty = w) (x : m α)
    (post : α → ω → Pred) (epost : EPred) :
    (fun w => wp x (fun a => post a w) epost) ⊑
      (wpInstOf append).wp ((WriterT.liftTell empty).monadLift x) post epost :=
  fun w => by
    rw [wpInstOf_apply_eq]
    have h := WPMonad.wp_le_wp_map (fun a => (a, empty)) x (fun p => post p.1 (append w p.2)) epost
    simp only [right_id] at h
    exact h

/-- Starting the accumulated-log interpretation at a left identity gives the base run. -/
theorem wp_run_eq_of (empty : ω) (append : ω → ω → ω)
    (left_id : ∀ w, append empty w = w) (x : WriterT ω m α)
    (post : α × ω → Pred) (epost : EPred) :
    wp x.run post epost = (wpInstOf append).wp x (fun a w => post (a, w)) epost empty := by
  simp only [wpInstOf_apply_eq, left_id]

/-! ## Append-based logs

`WriterT.AppendWP` interprets a log combined by `++` from `∅`, such as a list, under core's
`Std.Associative (· ++ ·)` and `Std.LawfulIdentity (· ++ ·) ∅`. -/

namespace AppendWP

variable [EmptyCollection ω] [Append ω] [Std.Associative (α := ω) (· ++ ·)]
  [Std.LawfulIdentity (α := ω) (· ++ ·) ∅]

/-- Opt-in writer interpretation for append-based logs: the postcondition is told the log
accumulated so far, extended on the right by `++`. -/
scoped instance instWPMonad : WPMonad (WriterT ω m) (ω → Pred) EPred :=
  wpMonadOf ∅ (· ++ ·) Std.LawfulRightIdentity.right_id Std.Associative.assoc

@[simp, grind =]
theorem wp_apply_eq (x : WriterT ω m α) (post : α → ω → Pred) (epost : EPred) (w : ω) :
    wp x post epost w = wp x.run (fun p => post p.1 (w ++ p.2)) epost :=
  wpInstOf_apply_eq (· ++ ·) x post epost w

/-- Writing to an append-based log extends the accumulated log on the right. -/
theorem le_wp_tell (out : ω) (post : PUnit → ω → Pred) (epost : EPred) :
    (fun w => post ⟨⟩ (w ++ out)) ⊑ wp (MonadWriter.tell out : WriterT ω m PUnit) post epost :=
  le_wp_tell_of (· ++ ·) out post epost

/-- A lifted base computation leaves an append-based log unchanged. -/
theorem le_wp_monadLift (x : m α) (post : α → ω → Pred) (epost : EPred) :
    (fun w => wp x (fun a => post a w) epost) ⊑
      wp (MonadLift.monadLift x : WriterT ω m α) post epost :=
  le_wp_liftTell_of ∅ (· ++ ·) Std.LawfulRightIdentity.right_id x post epost

/-- The append-based reading of a writer built from a base computation of pairs. Not `@[simp]`:
`simp` proves it from `wp_apply_eq` and `WriterT.run_mk`. -/
@[grind =]
theorem wp_mk_apply_eq (x : m (α × ω)) (post : α → ω → Pred) (epost : EPred) (w : ω) :
    wp (WriterT.mk x : WriterT ω m α) post epost w = wp x (fun p => post p.1 (w ++ p.2)) epost :=
  wp_apply_eq (WriterT.mk x) post epost w

/-- Running an append-based writer computation from the empty log. -/
theorem wp_run_eq (x : WriterT ω m α) (post : α × ω → Pred) (epost : EPred) :
    wp x.run post epost = wp x (fun a w => post (a, w)) epost ∅ :=
  wp_run_eq_of ∅ (· ++ ·) Std.LawfulLeftIdentity.left_id x post epost

end AppendWP

variable [Monoid ω]

namespace MonoidWP

/-- Opt-in writer interpretation for multiplicative monoid logs. -/
scoped instance instWPMonad : WPMonad (WriterT ω m) (ω → Pred) EPred :=
  wpMonadOf 1 (· * ·) mul_one mul_assoc

end MonoidWP

open scoped MonoidWP

@[simp, grind =]
theorem wp_apply_eq (x : WriterT ω m α) (post : α → ω → Pred) (epost : EPred) (w : ω) :
    wp x post epost w = wp x.run (fun p => post p.1 (w * p.2)) epost :=
  wpInstOf_apply_eq (· * ·) x post epost w

/-- Writing to the log advances the accumulated log the postcondition sees. -/
theorem le_wp_tell (out : ω) (post : PUnit → ω → Pred) (epost : EPred) :
    (fun w => post ⟨⟩ (w * out)) ⊑ wp (MonadWriter.tell out : WriterT ω m PUnit) post epost :=
  fun w => by
    rw [wp_apply_eq]
    exact WPMonad.le_wp_pure (m := m) (⟨⟩, out) (fun p => post p.1 (w * p.2)) epost

/-- A lifted base computation writes nothing. -/
theorem le_wp_monadLift (x : m α) (post : α → ω → Pred) (epost : EPred) :
    (fun w => wp x (fun a => post a w) epost) ⊑
      wp (MonadLift.monadLift x : WriterT ω m α) post epost :=
  fun w => by
    rw [wp_apply_eq]
    have h := WPMonad.wp_le_wp_map (fun a => (a, (1 : ω))) x (fun p => post p.1 (w * p.2)) epost
    simp only [mul_one] at h
    exact h

/-- The multiplicative reading of a writer built from a base computation of pairs. Not
`@[simp]`: `simp` proves it from `wp_apply_eq` and `WriterT.run_mk`. -/
@[grind =]
theorem wp_mk_apply_eq (x : m (α × ω)) (post : α → ω → Pred) (epost : EPred) (w : ω) :
    wp (WriterT.mk x : WriterT ω m α) post epost w = wp x (fun p => post p.1 (w * p.2)) epost :=
  wp_apply_eq (WriterT.mk x) post epost w

/-- Running a writer computation from the empty log. -/
theorem wp_run_eq (x : WriterT ω m α) (post : α × ω → Pred) (epost : EPred) :
    wp x.run post epost = wp x (fun a w => post (a, w)) epost 1 := by
  simp only [wp_apply_eq, one_mul]

end WriterT

/-! ## `vcgen` rules

The rules for `tell`, `monadLift`, `WriterT.mk` and `WriterT.run` wrap the entailments above. The
rules for multiplicative logs are stated for the interpretation of `WriterT.MonoidWP`, and the
rules for append-based logs for that of `WriterT.AppendWP`. Each set is registered in the scope of
its interpretation, so `vcgen` uses it exactly where that interpretation is installed. -/

namespace Std.WP

section WriterTSpec

open scoped WriterT.MonoidWP

variable {m : Type u → Type v} {ω : Type u} {Pred : Type w} {EPred : Type z} [Monad m] [Monoid ω]
  [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

/-- `tell` on a multiplicative log, read by `WriterT.MonoidWP`, multiplies the log on the right. -/
theorem Spec.tell_WriterT (out : ω) (post : PUnit → ω → Pred) {epost : EPred} :
    Triple (MonadWriter.tell out : WriterT ω m PUnit) (fun w => post ⟨⟩ (w * out)) post epost :=
  Triple.intro (WriterT.le_wp_tell out post epost)

/-- A lifted base computation leaves a multiplicative log unchanged. -/
theorem Spec.monadLift_WriterT {α : Type u} (x : m α) (post : α → ω → Pred) {epost : EPred} :
    Triple (MonadLift.monadLift x : WriterT ω m α)
      (fun w => wp x (fun a => post a w) epost) post epost :=
  Triple.intro (WriterT.le_wp_monadLift x post epost)

/-- `WriterT.mk x` on a multiplicative log multiplies in the log `x` returns. -/
theorem Spec.mk_WriterT {α : Type u} (x : m (α × ω)) (post : α → ω → Pred) {epost : EPred} :
    Triple (WriterT.mk x : WriterT ω m α)
      (fun w => wp x (fun p => post p.1 (w * p.2)) epost) post epost :=
  Triple.intro fun w =>
    Lean.Order.PartialOrder.rel_of_eq (WriterT.wp_mk_apply_eq x post epost w).symm

/-- Running a writer computation on a multiplicative log starts from the unit. -/
theorem Spec.run_WriterT {α : Type u} (x : WriterT ω m α) (post : α × ω → Pred)
    {epost : EPred} :
    Triple (x.run : m (α × ω)) (wp x (fun a w => post (a, w)) epost 1) post epost :=
  Triple.intro (by rw [WriterT.wp_run_eq])

end WriterTSpec

section WriterTAppendSpec

open scoped WriterT.AppendWP

variable {m : Type u → Type v} {ω : Type u} {Pred : Type w} {EPred : Type z} [Monad m]
  [EmptyCollection ω] [Append ω] [Std.Associative (α := ω) (· ++ ·)]
  [Std.LawfulIdentity (α := ω) (· ++ ·) ∅] [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred]

/-- `tell` on an append-based log, read by `WriterT.AppendWP`, extends the log on the right. -/
theorem Spec.tell_WriterT_append (out : ω) (post : PUnit → ω → Pred) {epost : EPred} :
    Triple (MonadWriter.tell out : WriterT ω m PUnit) (fun w => post ⟨⟩ (w ++ out)) post epost :=
  Triple.intro (WriterT.AppendWP.le_wp_tell out post epost)

/-- A lifted base computation leaves an append-based log unchanged. -/
theorem Spec.monadLift_WriterT_append {α : Type u} (x : m α) (post : α → ω → Pred)
    {epost : EPred} :
    Triple (MonadLift.monadLift x : WriterT ω m α)
      (fun w => wp x (fun a => post a w) epost) post epost :=
  Triple.intro (WriterT.AppendWP.le_wp_monadLift x post epost)

/-- `WriterT.mk x` on an append-based log appends the log `x` returns. -/
theorem Spec.mk_WriterT_append {α : Type u} (x : m (α × ω)) (post : α → ω → Pred)
    {epost : EPred} :
    Triple (WriterT.mk x : WriterT ω m α)
      (fun w => wp x (fun p => post p.1 (w ++ p.2)) epost) post epost :=
  Triple.intro fun w =>
    Lean.Order.PartialOrder.rel_of_eq (WriterT.AppendWP.wp_mk_apply_eq x post epost w).symm

/-- Running an append-based writer computation starts from the empty log. -/
theorem Spec.run_WriterT_append {α : Type u} (x : WriterT ω m α) (post : α × ω → Pred)
    {epost : EPred} :
    Triple (x.run : m (α × ω)) (wp x (fun a w => post (a, w)) epost ∅) post epost :=
  Triple.intro (by rw [WriterT.AppendWP.wp_run_eq])

end WriterTAppendSpec

end Std.WP

namespace WriterT.MonoidWP

attribute [scoped spec] Std.WP.Spec.tell_WriterT Std.WP.Spec.monadLift_WriterT
  Std.WP.Spec.mk_WriterT Std.WP.Spec.run_WriterT

end WriterT.MonoidWP

namespace WriterT.AppendWP

attribute [scoped spec] Std.WP.Spec.tell_WriterT_append Std.WP.Spec.monadLift_WriterT_append
  Std.WP.Spec.mk_WriterT_append Std.WP.Spec.run_WriterT_append

end WriterT.AppendWP

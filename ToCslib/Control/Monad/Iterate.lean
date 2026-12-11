/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Init.Control.Lawful.Basic

/-!
# Bounded iteration of a monadic step

`Nat.iterateM n f a` runs the step `f : α → m α` `n` times from `a`, passing each result to the next
step. Unlike `Nat.iterate`, it takes the count first and unfolds at its last step: the recursion
runs `n` steps and then one more, `iterateM (n + 1) f a = iterateM n f a >>= f`. In a lawful monad
the loop can equally be unfolded at its first step (`Nat.iterateM_succ_bind`).

## Main definitions

* `Nat.iterateM`: `n` steps of a monadic function from a starting value.

## Main statements

* `Nat.iterateM_succ_bind`: in a lawful monad, `n + 1` steps run one step and then `n` more.
* `Nat.map_iterateM_of_leftInverse`: mapping the result of a loop by `h` is the loop of the step
  conjugated by `h` and a left inverse `g` of `h`, from the image of the start under `h`.
* `Nat.exists_iterateM_eq_val_map`: if every step from a value satisfying `p` factors through
  the subtype of `p`, then so does the whole loop. This states, without a notion of support, that
  every result of the loop satisfies `p`.

## Implementation notes

The body of `Nat.iterateM` is exposed, so its two equations hold by `rfl` for importers. The
definition and the names of its two unfolding lemmas follow `Cslib.OracleComp.iterate` in
cslib-frontier (`CslibFrontier/Languages/Probabilistic/Iteration.lean`), which is the same
recursion at the monad `OracleComp spec`, with `iterate_succ` and `iterate_succ_bind`. The two
loops have the same equations, so they agree by induction on `n`.
-/

public section

universe u v

namespace Nat

variable {m : Type u → Type v} {α : Type u}

/-- Run the step `f` `n` times from `a`, passing each result to the next step: `iterateM 0 f a`
is `pure a`, and `iterateM (n + 1) f a` runs `n` steps and then `f` once more. -/
@[expose]
def iterateM [Pure m] [Bind m] : Nat → (α → m α) → α → m α
  | 0, _, a => pure a
  | n + 1, f, a => iterateM n f a >>= f

@[simp]
theorem iterateM_zero [Pure m] [Bind m] (f : α → m α) (a : α) : iterateM 0 f a = pure a := rfl

theorem iterateM_succ [Pure m] [Bind m] (n : Nat) (f : α → m α) (a : α) :
    iterateM (n + 1) f a = iterateM n f a >>= f := rfl

/-- In a lawful monad, `n + 1` steps run one step and then `n` steps from its result. -/
theorem iterateM_succ_bind [Monad m] [LawfulMonad m] (n : Nat) (f : α → m α) (a : α) :
    iterateM (n + 1) f a = f a >>= iterateM n f := by
  induction n generalizing a with
  | zero => rw [iterateM_succ, iterateM_zero, pure_bind]; exact (bind_pure (f a)).symm
  | succ n ih => rw [iterateM_succ, ih, bind_assoc]; rfl

/-- Mapping the result of a loop by `h` is the loop of the step conjugated by `h` and a left inverse
`g` of `h`, run from the image of the start. The left inverse lets each conjugated step read back
the value that the previous step returned. -/
theorem map_iterateM_of_leftInverse [Monad m] [LawfulMonad m] {β : Type u} {f : α → m α}
    {g : β → α} {h : α → β} (hgh : Function.LeftInverse g h) (n : Nat) (a : α) :
    h <$> iterateM n f a = iterateM n (fun b => h <$> f (g b)) (h a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterateM_succ, iterateM_succ, ← ih, map_bind, bind_map_left]
    simp only [hgh _]

/-- If every step from a value satisfying `p` factors through the subtype of `p`, then `n` steps
from such a value factor through it too. This states, without a notion of support, that every
result of the loop satisfies `p`. -/
theorem exists_iterateM_eq_val_map [Monad m] [LawfulMonad m] {p : α → Prop} {f : α → m α}
    (hf : ∀ a, p a → ∃ y : m {b // p b}, f a = Subtype.val <$> y) (n : Nat) {a : α} (ha : p a) :
    ∃ y : m {b // p b}, iterateM n f a = Subtype.val <$> y := by
  induction n with
  | zero => exact ⟨pure ⟨a, ha⟩, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    have hstep (b : {b // p b}) : ∃ z : m {b // p b}, f b.1 = Subtype.val <$> z := hf b.1 b.2
    refine ⟨y >>= fun b => Classical.choose (hstep b), ?_⟩
    rw [iterateM_succ, hy, bind_map_left, map_bind]
    exact bind_congr fun b => Classical.choose_spec (hstep b)

end Nat

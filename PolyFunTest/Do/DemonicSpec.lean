/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Do.Support
public import PolyFun.PFunctor.Free.Do

/-!
# Opaque programs under a support interpretation

The demonic rules apply only in their scope. A bind, a primitive operation and a user-supplied
specification still take precedence. Both branches of a transformer carry support hypotheses.
-/

public section

open Std.WP PFunctor MonadAttach
open scoped PFunctor.FreeM.DemonicWP
set_option experimental.vcgen true

variable {P : PFunctor.{0, 0}} {α β : Type}

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    ⦃ True ⦄ x ⦃ fun a => a < 8 ⦄ := by
  fail_if_success vcgen
  exact (FreeM.DemonicWP.triple_iff_allOutputs _ _ _ _).mpr fun _ => h

open scoped MonadAttach.DemonicSpec

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : FreeM P Nat) ⦃ fun r => r ≤ 8 ⦄ := by
  vcgen
  grind

example (a : P.A) (p : P.B a → Prop) (h : ∀ b, p b) :
    ⦃ True ⦄ FreeM.lift (P := P) a ⦃ fun b => p b ⦄ := by
  vcgen
  rename_i b
  exact h b

example (x : FreeM P Nat) (h : ⦃ True ⦄ x ⦃ fun a => a ≤ 3 ⦄) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : FreeM P Nat) ⦃ fun r => r ≤ 5 ⦄ := by
  vcgen [h]
  grind

example (x : OptionT (FreeM P) β) (f : β → OptionT (FreeM P) α)
    (q : β → Prop) (p : α → Prop)
    (hx : ∀ o ∈ support x.run, ∃ b, o = some b ∧ q b)
    (hf : ∀ b, q b → ∀ o ∈ support (f b).run, ∃ a, o = some a ∧ p a) :
    ∀ o ∈ support (x >>= f).run, ∃ a, o = some a ∧ p a := by
  refine (FreeM.DemonicWP.wp_eq_allOutputs (x >>= f).run
    (fun o => ∃ a, o = some a ∧ p a) Lean.Order.bot).mp ?_
  vcgen <;> grind

example (x : ExceptT Nat (FreeM P) α) (p : α → Prop)
    (he : ∀ e, .error e ∈ support x.run → e ≤ 1)
    (ha : ∀ a, .ok a ∈ support x.run → p a) :
    ⦃ True ⦄ x ⦃ p; (fun e => e ≤ 1, ()) ⦄ := by
  vcgen <;> grind

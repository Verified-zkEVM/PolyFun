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

Each rule is passed to `vcgen` for one program. The proofs run through free programs and through an
abstract lawful monad, so they fail if a rule is stated for one interpretation only, and through
binds, so they fail if a rule loses the support hypothesis of the value it introduces.
-/

public section

open Std.WP PFunctor MonadAttach MonadAttach.DemonicSpec
set_option experimental.vcgen true

/-! ## Free programs -/

section Free

open scoped PFunctor.FreeM.DemonicWP

variable {P : PFunctor.{0, 0}} {α β : Type}

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : FreeM P Nat) ⦃ fun r => r ≤ 8 ⦄ := by
  fail_if_success vcgen
  vcgen [ofSupport x]
  grind

/- Both branches of a transformer carry support hypotheses, for a program and for a family. -/
example (x : OptionT (FreeM P) β) (f : β → OptionT (FreeM P) α)
    (q : β → Prop) (p : α → Prop)
    (hx : ∀ o ∈ support x.run, ∃ b, o = some b ∧ q b)
    (hf : ∀ b, q b → ∀ o ∈ support (f b).run, ∃ a, o = some a ∧ p a) :
    ∀ o ∈ support (x >>= f).run, ∃ a, o = some a ∧ p a := by
  refine (FreeM.DemonicWP.wp_eq_allOutputs (x >>= f).run
    (fun o => ∃ a, o = some a ∧ p a) Lean.Order.bot).mp ?_
  vcgen [optionT x, fun b => optionT (f b)] <;> grind

/- The error keeps its value. -/
example (x : ExceptT Nat (FreeM P) α) (p : α → Prop)
    (he : ∀ e, .error e ∈ support x.run → e ≤ 1)
    (ha : ∀ a, .ok a ∈ support x.run → p a) :
    ⦃ True ⦄ x ⦃ p; estack⟨fun e => e ≤ 1⟩ ⦄ := by
  vcgen [exceptT x] <;> grind

end Free

/-! ## An abstract base -/

section Abstract

universe v

variable {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]

open scoped MonadAttach.DemonicWP

example (x : m Nat) (h : ∀ a ∈ support x, a < 8) :
    ∀ r ∈ support (do let a ← x; pure (a + 1)), r ≤ 8 := by
  rw [forall_support_iff_wp]
  vcgen [ofSupport x]
  grind

/-- Zero at zero, and the program `x` elsewhere. -/
def pick (x : m Nat) : Nat → m Nat
  | 0 => pure 0
  | _ + 1 => x

/- A rule applied to its program leaves the definition to `vcgen`. Unapplied, it takes the call to
`pick` as opaque and loses the cases. -/
example (x : m Nat) (h : ∀ a ∈ support x, a = 0) (n : Nat) :
    ⦃ True ⦄ pick x n ⦃ fun a => a = 0 ⦄ := by
  fail_if_success (vcgen [pick, ofSupport]; grind)
  vcgen [pick, ofSupport x]
  grind

/- The state rule introduces the final state together with the value, and `modify` between two
opaque actions keeps its own rule. -/
example (x : StateT Nat m Nat) (h : ∀ s, ∀ r ∈ support (x.run s), r.1 ≤ s ∧ r.2 = s + 1) :
    ⦃ fun s => s = 0 ⦄ (do let a ← x; modify (· + a); let b ← x; pure (a + b))
      ⦃ fun r s => r ≤ 1 ∧ s = 2 ⦄ := by
  vcgen [stateT x] <;> grind

example (x : ReaderT Nat m Nat) (h : ∀ r, ∀ a ∈ support (x.run r), a < r) :
    ⦃ fun r => r = 8 ⦄ (do let a ← x; let r ← read; pure (a + r)) ⦃ fun a _ => a < 16 ⦄ := by
  vcgen [readerT x]
  grind

/- An opaque base program lifted into a stack takes the base rule. -/
example (x : m Nat) (h : ∀ a ∈ support x, a < 8) :
    ⦃ fun s => s = 0 ⦄ (do let a ← x; modify (· + a) : StateT Nat m PUnit)
      ⦃ fun _ s => s < 8 ⦄ := by
  vcgen [ofSupport x]
  grind

end Abstract

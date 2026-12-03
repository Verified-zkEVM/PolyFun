/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Do.Fixtures
public import PolyFun.PFunctor.Free.Do
public import PolyFun.Control.Monad.WriterT.WP

/-!
# Exact weakest preconditions under `simp`

`ExactWPMonad` is found for every exact construction — an ordered algebra installed locally,
core's transformer lifts over it, the demonic and angelic support readings, and the scoped
free-program readings — and its equational set normalizes core's `wp` itself: after `simp`, goals
keep core's head, with no algebra value or support judgment in the result. The base monad is
`Det` of `PolyFunTest.Do.Fixtures`, a fresh copy of `Id`, so that no global core instance competes
with the one that its scope installs.
-/

public section

open Std.WP

namespace PolyFunTest.Exact

open scoped PolyFunTest.Det.ENatWP

/-! ## Instances -/

example : ExactWPMonad Det ℕ∞ EStack⟨⟩ := inferInstance
example {σ : Type} : ExactWPMonad (StateT σ Det) (σ → ℕ∞) EStack⟨⟩ := inferInstance
example {ρ : Type} : ExactWPMonad (ReaderT ρ Det) (ρ → ℕ∞) EStack⟨⟩ := inferInstance
example : ExactWPMonad (OptionT Det) ℕ∞ EStack⟨Unit → ℕ∞⟩ := inferInstance
example {ε : Type} : ExactWPMonad (ExceptT ε Det) ℕ∞ EStack⟨ε → ℕ∞⟩ :=
  inferInstance

example : @ExactWPMonad SetM Prop EStack⟨⟩ _ _ _ (MonadAttach.toWPMonadDemonic (m := SetM)) :=
  inferInstance
example : @ExactWPMonad SetM Prop EStack⟨⟩ _ _ _ (MonadAttach.toWPMonadAngelic (m := SetM)) :=
  inferInstance

/-! Core's lifts stack, and exactness stacks with them. -/
example {σ : Type} : ExactWPMonad (StateT σ (OptionT Det)) (σ → ℕ∞) EStack⟨Unit → ℕ∞⟩ :=
  inferInstance
example {ρ ε : Type} :
    ExactWPMonad (ReaderT ρ (ExceptT ε Det)) (ρ → ℕ∞) EStack⟨ε → ℕ∞⟩ :=
  inferInstance

section Writer
open scoped WriterT.MonoidWP
variable {ω : Type} [Monoid ω]

/-! Exactness of the writer reading is the global instance keyed on `WriterT.wpMonadOf`; the scope
registers none of its own. -/
example : ExactWPMonad (WriterT ω Det) (ω → ℕ∞) EStack⟨⟩ := inferInstance
example {σ : Type} : ExactWPMonad (StateT σ (WriterT ω Det)) (σ → ω → ℕ∞) EStack⟨⟩ :=
  inferInstance

/-- `tell` shifts the log the postcondition is shown: the content of indexing the carrier by
`ω`, and the analogue of `StateT`'s postcondition seeing the final state. -/
example (w₀ : ω) (post : PUnit → ω → ℕ∞) :
    wp (MonadWriter.tell w₀ : WriterT ω Det PUnit) post estack⟨⟩ = fun w => post ⟨⟩ (w * w₀) :=
  funext fun w => (WriterT.wp_apply_eq _ post _ w).trans
    (ExactWPMonad.wp_pure (m := Det) (PUnit.unit, w₀) (fun p => post p.1 (w * p.2)) estack⟨⟩)
end Writer

section WriterAppend
open scoped WriterT.AppendWP

example {β : Type} : ExactWPMonad (WriterT (List β) Det) (List β → ℕ∞) EStack⟨⟩ := inferInstance
end WriterAppend

section FreeDemonic
open scoped PFunctor.FreeM.DemonicWP
example (P : PFunctor.{0, 0}) : ExactWPMonad (PFunctor.FreeM P) Prop EStack⟨⟩ := inferInstance

/-! The `Prop`-valued facts of the demonic reading are global instances keyed on
`MonadAttach.toWPMonadDemonic`, so the scope finds them without registering its own. -/
example (P : PFunctor.{0, 0}) {α : Type} (x : PFunctor.FreeM P α) : WPConjunctive x :=
  inferInstance
example (P : PFunctor.{0, 0}) : LawfulWPMonadAttach (PFunctor.FreeM P) Prop EStack⟨⟩ :=
  inferInstance
end FreeDemonic

section FreeAngelic
open scoped PFunctor.FreeM.AngelicWP
example (P : PFunctor.{0, 0}) : ExactWPMonad (PFunctor.FreeM P) Prop EStack⟨⟩ := inferInstance
end FreeAngelic

/-! ## Normalization keeps core's head -/

/-- A `do` block normalizes to nested `wp` of its draws. -/
example (a : Det Nat) (b : Nat → Det Nat) (post : Nat → ℕ∞) :
    wp (do let x ← a; let y ← b x; pure (x + y) : Det Nat) post estack⟨⟩ =
      wp a (fun x => wp (b x) (fun y => post (x + y)) estack⟨⟩) estack⟨⟩ := by
  simp only [ExactWPMonad.wp_bind, ExactWPMonad.wp_pure]

/-- Maps fuse into the postcondition and branches move outward. -/
example (c : Bool) (a b : Det Nat) (f : Nat → Nat) (post : Nat → ℕ∞) :
    wp (f <$> if c then a else b) post estack⟨⟩ =
      if c then wp a (fun x => post (f x)) estack⟨⟩
      else wp b (fun x => post (f x)) estack⟨⟩ := by
  simp only [ExactWPMonad.wp_map, ExactWPMonad.wp_ite]

/-- `simp` keeps core's `wp` rather than unfolding it to the algebra's value: `toWPMonad_wp` is a
lemma, not a normalization. -/
example (a : Det Nat) (post : Nat → ℕ∞) :
    wp (a >>= fun x => pure (x + 1)) post estack⟨⟩ =
      wp a (fun x => post (x + 1)) estack⟨⟩ := by
  simp

/-- A stateful program normalizes through core's `StateT` lift. -/
example (a : Det Nat) (post : Nat → Nat → ℕ∞) (s : Nat) :
    wp (do let x ← StateT.lift a; modify (· + x); pure x : StateT Nat Det Nat) post
        estack⟨⟩ s =
      wp a (fun x => post x (s + x)) estack⟨⟩ := by
  simp [StateT.run_lift, StateT.run_modify]

/-- The failure branch of `OptionT` reaches the exception postcondition exactly. -/
example (a : Det Nat) (post : Nat → ℕ∞) (epost : EStack⟨Unit → ℕ∞⟩) :
    wp (do let x ← OptionT.lift a; if x = 0 then failure else pure x : OptionT Det Nat) post
        epost =
      wp a (fun x => if x = 0 then epost.fst () else post x) estack⟨⟩ := by
  simp only [ExactWPMonad.wp_bind, ExactWPMonad.wp_ite, ExactWPMonad.wp_pure,
    OptionT.wp_apply_eq, OptionT.run_lift, OptionT.run_failure, Lean.Order.pushOption_some,
    Lean.Order.pushOption_none]

/-- On an abstract exact monad, one `simp` call uses `wp_map`, `wp_bind`, and `wp_seq` to
reach the three opaque computation leaves: the canary behind the automation contract of
`PolyFun/Control/Monad/ExactWP.lean`. -/
example {m : Type → Type} [Monad m] [WPMonad m ℕ∞ EStack⟨⟩] [ExactWPMonad m ℕ∞ EStack⟨⟩]
    {α β γ δ : Type} (mf : m (α → β)) (x : m α) (k : β → m γ) (h : γ → δ)
    (post : δ → ℕ∞) (e : EStack⟨⟩) :
    wp (h <$> ((mf <*> x) >>= k)) post e =
      wp mf (fun f => wp x (fun a => wp (k (f a)) (fun c => post (h c)) e) e) e := by
  simp

/-- An upper bound through a bind, which the inequational laws alone do not give. -/
example (a : Det Nat) (b : Nat → Det Nat) (post : Nat → ℕ∞) (c : ℕ∞)
    (h : ∀ x, wp (b x) post estack⟨⟩ ≤ c) (ha : ∀ g : Nat → ℕ∞, (∀ x, g x ≤ c) →
      wp a g estack⟨⟩ ≤ c) :
    wp (a >>= b) post estack⟨⟩ ≤ c := by
  rw [ExactWPMonad.wp_bind]
  exact ha _ h

section Demonic

open scoped PolyFunTest.SetMDemonicWP

/-- The demonic reading normalizes as a predicate transformer, not as its judgment: `simp` drives
core's `wp` inward through the program. -/
example (x : SetM Nat) (f : Nat → SetM Nat) (p : Nat → Prop) :
    wp (x >>= fun a => (· + 1) <$> f a) p estack⟨⟩ =
      wp x (fun a => wp (f a) (fun b => p (b + 1)) estack⟨⟩) estack⟨⟩ := by
  simp

/-- `simp` leaves the `wp` of an opaque program alone: `MonadAttach.toWPMonadDemonic_wp` is a
lemma, not a normalization. -/
example (x : SetM Nat) (p : Nat → Prop) (h : wp x p estack⟨⟩) : MonadAttach.AllOutputs p x := by
  fail_if_success simp at h
  rwa [MonadAttach.toWPMonadDemonic_wp] at h

end Demonic

section FreeDemonicNormalization

open scoped PFunctor.FreeM.DemonicWP

/-- The same under the demonic reading of free programs. -/
example (P : PFunctor.{0, 0}) (x : PFunctor.FreeM P Nat) (p : Nat → Prop) :
    wp ((· + 1) <$> x) p estack⟨⟩ = wp x (fun a => p (a + 1)) estack⟨⟩ := by
  simp

example (P : PFunctor.{0, 0}) (x : PFunctor.FreeM P Nat) (p : Nat → Prop)
    (h : wp x p estack⟨⟩) : MonadAttach.AllOutputs p x := by
  fail_if_success simp at h
  rwa [PFunctor.FreeM.DemonicWP.wp_eq_allOutputs] at h

end FreeDemonicNormalization

/-- The sum-elimination rule lets the two arms live in different universes. -/
example {Prog : Type} {Value : Type} {Pred : Type} {EPred : Type} [Assertion Pred]
    [Assertion EPred] [WP Prog Value Pred EPred] {γ : Type 1} {δ : Type 2} (s : γ ⊕ δ)
    (f : γ → Prog) (g : δ → Prog) (post : Value → Pred) (epost : EPred) :
    wp (s.elim f g) post epost =
      s.elim (fun c => wp (f c) post epost) (fun d => wp (g d) post epost) := by
  simp only [Std.WP.wp_sum_elim]

end PolyFunTest.Exact

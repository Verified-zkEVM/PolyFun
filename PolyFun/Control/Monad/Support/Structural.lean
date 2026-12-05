/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Support

/-!
# Support rules for branching and sequencing

This file gives rules at conditionals, eliminators, `map` and the applicative operators for
core's `MonadAttach.CanReturn` and for `MonadAttach.support` and the output judgments
`MonadAttach.AllOutputs`, `MonadAttach.SomeOutput` and `MonadAttach.NoOutput`, defined in
`PolyFun/Control/Monad/Support.lean`. A branch selects one computation, and its support rules
therefore need only `MonadAttach`. Conditionals have direct rules for `CanReturn`,
`AllOutputs`, `SomeOutput`, and `NoOutput`. For `Option.elim` and `Sum.elim`, the rules
describe which branch to check for each constructor. For a `NoOutput` goal on either
eliminator, rewrite with `noOutput_iff_allOutputs_not` and use the corresponding `AllOutputs`
rule. For a `match` expression, split on the scrutinee.

The applicative rules use exact support in a lawful monad. In `x <* y`, each possible output
of `x` survives exactly when `y` has some output. Dually, in `x *> y` each possible output
of `y` requires some output of `x`. This explains the implication in `allOutputs_seqLeft`
and the conjunction in `someOutput_seqLeft`. When `y` has empty support, every universal
postcondition on `x <* y` holds vacuously.

## Implementation notes

`simp` uses the branching and applicative rules in this file. The `CanReturn` rules for
`Option.elim` and `Sum.elim` are also registered with `grind`. For conditionals, `grind` uses
case splitting. In `<*` and `*>` the second operand sits under a thunk, outside the patterns
these rules can index. The judgment rules use `simp` to avoid instantiating their output
quantifiers during `grind` search.
-/

@[expose] public section

universe u v w w'

namespace MonadAttach

variable {m : Type u → Type v} {α β : Type u} {γ : Type w} {δ : Type w'}

/-! ## Branching -/

section Branching

variable [MonadAttach m]

@[simp]
theorem canReturn_ite (c : Prop) [Decidable c] (x y : m α) (a : α) :
    CanReturn (if c then x else y) a ↔ if c then CanReturn x a else CanReturn y a := by
  split <;> rfl

@[simp]
theorem canReturn_dite (c : Prop) [Decidable c] (x : c → m α) (y : ¬ c → m α) (a : α) :
    CanReturn (if h : c then x h else y h) a ↔
      if h : c then CanReturn (x h) a else CanReturn (y h) a := by
  split <;> rfl

@[simp, grind =]
theorem canReturn_option_elim (o : Option γ) (x : m α) (f : γ → m α) (a : α) :
    CanReturn (o.elim x f) a ↔
      (o = none → CanReturn x a) ∧ ∀ c, o = some c → CanReturn (f c) a := by
  cases o <;> simp

@[simp, grind =]
theorem canReturn_sum_elim (s : γ ⊕ δ) (f : γ → m α) (g : δ → m α) (a : α) :
    CanReturn (s.elim f g) a ↔
      (∀ c, s = .inl c → CanReturn (f c) a) ∧ ∀ d, s = .inr d → CanReturn (g d) a := by
  cases s <;> simp

@[simp]
theorem allOutputs_ite (c : Prop) [Decidable c] (p : α → Prop) (x y : m α) :
    AllOutputs p (if c then x else y) ↔ if c then AllOutputs p x else AllOutputs p y := by
  split <;> rfl

@[simp]
theorem allOutputs_dite (c : Prop) [Decidable c] (p : α → Prop) (x : c → m α)
    (y : ¬ c → m α) :
    AllOutputs p (if h : c then x h else y h) ↔
      if h : c then AllOutputs p (x h) else AllOutputs p (y h) := by
  split <;> rfl

@[simp]
theorem someOutput_ite (c : Prop) [Decidable c] (p : α → Prop) (x y : m α) :
    SomeOutput p (if c then x else y) ↔ if c then SomeOutput p x else SomeOutput p y := by
  split <;> rfl

@[simp]
theorem someOutput_dite (c : Prop) [Decidable c] (p : α → Prop) (x : c → m α)
    (y : ¬ c → m α) :
    SomeOutput p (if h : c then x h else y h) ↔
      if h : c then SomeOutput p (x h) else SomeOutput p (y h) := by
  split <;> rfl

@[simp]
theorem noOutput_ite (c : Prop) [Decidable c] (p : α → Prop) (x y : m α) :
    NoOutput p (if c then x else y) ↔ if c then NoOutput p x else NoOutput p y := by
  split <;> rfl

@[simp]
theorem noOutput_dite (c : Prop) [Decidable c] (p : α → Prop) (x : c → m α)
    (y : ¬ c → m α) :
    NoOutput p (if h : c then x h else y h) ↔
      if h : c then NoOutput p (x h) else NoOutput p (y h) := by
  split <;> rfl

@[simp]
theorem allOutputs_option_elim (o : Option γ) (p : α → Prop) (x : m α) (f : γ → m α) :
    AllOutputs p (o.elim x f) ↔
      (o = none → AllOutputs p x) ∧ ∀ c, o = some c → AllOutputs p (f c) := by
  cases o <;> simp

@[simp]
theorem someOutput_option_elim (o : Option γ) (p : α → Prop) (x : m α) (f : γ → m α) :
    SomeOutput p (o.elim x f) ↔
      (o = none → SomeOutput p x) ∧ ∀ c, o = some c → SomeOutput p (f c) := by
  cases o <;> simp

@[simp]
theorem allOutputs_sum_elim (s : γ ⊕ δ) (p : α → Prop) (f : γ → m α) (g : δ → m α) :
    AllOutputs p (s.elim f g) ↔
      (∀ c, s = .inl c → AllOutputs p (f c)) ∧ ∀ d, s = .inr d → AllOutputs p (g d) := by
  cases s <;> simp

@[simp]
theorem someOutput_sum_elim (s : γ ⊕ δ) (p : α → Prop) (f : γ → m α) (g : δ → m α) :
    SomeOutput p (s.elim f g) ↔
      (∀ c, s = .inl c → SomeOutput p (f c)) ∧ ∀ d, s = .inr d → SomeOutput p (g d) := by
  cases s <;> simp

end Branching

/-! ## Functor and applicative structure -/

section Applicative

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

@[simp]
theorem someOutput_map (p : β → Prop) (f : α → β) (x : m α) :
    SomeOutput p (f <$> x) ↔ SomeOutput (p ∘ f) x := by
  change (∃ a ∈ support (f <$> x), p a) ↔ ∃ a ∈ support x, p (f a)
  simp only [support_map, Set.exists_mem_image]

@[simp]
theorem noOutput_map (p : β → Prop) (f : α → β) (x : m α) :
    NoOutput p (f <$> x) ↔ NoOutput (p ∘ f) x :=
  allOutputs_map (fun b => ¬ p b) f x

@[simp]
theorem allOutputs_seq (p : β → Prop) (f : m (α → β)) (x : m α) :
    AllOutputs p (f <*> x) ↔ AllOutputs (fun g => AllOutputs (p ∘ g) x) f := by
  rw [seq_eq_bind_map, allOutputs_bind]
  simp only [allOutputs_map]
  exact Iff.rfl

@[simp]
theorem someOutput_seq (p : β → Prop) (f : m (α → β)) (x : m α) :
    SomeOutput p (f <*> x) ↔ SomeOutput (fun g => SomeOutput (p ∘ g) x) f := by
  rw [seq_eq_bind_map, someOutput_bind]
  simp only [someOutput_map]
  exact Iff.rfl

@[simp]
theorem canReturn_seqLeft_iff {x : m α} {y : m β} {a : α} :
    CanReturn (x <* y) a ↔ CanReturn x a ∧ ∃ b, CanReturn y b := by
  rw [seqLeft_eq_bind]
  grind

@[simp]
theorem canReturn_seqRight_iff {x : m α} {y : m β} {b : β} :
    CanReturn (x *> y) b ↔ (∃ a, CanReturn x a) ∧ CanReturn y b := by
  rw [seqRight_eq_bind]
  grind

@[simp]
theorem support_seqLeft (x : m α) (y : m β) :
    support (x <* y) = {a | a ∈ support x ∧ (support y).Nonempty} := by
  ext a
  simp [Set.Nonempty]

@[simp]
theorem support_seqRight (x : m α) (y : m β) :
    support (x *> y) = {b | (support x).Nonempty ∧ b ∈ support y} := by
  ext b
  simp [Set.Nonempty]

@[simp]
theorem allOutputs_seqLeft (p : α → Prop) (x : m α) (y : m β) :
    AllOutputs p (x <* y) ↔ ((∃ b, CanReturn y b) → AllOutputs p x) := by
  simp only [AllOutputs, canReturn_seqLeft_iff]
  exact ⟨fun h hy a ha => h a ⟨ha, hy⟩, fun h a ⟨ha, hy⟩ => h hy a ha⟩

@[simp]
theorem allOutputs_seqRight (p : β → Prop) (x : m α) (y : m β) :
    AllOutputs p (x *> y) ↔ ((∃ a, CanReturn x a) → AllOutputs p y) := by
  simp only [AllOutputs, canReturn_seqRight_iff]
  exact ⟨fun h hx b hb => h b ⟨hx, hb⟩, fun h b ⟨hx, hb⟩ => h hx b hb⟩

@[simp]
theorem someOutput_seqLeft (p : α → Prop) (x : m α) (y : m β) :
    SomeOutput p (x <* y) ↔ SomeOutput p x ∧ ∃ b, CanReturn y b := by
  simp only [SomeOutput, canReturn_seqLeft_iff]
  exact ⟨fun ⟨a, ⟨ha, hy⟩, hp⟩ => ⟨⟨a, ha, hp⟩, hy⟩, fun ⟨⟨a, ha, hp⟩, hy⟩ => ⟨a, ⟨ha, hy⟩, hp⟩⟩

@[simp]
theorem someOutput_seqRight (p : β → Prop) (x : m α) (y : m β) :
    SomeOutput p (x *> y) ↔ (∃ a, CanReturn x a) ∧ SomeOutput p y := by
  simp only [SomeOutput, canReturn_seqRight_iff]
  exact ⟨fun ⟨b, ⟨hx, hb⟩, hp⟩ => ⟨hx, b, hb, hp⟩, fun ⟨hx, b, hb, hp⟩ => ⟨b, ⟨hx, hb⟩, hp⟩⟩

end Applicative

end MonadAttach

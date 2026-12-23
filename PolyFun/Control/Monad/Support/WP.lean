/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Support
public import PolyFun.Control.Monad.Algebra.WP
public import Std.WP

/-!
# Monadic support as core weakest preconditions

The always and sometimes judgments are core predicate transformers at the `Prop` carrier with no
exception layer, built from `MonadAttach` alone. Under the demonic transformer (`toWPDemonic`),
`wp x post` is `AllOutputs post x`, and under the angelic one (`toWPAngelic`) it is
`SomeOutput post x`. Both extend to `WPMonad` interpretations, the demonic and angelic readings
(`toWPMonadDemonic`, `toWPMonadAngelic`), which satisfy core's inequational laws. The angelic
reading has no counterpart in core's `Std.Do` framework, whose predicate transformers carry
conjunctivity as a field.

`Std.WP.LawfulWPMonadAttach` is soundness of a `WPMonad` interpretation with respect to
lawful attachment: a `wp`-provable postcondition holds at every value the computation can return.
The demonic reading is sound (`instLawfulWPMonadAttachToWPMonadDemonic`).
`support_subset_of_wp` and `allOutputs_of_wp` turn an entailment from the top precondition
into a support fact. The result postcondition embeds a proposition, and the exception
postcondition is top. One can use `vcgen` on the corresponding triple to prove the entailment.
This soundness property does not hold automatically for angelic or expectation readings.

## Main definitions

- `MonadAttach.toWPDemonic`, `MonadAttach.toWPAngelic`: the demonic and angelic predicate
  transformers of `m α`, whose `wp x post` is `AllOutputs post x` and `SomeOutput post x`.
- `MonadAttach.toWPMonadDemonic`, `MonadAttach.toWPMonadAngelic`: the demonic and angelic
  `WPMonad` interpretations built from them. Open `MonadAttach.DemonicWP` to select the first.

## Main statements

- `MonadAttach.forall_support_iff_wp` rewrites a universal support goal for core VC generation.
- `MonadAttach.support_subset_of_wp`, `MonadAttach.allOutputs_of_wp`: a sound
  weakest-precondition proof bounds the support.
- `MonadAttach.toWPMonadDemonic_triple_iff`, `MonadAttach.toWPMonadAngelic_triple_iff`: core's
  triple under each reading is the guarded "always" or "sometimes" judgment.
- `MonadAttach.toWPMonadDemonic_wp_pure`, `MonadAttach.toWPMonadDemonic_wp_bind` and their angelic
  counterparts: over an `ExactMonadAttach`, both readings distribute over `pure` and `bind` with
  equality.
- `MonadAttach.instExactWPMonadToWPMonadDemonic`, `MonadAttach.instExactWPMonadToWPMonadAngelic`:
  over an `ExactMonadAttach`, both readings are exact, assembled from those equations.

## Implementation notes

The demonic reading is conjunctive (`instWPConjunctiveToWPMonadDemonic`).
`PolyFunTest/Do/Angelic.lean` tests the failure of conjunctivity for the angelic reading.
Install either reading locally or in a scope. The `Prop`-valued instances depend on the
chosen construction and apply wherever it is installed. Both transformers are built by
`WP.ofApply`. Their value lemmas, `toWPDemonic_wp` and `toWPAngelic_wp` and the reading forms
`toWPMonadDemonic_wp` and `toWPMonadAngelic_wp`, are the only statements that read them, and they
omit `@[simp]` to keep core's `wp` as the normal form.

Both readings require a lawful monad. The demonic laws follow from the elimination rules for
return values in `LawfulMonadAttach`. The angelic laws need the introduction rules of
`ExactMonadAttach`. Under exact attachment both readings are exact (`ExactWPMonad`): "always"
and "sometimes" distribute over `pure` and `bind` with equality. The equational `simp` set in
`PolyFun/Control/Monad/ExactWP.lean` then applies to core's `wp` under either reading.

The angelic interpretation proves existential reachability. A proof of `wp x post` exhibits
one favourable output and leaves the other outputs unconstrained. In general the reading fails
`LawfulWPMonadAttach` and `WPConjunctive`. Core's `Std.WP.Triple.and`, `Std.WP.Triple.mp`, and
`Std.WP.Triple.observe` require conjunctivity. Empty support makes the angelic reading false
and the demonic reading vacuously true. Existential reachability gives no probability bound.
With nondeterministic scheduling it asserts that some favourable schedule exists, without
a guarantee for a fixed, fair, random, or adversarial scheduler.
-/

public section

universe u v w z

open Std.WP
open scoped Lean.Order

namespace MonadAttach

section Eliminations

variable {m : Type u → Type v} [Monad m] [MonadAttach m] [LawfulMonadAttach m]
  {Pred : Type w} {EPred : Type z} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
  [LawfulWPMonadAttach m Pred EPred]

/-- Any sound weakest-precondition proof bounds the support. -/
theorem support_subset_of_wp {α : Type u} {x : m α} {P : α → Prop}
    (h : Lean.Order.top ⊑ wp x (fun a => ⌜P a⌝) Lean.Order.top) : support x ⊆ {a | P a} :=
  fun _ hcan => LawfulWPMonadAttach.of_canReturn_wp hcan h

/-- The "always" phrasing of `support_subset_of_wp`: a sound weakest-precondition proof
discharges the all-outputs judgment. Untagged: its antecedent has no first-order pattern for
`grind` to index. -/
theorem allOutputs_of_wp {α : Type u} {x : m α} {P : α → Prop}
    (h : Lean.Order.top ⊑ wp x (fun a => ⌜P a⌝) Lean.Order.top) : AllOutputs P x :=
  fun _ hcan => LawfulWPMonadAttach.of_canReturn_wp hcan h

end Eliminations

section Transformers

variable {m : Type u → Type v} [MonadAttach m]

/-- The demonic (all-outputs) predicate transformer of `m α` at the `Prop` carrier, from
attachment alone: `wp x post` holds when every possible output of `x` satisfies `post`. Not an
instance. -/
@[expose, instance_reducible]
def toWPDemonic (α : Type u) : WP (m α) α Prop EStack⟨⟩ :=
  WP.ofApply (fun x post _ => AllOutputs post x) fun _ _ _ _ _ hpost _ => allOutputs_mono hpost

/-- The value of the demonic transformer. Not `@[simp]`: core's `wp` is the normal form. -/
theorem toWPDemonic_wp {α : Type u} (x : m α) (post : α → Prop) (epost : EStack⟨⟩) :
    (toWPDemonic (m := m) α).wp x post epost = AllOutputs post x :=
  WP.ofApply_wp _ _ x post epost

/-- The angelic (some-output) predicate transformer of `m α` at the `Prop` carrier, from
attachment alone: `wp x post` holds when some possible output of `x` satisfies `post`. Not an
instance, and deliberately without `WPConjunctive` or `LawfulWPMonadAttach` companions. -/
@[expose, instance_reducible]
def toWPAngelic (α : Type u) : WP (m α) α Prop EStack⟨⟩ :=
  WP.ofApply (fun x post _ => SomeOutput post x) fun _ _ _ _ _ hpost _ => someOutput_mono hpost

/-- The value of the angelic transformer. Not `@[simp]`: core's `wp` is the normal form. -/
theorem toWPAngelic_wp {α : Type u} (x : m α) (post : α → Prop) (epost : EStack⟨⟩) :
    (toWPAngelic (m := m) α).wp x post epost = SomeOutput post x :=
  WP.ofApply_wp _ _ x post epost

end Transformers

section Demonic

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]

/-- The demonic (all-outputs) interpretation at the `Prop` carrier, `toWPDemonic` with core's
monad laws: `wp x post` holds when every possible output of `x` satisfies `post`. Open
`MonadAttach.DemonicWP` to install this interpretation locally. The scope reads a transformer stack
through core's lifts and its base monad demonically, `Id`, `Option` and `Except ε` included. -/
@[expose, instance_reducible]
def toWPMonadDemonic : WPMonad m Prop EStack⟨⟩ where
  toLawfulMonad := inferInstance
  toWP := toWPDemonic
  pure_le_wp_pure _ _ _ := by
    rw [toWPDemonic_wp]
    intro h b hb
    cases LawfulMonadAttach.eq_of_canReturn_pure hb
    exact h
  bind_le_wp_bind _ _ _ _ := by
    simp only [toWPDemonic_wp]
    intro h b hb
    obtain ⟨a, ha, hab⟩ := LawfulMonadAttach.canReturn_bind_imp' hb
    exact h a ha b hab

/-- The value of the demonic reading. Not `@[simp]`: core's `wp` is the normal form, driven by the
exact equations of `ExactWPMonad`. -/
theorem toWPMonadDemonic_wp {α : Type u} (x : m α) (post : α → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadDemonic (m := m)).toWP α).wp x post epost = AllOutputs post x :=
  toWPDemonic_wp x post epost

namespace DemonicWP

/- Core infers the base interpretation again when stepping a transformer bind. `WPMonad` reads the
carrier off the monad, and this interpretation applies to every lawful monad with a support, so
above core's lifts it would also answer for `StateT σ m` itself, with the wrong carrier. Core
registers that lift at `low`, which is 100. -/
attribute [scoped instance 50] MonadAttach.toWPMonadDemonic

/- Core interprets these three monads itself, `Option` and `Except ε` with an exception
postcondition that a support goal lacks. The scope outranks those interpretations. -/

/-- The demonic reading of `Id`. -/
scoped instance (priority := 1100) instWPMonadId : WPMonad Id.{u} Prop EStack⟨⟩ :=
  toWPMonadDemonic

/-- The demonic reading of `Option`: `none` has no output, so it satisfies every postcondition. -/
scoped instance (priority := 1100) instWPMonadOption : WPMonad Option.{u} Prop EStack⟨⟩ :=
  toWPMonadDemonic

/-- The demonic reading of `Except ε`: an error has no output, so it satisfies every
postcondition. -/
scoped instance (priority := 1100) instWPMonadExcept {ε : Type v} :
    WPMonad (Except.{v, u} ε) Prop EStack⟨⟩ :=
  toWPMonadDemonic

/- A triple stated on a program of one of these monads looks for `WP` alone, and core's instance for
the monad comes before the projection from `WPMonad`. -/

/-- The demonic reading of a program in `Id`. -/
scoped instance (priority := 1100) instWPId {α : Type u} : WP (Id α) α Prop EStack⟨⟩ :=
  instWPMonadId.toWP α

/-- The demonic reading of an `Option`. -/
scoped instance (priority := 1100) instWPOption {α : Type u} : WP (Option α) α Prop EStack⟨⟩ :=
  instWPMonadOption.toWP α

/-- The demonic reading of an `Except ε`. -/
scoped instance (priority := 1100) instWPExcept {ε : Type v} {α : Type u} :
    WP (Except ε α) α Prop EStack⟨⟩ :=
  instWPMonadExcept.toWP α

end DemonicWP

open scoped DemonicWP in
/-- Every possible output of `x` satisfies `post` exactly when its demonic weakest
precondition holds. Use `rw [MonadAttach.forall_support_iff_wp]` before `vcgen`. -/
theorem forall_support_iff_wp {α : Type u} (x : m α) (post : α → Prop) :
    (∀ a ∈ support x, post a) ↔ wp x post Lean.Order.bot := by
  rw [← allOutputs_iff_forall_support, ← toWPMonadDemonic_wp _ _ Lean.Order.bot]

/-- Core's triple under the demonic interpretation is the guarded "always" judgment. -/
theorem toWPMonadDemonic_triple_iff {α : Type u} (x : m α) (pre : Prop) (post : α → Prop)
    (epost : EStack⟨⟩) :
    @Std.WP.Triple Prop EStack⟨⟩ (m α) α _ _ x ((toWPMonadDemonic (m := m)).toWP α)
        pre post epost ↔
      (pre → AllOutputs post x) := by
  rw [← toWPMonadDemonic_wp x post epost]
  exact WP.triple_iff _

/-- The demonic interpretation is conjunctive: "always" distributes over `∧`. -/
instance instWPConjunctiveToWPMonadDemonic {α : Type u} (x : m α) :
    @WPConjunctive (m α) α Prop EStack⟨⟩ _ _ ((toWPMonadDemonic (m := m)).toWP α) x :=
  (WP.wpConjunctive_iff _ x).mpr fun Q₁ Q₂ _ _ => by
    simp only [toWPMonadDemonic_wp, Lean.Order.meet_prop_eq_and]
    rintro ⟨h₁, h₂⟩ a ha
    rw [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and]
    exact ⟨h₁ a ha, h₂ a ha⟩

/-- The demonic interpretation is sound in core's sense: `CanReturn` is exactly the support. -/
instance instLawfulWPMonadAttachToWPMonadDemonic :
    @LawfulWPMonadAttach m Prop EStack⟨⟩ _ _ _ _ _ (toWPMonadDemonic (m := m)) :=
  (WPMonad.lawfulWPMonadAttach_iff _).mpr fun {_ x P a} hcan hwp => by
    rw [toWPMonadDemonic_wp] at hwp
    have h : AllOutputs (fun a => ⌜P a⌝) x := Lean.Order.of_top_le_prop hwp
    simpa only [Lean.Order.CompleteLattice.ofProp_prop_eq] using h a hcan

end Demonic

section Angelic

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/-- The angelic (some-output) interpretation at the `Prop` carrier, `toWPAngelic` with core's
monad laws: `wp x post` holds when some possible output of `x` satisfies `post`. Expressible only
on the inequational stack; not an instance, and neither conjunctive nor sound in the sense of
`LawfulWPMonadAttach` (see the module docstring). -/
@[expose, instance_reducible]
def toWPMonadAngelic : WPMonad m Prop EStack⟨⟩ where
  toLawfulMonad := inferInstance
  toWP := toWPAngelic
  pure_le_wp_pure a post _ := by
    rw [toWPAngelic_wp]
    exact (someOutput_pure post a).mpr
  bind_le_wp_bind x f post _ := by
    simp only [toWPAngelic_wp]
    exact (someOutput_bind post x f).mpr

/-- The value of the angelic reading. Not `@[simp]`: core's `wp` is the normal form, driven by the
exact equations of `ExactWPMonad`. -/
theorem toWPMonadAngelic_wp {α : Type u} (x : m α) (post : α → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadAngelic (m := m)).toWP α).wp x post epost = SomeOutput post x :=
  toWPAngelic_wp x post epost

/-- Core's triple under the angelic interpretation is the guarded "sometimes" judgment. -/
theorem toWPMonadAngelic_triple_iff {α : Type u} (x : m α) (pre : Prop) (post : α → Prop)
    (epost : EStack⟨⟩) :
    @Std.WP.Triple Prop EStack⟨⟩ (m α) α _ _ x ((toWPMonadAngelic (m := m)).toWP α)
        pre post epost ↔
      (pre → SomeOutput post x) := by
  rw [← toWPMonadAngelic_wp x post epost]
  exact WP.triple_iff _

end Angelic

section Exact

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

variable {α β : Type u}

/-- Over an exact attachment the demonic reading distributes over `pure` with equality. -/
theorem toWPMonadDemonic_wp_pure (a : α) (post : α → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadDemonic (m := m)).toWP α).wp (pure a) post epost = post a := by
  rw [toWPMonadDemonic_wp]
  exact propext (allOutputs_pure post a)

/-- Over an exact attachment the demonic reading distributes over `bind` with equality. -/
theorem toWPMonadDemonic_wp_bind (x : m α) (f : α → m β) (post : β → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadDemonic (m := m)).toWP β).wp (x >>= f) post epost =
      ((toWPMonadDemonic (m := m)).toWP α).wp x
        (fun a => ((toWPMonadDemonic (m := m)).toWP β).wp (f a) post epost) epost := by
  simp only [toWPMonadDemonic_wp]
  exact propext (allOutputs_bind post x f)

/-- Over an exact attachment the angelic reading distributes over `pure` with equality. -/
theorem toWPMonadAngelic_wp_pure (a : α) (post : α → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadAngelic (m := m)).toWP α).wp (pure a) post epost = post a := by
  rw [toWPMonadAngelic_wp]
  exact propext (someOutput_pure post a)

/-- Over an exact attachment the angelic reading distributes over `bind` with equality. -/
theorem toWPMonadAngelic_wp_bind (x : m α) (f : α → m β) (post : β → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadAngelic (m := m)).toWP β).wp (x >>= f) post epost =
      ((toWPMonadAngelic (m := m)).toWP α).wp x
        (fun a => ((toWPMonadAngelic (m := m)).toWP β).wp (f a) post epost) epost := by
  simp only [toWPMonadAngelic_wp]
  exact propext (someOutput_bind post x f)

/-- Over an exact attachment the demonic interpretation is exact: "always" distributes over
`pure` and `bind` with equality. -/
instance instExactWPMonadToWPMonadDemonic :
    @ExactWPMonad m Prop EStack⟨⟩ _ _ _ (toWPMonadDemonic (m := m)) :=
  let _ := toWPMonadDemonic (m := m)
  ExactWPMonad.of_eq toWPMonadDemonic_wp_pure toWPMonadDemonic_wp_bind

/-- Over an exact attachment the angelic interpretation is exact: "sometimes" distributes over
`pure` and `bind` with equality. -/
instance instExactWPMonadToWPMonadAngelic :
    @ExactWPMonad m Prop EStack⟨⟩ _ _ _ (toWPMonadAngelic (m := m)) :=
  let _ := toWPMonadAngelic (m := m)
  ExactWPMonad.of_eq toWPMonadAngelic_wp_pure toWPMonadAngelic_wp_bind

end Exact

end MonadAttach

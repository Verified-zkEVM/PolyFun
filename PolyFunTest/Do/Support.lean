/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTest.Do.Fixtures
public import PolyFun.Control.Do.Spec
import Std.Do.Internal.Ensures
import Mathlib.Data.ENat.Lattice

/-!
# Lawful attachment on core's `vcgen`

The demonic interpretation of a monad with lawful attachment, installed by a scope, lets `vcgen`
decompose `do` blocks whose leaves are then discharged against the support: `wp` is the "always"
judgment by `rfl`, core's triple is the guarded judgment, and a sound triple converts back into a
support fact through `allOutputs_of_wp`. The angelic interpretation is checked to compute the
"sometimes" judgment. The module acknowledges the tactic's experimental status with `set_option
experimental.vcgen true`; `PolyFunTest.Do.Algebra` pins the diagnostic itself.
-/

public section

open Std.WP MonadAttach

set_option experimental.vcgen true

/-! ## Upstream return predicates and weaker assumptions -/

section Lawful

universe u v

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m]
  [LawfulMonadAttach m] {α : Type u}

example (x : m α) (p : α → Prop) : AllOutputs p x ↔ Std.Do.Internal.Ensures p x := by
  constructor
  · intro h
    exact Std.Do.Internal.Ensures.canReturn.weaken h
  · intro h a ha
    exact (Std.Do.Internal.MayReturn.of_canReturn ha).imp h

example (x : m α) (a : α) :
    a ∈ support x ↔ Std.Do.Internal.MayReturn x a :=
  Std.Do.Internal.MayReturn.canReturn_iff x a

example : WPMonad m Prop EStack⟨⟩ := toWPMonadDemonic

/-- The demonic interpretation is sound, by a global instance keyed on the construction. -/
example : @LawfulWPMonadAttach m Prop EStack⟨⟩ _ _ _ _ _ (toWPMonadDemonic (m := m)) :=
  inferInstance

example {ω : Type u} [Monoid ω] : LawfulMonadAttach (WriterT ω m) := inferInstance

end Lawful

/-! ## From support goals to verification conditions -/

section

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]

example : WPMonad m Prop EStack⟨⟩ := by
  fail_if_success exact inferInstance
  open scoped MonadAttach.DemonicWP in exact inferInstance

open scoped MonadAttach.DemonicWP in
example (x : OptionT m Nat) (h : ⦃ True ⦄ x ⦃ fun n => n < 8; estack⟨fun _ => False⟩ ⦄) :
    ∀ o ∈ support (do let n ← x; pure (n + 1) : OptionT m Nat).run, ∃ k, o = some k ∧ k ≤ 8 := by
  rw [MonadAttach.forall_support_iff_wp]
  vcgen [h]
  all_goals grind

/- A state transformer has a support of its own, so the scope could answer for it in place of core's
lift. These fail when the scope ranks above that lift, as at the default priority. -/
open scoped MonadAttach.DemonicWP in
example (n : Nat) : ∀ a ∈ support ((do
      let x ← get
      set (x + 1)
      pure x : StateT Nat m Nat).run' n), a = n := by
  rw [MonadAttach.forall_support_iff_wp]
  vcgen

open scoped MonadAttach.DemonicWP in
example (n : Nat) : ∀ o ∈ support (((do
      let x ← get
      set (x + 1)
      pure x : StateT Nat (OptionT m) Nat).run' n).run), o = some n := by
  rw [MonadAttach.forall_support_iff_wp]
  vcgen

/- Core interprets `Id`, `Option` and `Except ε` itself. These fail when the scope leaves one of
those interpretations in place, as the base of the stack then disagrees with the rewritten goal. -/
open scoped MonadAttach.DemonicWP in
example (n : Nat) : ∀ a ∈ support ((do
      let x ← get
      set (x + 1)
      pure x : StateT Nat Id Nat).run' n), a = n := by
  rw [MonadAttach.forall_support_iff_wp]
  vcgen

open scoped MonadAttach.DemonicWP in
example (n : Nat) : ∀ a ∈ support ((do
      let x ← get
      set (x + 1)
      pure x : StateT Nat Option Nat).run' n), a = n := by
  rw [MonadAttach.forall_support_iff_wp]
  vcgen

open scoped MonadAttach.DemonicWP in
example (n : Nat) : ∀ a ∈ support ((do
      let x ← get
      set (x + 1)
      pure x : StateT Nat (Except String) Nat).run' n), a = n := by
  rw [MonadAttach.forall_support_iff_wp]
  vcgen

/- A triple stated on the monad itself takes the scope's reading as well. Under core's, `none` and
an error have to meet an exception postcondition, which is false here. The `vcgen` proofs fail
when the triple and the rule for `bind` disagree on the reading. -/
open scoped MonadAttach.DemonicWP in
example : ⦃ True ⦄ (none : Option Nat) ⦃ fun _ => False ⦄ :=
  (toWPMonadDemonic_triple_iff (none : Option Nat) _ _ _).mpr fun _ _ h => by simp at h

open scoped MonadAttach.DemonicWP in
example (x : Option Nat) (hx : ⦃ True ⦄ x ⦃ fun a => a < 8 ⦄) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : Option Nat) ⦃ fun r => r ≤ 8 ⦄ := by
  vcgen [hx]
  grind

open scoped MonadAttach.DemonicWP in
example (x : Id Nat) (hx : ⦃ True ⦄ x ⦃ fun a => a < 8 ⦄) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : Id Nat) ⦃ fun r => r ≤ 8 ⦄ := by
  vcgen [hx]
  grind

open scoped MonadAttach.DemonicWP in
example (x : Except String Nat) (hx : ⦃ True ⦄ x ⦃ fun a => a < 8 ⦄) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : Except String Nat) ⦃ fun r => r ≤ 8 ⦄ := by
  vcgen [hx]
  grind

end

-- A numeric interpretation and structural safety can describe the same computation.
example {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m]
    [LawfulMonadAttach m] [MAlgOrdered m ℕ∞] (x : m Nat) :
    ((toWPMonadDemonic (m := m)).toWP Nat).wp x (fun a => a = 0) estack⟨⟩
      = AllOutputs (fun a => a = 0) x ∧
    ((MAlgOrdered.toWPMonad (m := m) (l := ℕ∞)).toWP Nat).wp x (fun a => (a : ℕ∞))
      estack⟨⟩ = MAlgOrdered.μ (x >>= fun a => pure (a : ℕ∞)) :=
  ⟨toWPMonadDemonic_wp x _ _, MAlgOrdered.toWPMonad_wp x _ _⟩

example {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m]
    [WeaklyLawfulMonadAttach m] {ω : Type} [Monoid ω] :
    WeaklyLawfulMonadAttach (WriterT ω m) := inferInstance

-- Flattened StateT support has no exact bind law; demonic sequencing still applies.
example : WPMonad (StateT Bool Id) Prop EStack⟨⟩ := toWPMonadDemonic

example : WPMonad (ReaderT Empty Id) Prop EStack⟨⟩ := toWPMonadDemonic

example {ω : Type} [Monoid ω] :
    LawfulMonadAttach (WriterT ω (StateT Bool Id)) := inferInstance

-- The standard state lift retains the initial and final states in its postconditions.
example {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m]
    [LawfulMonadAttach m] (x : StateT Bool m Nat) (p : Nat → Bool → Prop) (s : Bool) :
    letI := toWPMonadDemonic (m := m)
    wp x p estack⟨⟩ s = AllOutputs (fun q => p q.1 q.2) (x.run s) :=
  let _ := toWPMonadDemonic (m := m)
  (StateT.wp_apply_eq x p estack⟨⟩ s).trans (toWPMonadDemonic_wp _ _ _)

-- Lawful instances agree even when their attachment implementations are different.
example {m : Type → Type} [Monad m] (i j : MonadAttach m)
    (hi : @LawfulMonadAttach m _ i) (hj : @LawfulMonadAttach m _ j)
    {α : Type} (x : m α) (a : α) :
    @CanReturn m i α x a ↔ @CanReturn m j α x a := by
  have transfer (k l : MonadAttach m) (hk : @LawfulMonadAttach m _ k)
      (hl : @LawfulMonadAttach m _ l) (h : @CanReturn m k α x a) :
      @CanReturn m l α x a := by
    rw [← hl.map_attach (x := x)] at h
    exact hk.canReturn_map_imp h
  exact ⟨transfer i j hi hj, transfer j i hj hi⟩

/- The demonic interpretation of `SetM`. -/
open scoped PolyFunTest.SetMDemonicWP

/-- A nondeterministic choice followed by a deterministic step. -/
def choose12 : SetM Nat := do
  let x ← (({1, 2} : Set Nat) : SetM Nat)
  pure (x + 1)

/-- `wp` is the "always" judgment. -/
example (x : SetM Nat) (post : Nat → Prop) (epost : EStack⟨⟩) :
    wp x post epost = AllOutputs post x :=
  toWPMonadDemonic_wp x post epost

/- `vcgen` decomposes the bind chain; the nondeterministic leaf has no registered
specification, so its verification condition is left as a support fact. -/
theorem choose12_spec : ⦃ True ⦄ choose12 ⦃ fun r => r = 2 ∨ r = 3 ⦄ := by
  vcgen -errorOnMissingSpec [choose12]
  refine (toWPMonadDemonic_wp (m := SetM) _ _ _).mpr fun a ha => ?_
  have ha' : a ∈ ({1, 2} : Set Nat) := SetM.canReturn_iff.mp ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
  rw [binderNameHint, toWPMonadDemonic_wp, allOutputs_pure]
  omega

/-- A sound triple converts back into a support fact. -/
example : AllOutputs (fun r => r = 2 ∨ r = 3) choose12 := by
  refine allOutputs_of_wp ?_
  intro _
  simpa only [Lean.Order.CompleteLattice.ofProp_prop_eq] using choose12_spec.le_wp trivial

/-- A `let mut` accumulator over a `for` loop. -/
def sumList (xs : List Nat) : SetM Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  pure s

/- `vcgen` reaches the loop through core's `Spec.forIn_list`; the invariant relates the
accumulator to the elements consumed so far. -/
theorem sumList_spec (xs : List Nat) : ⦃ True ⦄ sumList xs ⦃ fun r => r = xs.sum ⦄ := by
  vcgen [sumList] invariants
    · fun pref _ s => s = pref.sum
  all_goals simp_all

/-- The loop rule for the "always" judgment, stated without any triple. -/
example (xs : List Nat) : AllOutputs (fun r => r = xs.sum) (sumList xs) := by
  refine allOutputs_of_wp ?_
  intro _
  simpa only [Lean.Order.CompleteLattice.ofProp_prop_eq] using (sumList_spec xs).le_wp trivial

/-- A `forM` loop whose body is a nondeterministic choice constrained by the element. -/
def checkAll (xs : List Nat) : SetM PUnit :=
  forM xs fun x => (({x, x + 1} : Set Nat) : SetM Nat) *> pure ⟨⟩

/- `forM` over a list has no specification in core; `PolyFun.Control.Do.Spec` supplies
`Spec.forM_list`, whose `PUnit`-accumulator invariant `vcgen`'s `invariants` clause fills. The
nondeterministic body has no registered specification and is left as a support fact. -/
theorem checkAll_spec (xs : List Nat) : ⦃ True ⦄ checkAll xs ⦃ fun _ => True ⦄ := by
  vcgen -errorOnMissingSpec [checkAll] invariants
    · fun _ _ _ => True
  rw [toWPMonadDemonic_wp]; exact allOutputs_true _

/-- The same loop through the function `List.forM`. -/
def checkAll' (xs : List Nat) : SetM PUnit :=
  xs.forM fun x => (({x, x + 1} : Set Nat) : SetM Nat) *> pure ⟨⟩

/- `Spec.forM_list` is stated on the class method `forM`, the simp normal form; the function
spelling reaches it through `List.forM_eq_forM` in the unfolding list. -/
theorem checkAll'_spec (xs : List Nat) : ⦃ True ⦄ checkAll' xs ⦃ fun _ => True ⦄ := by
  vcgen -errorOnMissingSpec [checkAll', List.forM_eq_forM] invariants
    · fun _ _ _ => True
  rw [toWPMonadDemonic_wp]; exact allOutputs_true _

/-- The demonic interpretation is conjunctive, by a global instance keyed on the construction. -/
example (x : SetM Nat) : WPConjunctive x :=
  inferInstance

/-- The angelic interpretation computes the "sometimes" judgment. -/
example (x : SetM Nat) (post : Nat → Prop) (epost : EStack⟨⟩) :
    ((toWPMonadAngelic (m := SetM)).toWP Nat).wp x post epost = SomeOutput post x :=
  toWPMonadAngelic_wp x post epost

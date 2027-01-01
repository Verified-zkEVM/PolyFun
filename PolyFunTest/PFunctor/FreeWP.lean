/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.WP
public import PolyFun.PFunctor.Free.WP.Upstream
public import PolyFun.PFunctor.Free.WP.Charge

/-!
# Free-monad weakest-precondition canaries

These examples distinguish demonic and angelic operation specifications, pin
answer-dependent continuations, and exercise syntactic-to-semantic transport
through a nontrivial handler. They also compare specs, compute a charge through
its induced algebra, and lift a `Prop` reading past universe 0.
-/

@[expose] public section

namespace PolyFunTest.FreeWP

universe uA uB uX uY

open PFunctor
open PFunctor.FreeM
open MonadAttach

/-- A single query with two observably different responses. -/
abbrev coinP : PFunctor.{0, 0} := ⟨PUnit, fun _ => Bool⟩

/-- Two responses are combined, so the second continuation depends on the
first response. -/
def flipTwo : FreeM coinP Bool := do
  let a ← FreeM.lift (P := coinP) PUnit.unit
  let b ← FreeM.lift (P := coinP) PUnit.unit
  pure (a && b)

/-- Demonic semantics rejects a postcondition falsified by one response path. -/
example : ¬ wpFold (OpSpec.demonic coinP) flipTwo (fun out => out = true) := by
  change ¬ ∀ a b : Bool, (a && b) = true
  intro h
  exact Bool.noConfusion (h false false)

/-- Angelic semantics accepts the same postcondition by choosing `true` twice. -/
example : wpFold (OpSpec.angelic coinP) flipTwo (fun out => out = true) := by
  change ∃ a b : Bool, (a && b) = true
  exact ⟨true, true, rfl⟩

/-- A deterministic operation spec that always answers `true`. -/
def chooseTrueSpec : OpSpec coinP Prop :=
  fun _ continuation => continuation true

theorem chooseTrueSpec_mono : chooseTrueSpec.Monotone :=
  fun _ _ _ h => h true

/-- `wpFold` preserves the answer-dependent continuation of both queries. -/
example : wpFold chooseTrueSpec flipTwo (fun out => out = true) := by
  change true && true = true
  rfl

/-- The induced core interpretation computes the same nontrivial fold. -/
example :
    ((chooseTrueSpec.toWPMonad chooseTrueSpec_mono).toWP Bool).wp flipTwo
      (fun out => out = true) estack⟨⟩ := by
  rw [OpSpec.toWPMonad_wp]
  change true && true = true
  rfl

/-! ## Postconditions that agree at the possible outputs

A run that flips a coin and discards it returns only `true`. Two postconditions that differ at
`false` have the same fold for every spec, where a law that compares them at every value would not
apply. The second example is the boundary: the agreement must cover every possible output. -/

/-- Flip and return `true`. -/
def flipDiscard : FreeM coinP Bool := do
  let _ ← FreeM.lift (P := coinP) PUnit.unit
  pure true

theorem eq_true_of_mem_support_flipDiscard {out : Bool} (h : out ∈ support flipDiscard) :
    out = true := by
  simpa [flipDiscard] using h

example {l : Type} (Φ : OpSpec coinP l) (yes no no' : l) :
    wpFold Φ flipDiscard (fun out => if out then yes else no) =
      wpFold Φ flipDiscard fun out => if out then yes else no' :=
  wpFold_congr_of_forall_mem_support Φ fun out h => by
    simp [eq_true_of_mem_support_flipDiscard h]

/-- The demonic fold of `flipTwo` separates two postconditions that agree at `true`, because
`flipTwo` can also return `false`. -/
example : ¬ (wpFold (OpSpec.demonic coinP) flipTwo (fun _ => True) →
    wpFold (OpSpec.demonic coinP) flipTwo fun out => out = true) := fun h =>
  Bool.false_ne_true (h (fun _ _ => trivial) false false)

/-! ## Comparing specs and their algebras -/

/-- The demonic spec is below the deterministic one, which is below the angelic one, so their
folds are ordered for every postcondition. -/
example (post : Bool → Prop) :
    wpFold (OpSpec.demonic coinP) flipTwo post → wpFold chooseTrueSpec flipTwo post :=
  wpFold_le_wpFold_of_le chooseTrueSpec_mono (fun _ _ h => h true) flipTwo post

example (post : Bool → Prop) :
    wpFold chooseTrueSpec flipTwo post → wpFold (OpSpec.angelic coinP) flipTwo post :=
  wpFold_le_wpFold_of_le_of_monotone_left chooseTrueSpec_mono (fun _ _ h => ⟨true, h⟩) flipTwo post

/-- The comparison is strict on this program: the deterministic fold holds where the demonic
one fails. -/
example : wpFold chooseTrueSpec flipTwo (fun out => out = true) ∧
    ¬ wpFold (OpSpec.demonic coinP) flipTwo (fun out => out = true) :=
  ⟨rfl, fun h => Bool.noConfusion (h false false)⟩

/-- The unit charge, read through its induced algebra, counts the two calls of `flipTwo`. -/
example :
    letI := (OpSpec.charge fun _ : coinP.A => (1 : ℕ∞)).toMAlgOrdered (OpSpec.charge_mono _)
    MAlgOrdered.μ (flipTwo >>= fun _ => pure (0 : ℕ∞)) = 2 := by
  rw [toMAlgOrdered_μ_bind_pure]
  simp [flipTwo, wpFold_bind]
  rfl

/-- A pointwise larger charge folds to a larger cost. -/
example : wpFold (OpSpec.charge fun _ : coinP.A => (1 : ℕ∞)) flipTwo (fun _ => 0) ≤
    wpFold (OpSpec.charge fun _ : coinP.A => (2 : ℕ∞)) flipTwo (fun _ => 0) :=
  wpFold_le_wpFold_of_le (OpSpec.charge_mono _)
    (fun _ _ => add_le_add one_le_two le_rfl) flipTwo _

/-! ## Laws of a fold from laws of one call

These examples fail if `wpFold_add_le` stops applying to a spec that is subadditive at one call,
or if the zero worst-case charge becomes additive, which would leave the hypothesis of
`wpFold_add` untested. -/

/-- The zero worst-case charge takes a supremum at each call. A supremum is subadditive, so the
fold is subadditive. -/
example (x : FreeM coinP Bool) (f g : Bool → ℕ∞) :
    wpFold (OpSpec.charge fun _ : coinP.A => (0 : ℕ∞)) x (fun a => f a + g a) ≤
      wpFold (OpSpec.charge fun _ => 0) x f + wpFold (OpSpec.charge fun _ => 0) x g :=
  wpFold_add_le (OpSpec.charge_mono _) (fun _ f g => by
    simp only [OpSpec.charge_apply, zero_add]
    exact iSup_le fun b => add_le_add (le_iSup f b) (le_iSup g b)) x f g

/-- The zero worst-case charge is not additive: on one flip the payoffs `[a]` and `[¬a]` fold to
`1` each, while their sum, the constant `1`, folds to `1`. -/
example :
    wpFold (OpSpec.charge fun _ : coinP.A => (0 : ℕ∞)) (FreeM.lift (P := coinP) PUnit.unit)
        (fun a => (if a then 1 else 0) + if a then 0 else 1) = 1 ∧
      wpFold (OpSpec.charge fun _ : coinP.A => (0 : ℕ∞)) (FreeM.lift (P := coinP) PUnit.unit)
          (fun a => if a then 1 else 0) +
        wpFold (OpSpec.charge fun _ : coinP.A => (0 : ℕ∞)) (FreeM.lift (P := coinP) PUnit.unit)
          (fun a => if a then 0 else 1) = 2 := by
  simp [iSup_bool_eq, one_add_one_eq_two]

/-- `wpFold` is CSLib's fold. -/
example (post : Bool → Prop) :
    wpFold (OpSpec.demonic coinP) flipTwo post =
      FreeM.foldFreeM post (OpSpec.demonic coinP) flipTwo :=
  wpFold_eq_foldFreeM _ _ _

/-! ## Lifting the carrier -/

/-- The demonic reading over `ULift.{1} Prop`. -/
abbrev demonicULift : OpSpec coinP (ULift.{1} Prop) :=
  (OpSpec.demonic coinP).ulift

/-- The lifted demonic reading induces an algebra on programs with results in `Type 1`, which
`toMAlgOrdered` cannot build from the `Prop` reading itself. Its value is the demonic fold. -/
example :
    letI := demonicULift.toMAlgOrdered OpSpec.demonic_mono.ulift
    (MAlgOrdered.μ (FreeM.map ULift.up.{1} flipTwo >>= fun a =>
      pure (ULift.up (a.down = true)))).down ↔ ∀ a b : Bool, (a && b) = true := by
  rw [toMAlgOrdered_μ_bind_pure, wpFold_ulift]
  exact Iff.rfl

/-- Lifting a postcondition and folding the lifted spec lifts the fold. -/
example (Φ : OpSpec coinP Prop) (x : FreeM coinP Bool) (post : Bool → Prop) :
    wpFold Φ.ulift x (fun a => ULift.up.{2} (post a)) = ⟨wpFold Φ x post⟩ :=
  wpFold_ulift Φ x _

/-- Reading a lifted fold back is the original fold. -/
example (Φ : OpSpec coinP Prop) (x : FreeM coinP Bool) (post : Bool → ULift.{2} Prop) :
    (wpFold Φ.ulift x post).down = wpFold Φ x fun a => (post a).down := by
  simp

/-! ## Interpretations that are not folds

`acceptAll` gives every program the weakest precondition `True`. It satisfies core's soundness
laws and is not exact. For it the lower bound `wpFold_ofHandler_id_le_wp` is strict, and its
weakest preconditions are the fold of no spec, so the classification needs exactness. -/

section NotAFold

open Std.WP

/-- The predicate transformers that accept every program. -/
@[instance_reducible]
def acceptAllWP (α : Type) : WP (FreeM coinP α) α Prop EStack⟨⟩ :=
  WP.ofApply (fun _ _ _ => True) fun _ _ _ _ _ _ _ => Lean.Order.PartialOrder.rel_refl

theorem acceptAllWP_wp {α : Type} (x : FreeM coinP α) (post : α → Prop) (epost : EStack⟨⟩) :
    (acceptAllWP α).wp x post epost = True :=
  WP.ofApply_wp _ _ x post epost

/-- The interpretation that accepts every program. -/
@[instance_reducible]
def acceptAll : WPMonad (FreeM coinP) Prop EStack⟨⟩ where
  toLawfulMonad := inferInstance
  toWP := acceptAllWP
  pure_le_wp_pure a post epost := by
    rw [acceptAllWP_wp, Lean.Order.rel_eq_le]
    exact fun _ => trivial
  bind_le_wp_bind x f post epost := by
    simp only [acceptAllWP_wp]
    exact Lean.Order.PartialOrder.rel_refl

attribute [local instance] acceptAll

/-- At a returned value whose postcondition fails, the fold of the interpretation's own spec is
strictly below the interpretation. -/
example :
    wpFold (OpSpec.ofHandler (Handler.id coinP)) (pure true : FreeM coinP Bool) (fun _ => False) <
      wp (pure true : FreeM coinP Bool) (fun _ => False) Lean.Order.bot :=
  lt_of_le_not_ge (wpFold_ofHandler_id_le_wp _ _) fun h =>
    h ((acceptAllWP_wp (pure true : FreeM coinP Bool) (fun _ => False) Lean.Order.bot).mpr trivial)

/-- `acceptAll` is the fold of no spec. -/
example : ¬ ∃ Φ : OpSpec coinP Prop,
    ∀ {α : Type} (x : FreeM coinP α) (post : α → Prop) (epost : EStack⟨⟩),
      wp x post epost = wpFold Φ x post := fun ⟨Φ, h⟩ =>
  haveI := exactWPMonad_of_wp_eq_wpFold Φ h
  (ExactWPMonad.wp_pure (m := FreeM coinP) true (fun _ => False) Lean.Order.bot).mp
    ((acceptAllWP_wp (pure true : FreeM coinP Bool) (fun _ => False) Lean.Order.bot).mpr trivial)

end NotAFold

/-- The lower bound holds with the assertions in a universe of their own. -/
example {P : PFunctor.{1, 2}} {l : Type 3} [CompleteLattice l] [Std.WP.WPMonad (FreeM P) l EStack⟨⟩]
    {α : Type 2} (x : FreeM P α) (post : α → l) :
    wpFold (OpSpec.ofHandler (Handler.id P)) x post ≤ Std.WP.wp x post Lean.Order.bot :=
  wpFold_ofHandler_id_le_wp x post

/-! ## Handler semantics -/

/-- Interpret every query as the concrete answer `true`. -/
def chooseTrueHandler : Handler Id coinP where
  toFun _ := true

/-- The semantic WP, core's `wp` of the interpreted program, observes the handler rather than
quantifying over every syntactic response. -/
example : Std.WP.wp (flipTwo.liftM chooseTrueHandler) (fun out => out = true)
    estack⟨⟩ := by
  rw [Std.WP.Id.wp_apply_eq]
  rfl

/-- The deterministic operation spec agrees exactly with the handler WP. -/
example : wpFold chooseTrueSpec flipTwo (fun out => out = true) =
    Std.WP.wp (flipTwo.liftM chooseTrueHandler) (fun out => out = true)
      estack⟨⟩ := by
  apply wpFold_eq_wp_liftM
  intro _ continuation
  rw [Std.WP.Id.wp_apply_eq]
  rfl

/-- Demonic syntax safely under-approximates the deterministic handler even
when the postcondition is not tautological. -/
example : wpFold (OpSpec.demonic coinP) flipTwo (fun out => out = true) ≤
    Std.WP.wp (flipTwo.liftM chooseTrueHandler) (fun out => out = true)
      estack⟨⟩ := by
  apply wpFold_le_wp_liftM
  intro _ continuation hall
  rw [Std.WP.Id.wp_apply_eq]
  exact hall true

/-! ## Coherence with support -/

/-- The demonic fold exposes a genuine negative support fact. -/
example : ¬ AllOutputs (fun out => out = true) flipTwo := by
  rw [← wpFold_demonic_iff_allOutputs]
  exact show ¬ (∀ a b : Bool, (a && b) = true) by
    intro h
    exact Bool.noConfusion (h false false)

/-- The angelic fold exposes a concrete reachable output. -/
example : SomeOutput (fun out => out = true) flipTwo := by
  rw [← wpFold_angelic_iff_someOutput]
  exact ⟨true, true, rfl⟩

/-! ## Admitted-response contracts -/

/-! The map and bind laws retain independent source and target result
universes, matching the underlying `FreeM` operations. -/

example {P : PFunctor.{uA, uB}} {X : Type uX} {Y : Type uY}
    (allows : (position : P.A) → P.B position → Prop)
    (accept : Y → Prop) (function : X → Y) (program : FreeM P X) :
    (FreeM.map function program).LeavesSatisfyUnder allows accept ↔
      program.LeavesSatisfyUnder allows (accept ∘ function) :=
  leavesSatisfyUnder_map_iff allows accept function program

example {P : PFunctor.{uA, uB}} {X : Type uX} {Y : Type uY}
    (allows : (position : P.A) → P.B position → Prop)
    (accept : Y → Prop) (program : FreeM P X) (next : X → FreeM P Y) :
    (FreeM.bind program next).LeavesSatisfyUnder allows accept ↔
      program.LeavesSatisfyUnder allows
        (fun result => (next result).LeavesSatisfyUnder allows accept) :=
  leavesSatisfyUnder_bind_iff allows accept program next

/-- Restricting the admitted answer set ignores a branch that would falsify
the postcondition. -/
example :
    (FreeM.lift (P := coinP) PUnit.unit).LeavesSatisfyUnder
      (fun _ answer => answer = true) (fun answer => answer = true) := by
  change ∀ answer : Bool, answer = true → answer = true
  exact fun _ h => h

/-- Admitting that same branch exposes the failing leaf. -/
example : ¬
    (FreeM.lift (P := coinP) PUnit.unit).LeavesSatisfyUnder
      (fun _ _ => True) (fun answer => answer = true) := by
  change ¬ ∀ answer : Bool, True → answer = true
  intro h
  exact Bool.noConfusion (h false trivial)

/-- Leaf conformance deliberately carries no progress assertion. -/
example :
    (FreeM.lift (P := coinP) PUnit.unit).LeavesSatisfyUnder
      (fun _ _ => False) (fun _ => False) := by
  change ∀ answer : Bool, False → False
  simp

/-- The unrestricted contract agrees with the canonical support judgment. -/
example (post : Bool → Prop) :
    flipTwo.LeavesSatisfyUnder (fun _ _ => True) post ↔ AllOutputs post flipTwo :=
  leavesSatisfyUnder_all_iff_allOutputs flipTwo post

/-! A dependent response canary for free-handler closure. -/

inductive MixedOp where
  | bit
  | trit

abbrev mixedP : PFunctor.{0, 0} where
  A := MixedOp
  B
    | .bit => Bool
    | .trit => Fin 3

def mixedAllows : (position : mixedP.A) → mixedP.B position → Prop
  | .bit, _ => True
  | .trit, answer => answer.val ≤ 1

def mixedHandler : (position : mixedP.A) → FreeM coinP (mixedP.B position)
  | .bit => FreeM.lift PUnit.unit
  | .trit => FreeM.liftBind PUnit.unit fun answer =>
      pure (if answer then (1 : Fin 3) else 0)

def mixedProgram : FreeM mixedP Nat :=
  FreeM.liftBind .trit fun answer => pure answer.val

theorem mixedHandler_conforms (position : mixedP.A) :
    (mixedHandler position).LeavesSatisfyUnder (fun _ _ => True)
      (mixedAllows position) := by
  cases position with
  | bit =>
      unfold mixedHandler
      change ∀ answer : Bool, True → True
      simp
  | trit =>
      unfold mixedHandler
      change ∀ answer : Bool, True → (if answer then (1 : Fin 3) else 0).val ≤ 1
      intro answer _
      cases answer <;> decide

/-- Free-handler interpretation preserves a genuinely dependent answer
contract through a nontrivial inner query. -/
example :
    (mixedProgram.liftM mixedHandler).LeavesSatisfyUnder
      (fun _ _ => True) (fun result => result ≤ 1) := by
  apply leavesSatisfyUnder_liftM mixedHandler mixedAllows (fun _ _ => True)
    (fun result => result ≤ 1) mixedHandler_conforms mixedProgram
  change ∀ answer : Fin 3, answer.val ≤ 1 → answer.val ≤ 1
  exact fun _ h => h

end PolyFunTest.FreeWP

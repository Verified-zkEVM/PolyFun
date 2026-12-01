/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Categorical.SecureEmulation
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Categorical secure-emulation examples

Regression checks for `StateIndist`, `SecureEmulation` and the dummy-adversary theorems.
`StateIndist.eq` and `StateIndist.top` show that the structure is satisfiable, and equality
separates distinct states. The examples in `Type` use its cartesian monoidal structure. A channel
that delivers its input and leaks it to the adversary securely emulates the ideal resource that
delivers and leaks a message.
The dummy simulator `fwd` forwards the leak, and Theorem III.7 then names the simulator `fwd ≫ a`
for every adversary `a`. The examples instantiate the hypotheses of sequential composition and of
Theorem III.12 jointly, and include negative cases: a wrong dummy simulator, and an identity that
changes the delivered message. Equality on points cannot express hiding: a simulator may depend on
the state, so even a leak of a fixed message is simulable from a resource that leaks nothing.
-/

@[expose] public section

namespace Interaction.Open.Categorical.SecureEmulationExamples

open CategoryTheory MonoidalCategory

/-! ## Indistinguishability relations -/

section Generic

variable {C : Type*} [Category* C] [MonoidalCategory C] {X₁ X₂ : C}

example : StateIndist C := StateIndist.eq C

example (r s : 𝟙_ C ⟶ X₁) : (StateIndist.top C).rel r s := StateIndist.top_rel r s

/-- The second axiom of Definition III.3 holds in every indistinguishability relation. -/
example (E : StateIndist C) {r₁ s₁ : 𝟙_ C ⟶ X₁} {r₂ s₂ : 𝟙_ C ⟶ X₂} (h₁ : E.rel r₁ s₁)
    (h₂ : E.rel r₂ s₂) :
    E.rel ((λ_ (𝟙_ C)).inv ≫ (r₁ ⊗ₘ r₂)) ((λ_ (𝟙_ C)).inv ≫ (s₁ ⊗ₘ s₂)) :=
  StateIndist.rel_tensor h₁ h₂

/-- The identity is a secure emulation of every resource by itself. -/
example (E : StateIndist C) (r : BdHom (𝟙_ C) X₁) : SecureEmulation E r r (BdHom.id X₁) :=
  (isDummySimulator_id E r).secureEmulation

end Generic

/-- A state of `Bool` in `Type`. -/
def const (m : Bool) : 𝟙_ Type ⟶ Bool := ↾ fun _ => m

/-- Equality separates distinct states. -/
example : ¬ (StateIndist.eq Type).rel (const true) (const false) :=
  fun h => Bool.noConfusion (types_congr_hom h PUnit.unit)

/-- The coarsest relation identifies them. -/
example : (StateIndist.top Type).rel (const true) (const false) := trivial

/-! ## A leaking channel in `Type` -/

/-- The resource that delivers `m`, with no backdoor. -/
def msg (m : Bool) : BdHom (𝟙_ Type) Bool := BdHom.ofHom (const m)

/-- The ideal resource that delivers `m` and leaks it to the adversary. -/
def idealLeak (m : Bool) : BdHom (𝟙_ Type) Bool := ⟨Bool, ↾ fun _ => (m, m)⟩

/-- The channel that delivers its input and leaks it on the backdoor. -/
def leak : BdHom (C := Type) Bool Bool := ⟨Bool, ↾ fun x => (x, x)⟩

/-- The dummy simulator: forward the ideal leak to the leak port of the real world. -/
def fwd : Bool ⟶ Bool ⊗ 𝟙_ Type := ↾ fun x => (x, PUnit.unit)

theorem leak_isDummySimulator (m : Bool) :
    IsDummySimulator (StateIndist.eq Type) (msg m) (idealLeak m) leak fwd :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Theorem III.7: the simulator for the adversary `a` is `fwd ≫ a`. -/
example (m : Bool) :
    IsSimulator (StateIndist.eq Type) (msg m) (idealLeak m) leak (fun _ a => fwd ≫ a) :=
  (leak_isDummySimulator m).isSimulator

example (m : Bool) : SecureEmulation (StateIndist.eq Type) (msg m) (idealLeak m) leak :=
  (leak_isDummySimulator m).secureEmulation

/-- The dummy condition is not vacuous: forwarding the negated leak fails. -/
example (m : Bool) :
    ¬ IsDummySimulator (StateIndist.eq Type) (msg m) (idealLeak m) leak
      (↾ fun x => (!x, PUnit.unit)) :=
  fun h => by
    have h' : m = !m := congrArg (fun p => p.2.1) (types_congr_hom h PUnit.unit)
    cases m <;> exact Bool.noConfusion h'

/-- Secure emulation is not vacuous: the identity does not securely emulate a resource that
delivers a different message, whatever the adversary and the simulator. -/
example : ¬ SecureEmulation (StateIndist.eq Type) (msg true) (msg false) (BdHom.id Bool) := by
  intro h
  obtain ⟨b, hb⟩ := h _ (𝟙 _)
  exact Bool.noConfusion (congrArg Prod.fst (types_congr_hom hb PUnit.unit))

/-- Equality on points does not express hiding: the simulator may depend on the state, so
leaking a fixed message is simulable from a resource that leaks nothing. -/
example (m : Bool) : SecureEmulation (StateIndist.eq Type) (msg m) (msg m) leak :=
  IsDummySimulator.secureEmulation (b := ↾ fun _ => (m, PUnit.unit))
    (ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-! ## The coPara reading -/

/-- The dummy simulator `fwd` is a coPara 2-cell from the ideal to the real world. -/
def fwdCell (m : Bool) : idealLeak m ⟶ (msg m).comp leak :=
  ⟨fwd, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

example (m : Bool) : SecureEmulation (StateIndist.eq Type) (msg m) (idealLeak m) leak :=
  secureEmulation_eq_iff_nonempty_cell.2 ⟨fwdCell m⟩

/-- A 2-cell simulates the dummy adversary for every indistinguishability relation. -/
example (E : StateIndist Type) (m : Bool) : IsDummySimulator E (msg m) (idealLeak m) leak fwd :=
  (fwdCell m).isDummySimulator

/-! ## Independence of representatives -/

/-- The channel that delivers its input and leaks its negation. -/
def leakNot : BdHom (C := Type) Bool Bool := ⟨Bool, ↾ fun x => (x, !x)⟩

theorem leak_equiv_leakNot : leak.Equiv leakNot :=
  ⟨{ hom := ↾ fun b => !b, inv := ↾ fun b => !b
     hom_inv_id := ConcreteCategory.hom_ext _ _ fun b => Bool.not_not b
     inv_hom_id := ConcreteCategory.hom_ext _ _ fun b => Bool.not_not b },
    ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

/-- Proposition III.6: security transfers to an equivalent protocol. -/
example (m : Bool) : SecureEmulation (StateIndist.eq Type) (msg m) (idealLeak m) leakNot :=
  (leak_isDummySimulator m).secureEmulation.congr (.refl _) (.refl _) leak_equiv_leakNot

example (m : Bool) :
    BdCat.SecureEmulation (StateIndist.eq Type) (BdCat.mk (msg m)) (BdCat.mk (idealLeak m))
      (BdCat.mk leakNot) :=
  BdCat.secureEmulation_mk_iff.2
    ((leak_isDummySimulator m).secureEmulation.congr (.refl _) (.refl _) leak_equiv_leakNot)

/-! ## Composition -/

/-- Leaking an already-leaked message again is simulated by duplicating the ideal leak. -/
theorem leak_idealLeak (m : Bool) :
    IsDummySimulator (StateIndist.eq Type) (idealLeak m) (idealLeak m) leak (↾ fun x => (x, x)) :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The sequential half of Theorem III.11, with the hypotheses instantiated jointly. -/
example (m : Bool) :
    IsDummySimulator (StateIndist.eq Type) (msg m) (idealLeak m) (leak.comp leak)
      ((↾ fun x => (x, x)) ≫ leak.bd ◁ fwd ≫ (α_ _ _ _).inv) :=
  (leak_isDummySimulator m).comp (leak_idealLeak m)

/-- The identity securely emulates the leaking resource from the silent one, by inventing an
empty leak. -/
theorem id_isDummySimulator (m : Bool) :
    IsDummySimulator (StateIndist.eq Type) (msg m) (idealLeak m) (BdHom.id Bool)
      (↾ fun _ => (PUnit.unit, PUnit.unit)) :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Theorem III.12, with its hypothesis instantiated: `leak` securely emulates
`(idealLeak m).comp leak` from `msg m`. -/
example (m : Bool) :
    IsDummySimulator (StateIndist.eq Type) (msg m) ((idealLeak m).comp leak) leak
      (leak.bd ◁ ((↾ fun _ => (PUnit.unit, PUnit.unit)) ≫ (λ_ _).hom)) :=
  (id_isDummySimulator m).uc_composition leak

/-- Corollary III.9 at the identity adversary, which its identity retraction undoes. -/
example (m : Bool) :
    IsDummySimulator (StateIndist.eq Type) (msg m) (idealLeak m) leak (fwd ≫ 𝟙 _) :=
  IsDummySimulator.of_retraction (a := 𝟙 _)
    ((leak_isDummySimulator m).isSimulator _ (𝟙 _)) (ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Interaction.Open.Categorical.SecureEmulationExamples

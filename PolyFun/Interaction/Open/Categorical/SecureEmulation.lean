/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Categorical.Backdoor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Secure emulation in a monoidal category

Sections III-B and III-C of Farshim–Karvonen–Knispel–Kohlweiss–Wadler, *UC, Categorically*
([FKKKW26]; see `REFERENCES.md`) define security relative to an abstract indistinguishability
relation on states. This file states those definitions and proves the paper's structural results
over an arbitrary Mathlib monoidal category `C`, on the backdoored morphisms of
`PolyFun/Interaction/Open/Categorical/Backdoor.lean`. A resource on `X` is a backdoored morphism
`r : BdHom (𝟙_ C) X`, a representative of a morphism `I → X` of `C_bd` (Definition III.2).

## Main definitions

* `Interaction.Open.Categorical.StateIndist`: Definition III.3, an equivalence relation on the
  states `𝟙_ C ⟶ X` of each object, closed under post-composition. The paper's second axiom,
  closure under the monoidal product, follows from the first and transitivity
  (`StateIndist.rel_tensor`), and `StateIndist` does not assume it.
  `Interaction.Open.Categorical.StateIndist.eq` (equality) and
  `Interaction.Open.Categorical.StateIndist.top` (everything related) show that the structure is
  satisfiable.
* `Interaction.Open.Categorical.SecureEmulation`: Definition III.4. `SecureEmulation E r s f`
  says that for every adversary `a` on the backdoors of the real world, some simulator `b` on the
  backdoor of `s` makes the two worlds related, (III.5).
* `Interaction.Open.Categorical.IsSimulator`: the same condition for a named simulator family.
* `Interaction.Open.Categorical.IsDummySimulator`: the dummy-adversary condition (III.8) for a
  named `b`.
* `Interaction.Open.Categorical.BdCat.SecureEmulation`: the judgment on morphisms of `C_bd`.

## Main statements

* `Interaction.Open.Categorical.IsDummySimulator.isSimulator`: Theorem III.7 (completeness of
  the dummy adversary), with the simulator `b ≫ a` named in the statement.
  `Interaction.Open.Categorical.IsSimulator.isDummySimulator` is its converse, at `a = 𝟙`.
* `Interaction.Open.Categorical.IsDummySimulator.of_retraction`: Corollary III.9.
* `Interaction.Open.Categorical.IsSimulator.congr`,
  `Interaction.Open.Categorical.SecureEmulation.congr`: Proposition III.6, security depends only
  on the classes of `r`, `s` and `f` under (III.1).
* `Interaction.Open.Categorical.IsDummySimulator.comp`: the sequential half of Theorem III.11,
  secure emulations compose, with the paper's composite simulator.
  `Interaction.Open.Categorical.isDummySimulator_id` shows the identity is secure.
* `Interaction.Open.Categorical.IsDummySimulator.uc_composition`: Theorem III.12 (categorical
  universal composition). If the identity is a secure emulation `r → s`, then every `f` is a
  secure emulation `r → s.comp f`.
* `Interaction.Open.Categorical.CoParaCell.isDummySimulator`,
  `Interaction.Open.Categorical.secureEmulation_eq_iff_nonempty_cell`: in the coPara reading
  ([CGHR21]), a dummy simulator `b` for `f : r → s` is a 2-cell `s ⇒ r.comp f` up to `E`. The
  first gives one from an honest 2-cell, and the second shows that at equality secure emulation
  is exactly the existence of a 2-cell between representatives.

## Implementation notes

The real world `r.comp f` has backdoor `f.bd ⊗ r.bd`, the later backdoor first, as in
the paper, so the statements need associators and unitors but no braiding.

Every theorem holds for every backdoored morphism `f`. The paper restricts protocols to a sub-SMC
`D_real ⊆ D_bd ⊆ C_bd` that models corruption; a consumer that needs the restriction adds it as a
hypothesis. The monoidal product on `C_bd`, the parallel half of Theorem III.11, and global
subroutines (Theorem III.14) are not formalized here; they need the braiding of a symmetric
monoidal category. Like the rest of `Interaction/Open/`, these judgments are structural:
`StateIndist` is a parameter, and probability and efficiency belong to the instantiation. FKKKW26
continues the categorical approach to composable cryptography of Broadbent–Karvonen [BK22],
though, as the paper notes, neither theory is an instance of the other.

## References

* Farshim, Karvonen, Knispel, Kohlweiss and Wadler [FKKKW26]; see `REFERENCES.md`.
* Capucci, Gavranović, Hedges and Rischel [CGHR21]; see `REFERENCES.md`.
* Broadbent and Karvonen [BK22]; see `REFERENCES.md`.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace Interaction.Open.Categorical

/-! ## Indistinguishability -/

/-- An indistinguishability relation on states (Definition III.3 of FKKKW26): for each object `X`,
an equivalence relation on the states `𝟙_ C ⟶ X`, preserved by post-composition with any morphism
of `C`. Closure under the monoidal product is derived, as `StateIndist.rel_tensor`. -/
structure StateIndist (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The relation on the states of `X`. -/
  rel : ∀ {X : C}, (𝟙_ C ⟶ X) → (𝟙_ C ⟶ X) → Prop
  /-- On each object the relation is an equivalence relation. -/
  equiv : ∀ X : C, _root_.Equivalence (@rel X)
  /-- Post-composing related states with a morphism gives related states. -/
  rel_comp : ∀ {X Y : C} {r s : 𝟙_ C ⟶ X}, rel r s → ∀ f : X ⟶ Y, rel (r ≫ f) (s ≫ f)

namespace StateIndist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (E : StateIndist C) {X Y : C}

theorem refl (r : 𝟙_ C ⟶ X) : E.rel r r := (E.equiv X).refl r

variable {E}

theorem symm {r s : 𝟙_ C ⟶ X} (h : E.rel r s) : E.rel s r := (E.equiv X).symm h

theorem trans {r s t : 𝟙_ C ⟶ X} (h₁ : E.rel r s) (h₂ : E.rel s t) : E.rel r t :=
  (E.equiv X).trans h₁ h₂

/-- Rewrite both sides of a relation along equalities. -/
theorem of_eq {r r' s s' : 𝟙_ C ⟶ X} (h : E.rel r s) (hr : r = r') (hs : s = s') :
    E.rel r' s' :=
  hr ▸ hs ▸ h

/-- The second axiom of Definition III.3: related states stay related under the monoidal product,
read as states of `X₁ ⊗ X₂` through the unitor `𝟙_ C ≅ 𝟙_ C ⊗ 𝟙_ C`. It follows from closure
under post-composition: `r₁ ⊗ r₂` factors as `r₁` followed by `X₁ ◁ r₂`. -/
theorem rel_tensor {X₁ X₂ : C} {r₁ s₁ : 𝟙_ C ⟶ X₁} {r₂ s₂ : 𝟙_ C ⟶ X₂} (h₁ : E.rel r₁ s₁)
    (h₂ : E.rel r₂ s₂) :
    E.rel ((λ_ (𝟙_ C)).inv ≫ (r₁ ⊗ₘ r₂)) ((λ_ (𝟙_ C)).inv ≫ (s₁ ⊗ₘ s₂)) := by
  refine trans (s := (λ_ (𝟙_ C)).inv ≫ (s₁ ⊗ₘ r₂))
    (of_eq (E.rel_comp h₁ ((ρ_ X₁).inv ≫ X₁ ◁ r₂)) ?_ ?_)
    (of_eq (E.rel_comp h₂ ((λ_ X₂).inv ≫ s₁ ▷ X₂)) ?_ ?_)
  · rw [tensorHom_def]; monoidal
  · rw [tensorHom_def]; monoidal
  · rw [tensorHom_def']; monoidal
  · rw [tensorHom_def']; monoidal

variable (C) in
/-- Equality of states: the finest indistinguishability relation. -/
@[expose] def eq : StateIndist C where
  rel := Eq
  equiv _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  rel_comp h _ := h ▸ rfl

variable (C) in
/-- The relation that identifies all states: the coarsest indistinguishability relation. -/
@[expose] def top : StateIndist C where
  rel _ _ := True
  equiv _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  rel_comp _ _ := trivial

@[simp] theorem eq_rel {r s : 𝟙_ C ⟶ X} : (StateIndist.eq C).rel r s ↔ r = s := Iff.rfl

@[simp] theorem top_rel (r s : 𝟙_ C ⟶ X) : (StateIndist.top C).rel r s := trivial

end StateIndist

/-! ## Secure emulation -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (E : StateIndist C) {X Y Z : C}

/-- Definition III.4 of FKKKW26: the protocol `f` is a secure emulation of the resource `s` from
the resource `r`. The adversary is any morphism `a : f.bd ⊗ r.bd ⟶ B` on the backdoors of the
real world `r.comp f`. For each adversary some simulator `b : s.bd ⟶ B` makes the real and ideal
worlds indistinguishable as states of `Y ⊗ B`, (III.5). -/
@[expose] def SecureEmulation (r : BdHom (𝟙_ C) X) (s : BdHom (𝟙_ C) Y) (f : BdHom X Y) : Prop :=
  ∀ (B : C) (a : f.bd ⊗ r.bd ⟶ B), ∃ b : s.bd ⟶ B,
    E.rel ((r.comp f).hom ≫ Y ◁ a) (s.hom ≫ Y ◁ b)

/-- The security equation (III.5) for every adversary, with the simulator chosen by the named
family `sim`. -/
@[expose] def IsSimulator (r : BdHom (𝟙_ C) X) (s : BdHom (𝟙_ C) Y) (f : BdHom X Y)
    (sim : ∀ B : C, (f.bd ⊗ r.bd ⟶ B) → (s.bd ⟶ B)) : Prop :=
  ∀ (B : C) (a : f.bd ⊗ r.bd ⟶ B), E.rel ((r.comp f).hom ≫ Y ◁ a) (s.hom ≫ Y ◁ sim B a)

/-- The dummy-adversary condition (III.8) of FKKKW26 for the simulator `b`: the real world, with
its backdoors exposed, is indistinguishable from the ideal world followed by `b`. In the coPara
reading, `b` is a 2-cell `s ⇒ r.comp f` up to `E`. -/
@[expose] def IsDummySimulator (r : BdHom (𝟙_ C) X) (s : BdHom (𝟙_ C) Y) (f : BdHom X Y)
    (b : s.bd ⟶ f.bd ⊗ r.bd) : Prop :=
  E.rel (r.comp f).hom (s.hom ≫ Y ◁ b)

variable {E}

theorem IsSimulator.secureEmulation {r : BdHom (𝟙_ C) X} {s : BdHom (𝟙_ C) Y} {f : BdHom X Y}
    {sim : ∀ B : C, (f.bd ⊗ r.bd ⟶ B) → (s.bd ⟶ B)} (h : IsSimulator E r s f sim) :
    SecureEmulation E r s f :=
  fun B a => ⟨sim B a, h B a⟩

/-- A secure emulation has a simulator family, chosen for each adversary. -/
theorem secureEmulation_iff_exists_isSimulator {r : BdHom (𝟙_ C) X} {s : BdHom (𝟙_ C) Y}
    {f : BdHom X Y} : SecureEmulation E r s f ↔ ∃ sim, IsSimulator E r s f sim :=
  ⟨fun h => ⟨fun B a => (h B a).choose, fun B a => (h B a).choose_spec⟩,
    fun ⟨_, h⟩ => h.secureEmulation⟩

/-! ## Completeness of the dummy adversary -/

section Dummy

variable {r : BdHom (𝟙_ C) X} {s : BdHom (𝟙_ C) Y} {f : BdHom X Y}

/-- Theorem III.7 of FKKKW26 (completeness of the dummy adversary): a simulator `b` for the dummy
adversary gives the simulator `b ≫ a` for every adversary `a`. -/
theorem IsDummySimulator.isSimulator {b : s.bd ⟶ f.bd ⊗ r.bd} (h : IsDummySimulator E r s f b) :
    IsSimulator E r s f (fun _ a => b ≫ a) :=
  fun _ a => StateIndist.of_eq (E.rel_comp h (Y ◁ a)) rfl (by simp)

theorem IsDummySimulator.secureEmulation {b : s.bd ⟶ f.bd ⊗ r.bd}
    (h : IsDummySimulator E r s f b) : SecureEmulation E r s f :=
  h.isSimulator.secureEmulation

/-- The converse of Theorem III.7: a simulator family simulates the dummy adversary `𝟙`. -/
theorem IsSimulator.isDummySimulator {sim : ∀ B : C, (f.bd ⊗ r.bd ⟶ B) → (s.bd ⟶ B)}
    (h : IsSimulator E r s f sim) : IsDummySimulator E r s f (sim _ (𝟙 _)) :=
  StateIndist.of_eq (h _ (𝟙 _)) (by simp) rfl

/-- Secure emulation is the existence of a simulator for the dummy adversary. -/
theorem secureEmulation_iff_exists_isDummySimulator :
    SecureEmulation E r s f ↔ ∃ b, IsDummySimulator E r s f b := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.secureEmulation⟩
  obtain ⟨_, h⟩ := secureEmulation_iff_exists_isSimulator.1 h
  exact ⟨_, h.isDummySimulator⟩

/-- Corollary III.9 of FKKKW26: if the security equation (III.5) holds for one adversary `a` with
simulator `b`, and `ā` undoes `a` on the real world up to `E`, (III.10), then `b ≫ ā` simulates
the dummy adversary. -/
theorem IsDummySimulator.of_retraction {B : C} {a : f.bd ⊗ r.bd ⟶ B} {b : s.bd ⟶ B}
    {ā : B ⟶ f.bd ⊗ r.bd} (h : E.rel ((r.comp f).hom ≫ Y ◁ a) (s.hom ≫ Y ◁ b))
    (hā : E.rel ((r.comp f).hom ≫ Y ◁ (a ≫ ā)) (r.comp f).hom) :
    IsDummySimulator E r s f (b ≫ ā) :=
  StateIndist.trans (StateIndist.symm hā)
    (StateIndist.of_eq (E.rel_comp h (Y ◁ ā)) (by simp) (by simp))

end Dummy

/-! ## Independence of representatives -/

section Congr

variable {r r' : BdHom (𝟙_ C) X} {s s' : BdHom (𝟙_ C) Y} {f f' : BdHom X Y}

/-- Proposition III.6 of FKKKW26, for named simulators: invertible 2-cells `er : r ≅ r'`,
`es : s ≅ s'` and `ef : f ≅ f'` transport a simulator family for `f : r → s` to one for
`f' : r' → s'`, which precomposes the adversary with `ef ⊗ er` and the simulator with `es⁻¹`. -/
theorem IsSimulator.congr (er : r ≅ r') (es : s ≅ s') (ef : f ≅ f')
    {sim : ∀ B : C, (f.bd ⊗ r.bd ⟶ B) → (s.bd ⟶ B)} (h : IsSimulator E r s f sim) :
    IsSimulator E r' s' f'
      (fun B a => es.inv.hom ≫ sim B ((ef.hom.hom ⊗ₘ er.hom.hom) ≫ a)) := by
  intro B a
  refine StateIndist.of_eq (h B ((ef.hom.hom ⊗ₘ er.hom.hom) ≫ a)) ?_ ?_
  · have hw := (BdHom.hcomp er.hom ef.hom).w
    dsimp only [BdHom.comp_hom, BdHom.comp_bd, BdHom.hcomp_hom] at hw ⊢
    simp only [← hw, whiskerLeft_comp, Category.assoc]
  · dsimp only
    rw [whiskerLeft_comp, CoParaCell.w_assoc]

/-- Proposition III.6 of FKKKW26: secure emulation depends only on the classes of the resources
and the protocol under (III.1). -/
theorem SecureEmulation.congr (hr : r.Equiv r') (hs : s.Equiv s') (hf : f.Equiv f')
    (h : SecureEmulation E r s f) : SecureEmulation E r' s' f' := by
  obtain ⟨er⟩ := BdHom.equiv_iff_nonempty_iso.1 hr
  obtain ⟨es⟩ := BdHom.equiv_iff_nonempty_iso.1 hs
  obtain ⟨ef⟩ := BdHom.equiv_iff_nonempty_iso.1 hf
  obtain ⟨_, h⟩ := secureEmulation_iff_exists_isSimulator.1 h
  exact (h.congr er es ef).secureEmulation

theorem secureEmulation_congr (hr : r.Equiv r') (hs : s.Equiv s') (hf : f.Equiv f') :
    SecureEmulation E r s f ↔ SecureEmulation E r' s' f' :=
  ⟨SecureEmulation.congr hr hs hf, SecureEmulation.congr hr.symm hs.symm hf.symm⟩

end Congr

variable (E) in
/-- Secure emulation between morphisms of `C_bd`: some representatives satisfy Definition III.4.
By Proposition III.6 every choice of representatives then does (`BdCat.secureEmulation_mk_iff`). -/
def BdCat.SecureEmulation (r : BdCat.of (𝟙_ C) ⟶ BdCat.of X) (s : BdCat.of (𝟙_ C) ⟶ BdCat.of Y)
    (f : BdCat.of X ⟶ BdCat.of Y) : Prop :=
  ∃ (r' : BdHom (𝟙_ C) X) (s' : BdHom (𝟙_ C) Y) (f' : BdHom X Y),
    BdCat.mk r' = r ∧ BdCat.mk s' = s ∧ BdCat.mk f' = f ∧ Categorical.SecureEmulation E r' s' f'

theorem BdCat.secureEmulation_mk_iff {r : BdHom (𝟙_ C) X} {s : BdHom (𝟙_ C) Y}
    {f : BdHom X Y} :
    BdCat.SecureEmulation E (BdCat.mk r) (BdCat.mk s) (BdCat.mk f) ↔
      Categorical.SecureEmulation E r s f := by
  refine ⟨fun ⟨r', s', f', hr, hs, hf, h⟩ => ?_, fun h => ⟨r, s, f, rfl, rfl, rfl, h⟩⟩
  exact h.congr (BdCat.mk_eq_mk_iff.1 hr) (BdCat.mk_eq_mk_iff.1 hs) (BdCat.mk_eq_mk_iff.1 hf)

/-! ## Composition -/

section Composition

variable {r : BdHom (𝟙_ C) X} {s : BdHom (𝟙_ C) Y} {t : BdHom (𝟙_ C) Z}

variable (E) in
/-- The identity is a secure emulation `r → r`, with dummy simulator the unitor. -/
theorem isDummySimulator_id (r : BdHom (𝟙_ C) X) :
    IsDummySimulator E r r (BdHom.id X) (λ_ r.bd).inv :=
  StateIndist.of_eq (E.refl _) rfl (by simp)

/-- Post-composing a secure emulation `f : r → s` with a protocol `g` gives a secure emulation
`f.comp g : r → s.comp g`, with dummy simulator `g.bd ◁ b`. -/
theorem IsDummySimulator.whisker {f : BdHom X Y} {b : s.bd ⟶ f.bd ⊗ r.bd}
    (h : IsDummySimulator E r s f b) (g : BdHom Y Z) :
    IsDummySimulator E r (s.comp g) (f.comp g) (g.bd ◁ b ≫ (α_ g.bd f.bd r.bd).inv) := by
  refine StateIndist.of_eq (E.rel_comp h (g.hom ▷ _ ≫ (α_ _ _ _).hom ≫ Z ◁ (α_ _ _ _).inv)) ?_ ?_
  · dsimp only [BdHom.comp_hom, BdHom.comp_bd]
    monoidal
  · dsimp only [BdHom.comp_hom, BdHom.comp_bd]
    rw [Category.assoc, whisker_exchange_assoc]
    monoidal

/-- The sequential half of Theorem III.11 of FKKKW26: secure emulations `f : r → s` and
`g : s → t` compose to `f.comp g : r → t`. The composite simulator runs `g`'s simulator and then
`f`'s, `b_g ≫ (g.bd ◁ b_f)`, as in the paper. -/
theorem IsDummySimulator.comp {f : BdHom X Y} {g : BdHom Y Z} {bf : s.bd ⟶ f.bd ⊗ r.bd}
    {bg : t.bd ⟶ g.bd ⊗ s.bd} (hf : IsDummySimulator E r s f bf)
    (hg : IsDummySimulator E s t g bg) :
    IsDummySimulator E r t (f.comp g) (bg ≫ g.bd ◁ bf ≫ (α_ g.bd f.bd r.bd).inv) :=
  StateIndist.trans (hf.whisker g)
    (StateIndist.of_eq (E.rel_comp hg (Z ◁ (g.bd ◁ bf ≫ (α_ _ _ _).inv))) rfl
      (by dsimp only [BdHom.comp_bd]; simp only [Category.assoc, whiskerLeft_comp]))

theorem SecureEmulation.comp {f : BdHom X Y} {g : BdHom Y Z} (hf : SecureEmulation E r s f)
    (hg : SecureEmulation E s t g) : SecureEmulation E r t (f.comp g) := by
  obtain ⟨_, hf⟩ := secureEmulation_iff_exists_isDummySimulator.1 hf
  obtain ⟨_, hg⟩ := secureEmulation_iff_exists_isDummySimulator.1 hg
  exact (hf.comp hg).secureEmulation

/-- Theorem III.12 of FKKKW26 (categorical universal composition): if `b` simulates the dummy
adversary for the identity `r → s`, then every protocol `f` is a secure emulation `r → s.comp f`,
with dummy simulator `f.bd ◁ (b ≫ λ)`. -/
theorem IsDummySimulator.uc_composition {r s : BdHom (𝟙_ C) X} {b : s.bd ⟶ 𝟙_ C ⊗ r.bd}
    (h : IsDummySimulator E r s (BdHom.id X) b) (f : BdHom X Y) :
    IsDummySimulator E r (s.comp f) f (f.bd ◁ (b ≫ (λ_ r.bd).hom)) := by
  refine StateIndist.of_eq (E.rel_comp h (X ◁ (λ_ r.bd).hom ≫ f.hom ▷ r.bd ≫ (α_ _ _ _).hom)) ?_ ?_
  · dsimp only [BdHom.comp_hom, BdHom.id_hom, BdHom.id_bd]
    monoidal
  · dsimp only [BdHom.comp_hom, BdHom.comp_bd, BdHom.id_bd]
    rw [Category.assoc, ← whiskerLeft_comp_assoc, whisker_exchange_assoc]
    monoidal

/-- Theorem III.12 of FKKKW26 (categorical universal composition): if the identity is a secure
emulation `r → s`, then every protocol `f` is a secure emulation `r → s.comp f`. -/
theorem SecureEmulation.uc_composition {r s : BdHom (𝟙_ C) X}
    (h : SecureEmulation E r s (BdHom.id X)) (f : BdHom X Y) :
    SecureEmulation E r (s.comp f) f := by
  obtain ⟨_, h⟩ := secureEmulation_iff_exists_isDummySimulator.1 h
  exact (h.uc_composition f).secureEmulation

end Composition

/-! ## The coPara reading -/

section CoPara

variable {r : BdHom (𝟙_ C) X} {s : BdHom (𝟙_ C) Y} {f : BdHom X Y}

/-- A coPara 2-cell `σ : s ⇒ r.comp f` simulates the dummy adversary for `f : r → s`, whatever
the indistinguishability relation. -/
theorem CoParaCell.isDummySimulator (σ : s ⟶ r.comp f) : IsDummySimulator E r s f σ.hom :=
  StateIndist.of_eq (E.refl _) rfl σ.w.symm

/-- At equality, a dummy simulator is exactly the backdoor morphism of a coPara 2-cell
`s ⇒ r.comp f`. -/
theorem isDummySimulator_eq_iff {b : s.bd ⟶ f.bd ⊗ r.bd} :
    IsDummySimulator (StateIndist.eq C) r s f b ↔ s.hom ≫ Y ◁ b = (r.comp f).hom :=
  eq_comm

/-- At equality, `f` is a secure emulation `r → s` exactly when there is a coPara 2-cell from the
ideal world `s` to the real world `r.comp f`. -/
theorem secureEmulation_eq_iff_nonempty_cell :
    SecureEmulation (StateIndist.eq C) r s f ↔ Nonempty (s ⟶ r.comp f) := by
  rw [secureEmulation_iff_exists_isDummySimulator]
  exact ⟨fun ⟨b, h⟩ => ⟨⟨b, (isDummySimulator_eq_iff.1 h)⟩⟩,
    fun ⟨σ⟩ => ⟨σ.hom, σ.isDummySimulator⟩⟩

end CoPara

end Interaction.Open.Categorical

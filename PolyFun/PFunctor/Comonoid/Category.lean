/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Comonoid

/-!
# The category encoded by a polynomial comonoid

The Ahman–Uustalu correspondence (Ahman and Uustalu [AU16]; Niu and Spivak [NS24],
Theorem 7.28) identifies a comonoid in `(Poly, ◃, y)` with a small category in outgoing-arrow
form. For `C : Comonoid`, the positions `C.carrier.A` are objects and a direction
`d : C.carrier.B c` is an arrow with source `c`. The counit selects the identity
at `c`. The comultiplication determines the target of `d` and composes `d` with
an arrow leaving that target.

This file names these operations and derives the five category laws directly
from the two counitality equations and coassociativity. Use the operations to reason about a
comonoid as a category without unfolding its lenses. The file also projects the
laws of `Comonoid.Hom` into the identity/target/composition laws of a
retrofunctor ([NS24], Definition 7.55): objects move forward while outgoing
arrows move backward. Conversely, `Comonoid.Hom.ofCategoryLaws` reconstructs
the raw comonoid-homomorphism equations from exactly those three laws, and keeps the
dependent transport inside this file.

## Main definitions

* `PFunctor.Comonoid.identity`: the identity arrow at an object.
* `PFunctor.Comonoid.target`: the target of an outgoing arrow.
* `PFunctor.Comonoid.compose`: the composite of an arrow with an arrow leaving its target.
* `PFunctor.Comonoid.Hom.ofCategoryLaws`: a comonoid morphism built from a carrier lens that
  satisfies the identity, target and composition laws of a retrofunctor.

## Main statements

* `PFunctor.Comonoid.target_identity`, `PFunctor.Comonoid.compose_identity`,
  `PFunctor.Comonoid.identity_compose`, `PFunctor.Comonoid.target_compose`,
  `PFunctor.Comonoid.compose_assoc`: the category laws.
* `PFunctor.Comonoid.Hom.map_identity`, `PFunctor.Comonoid.Hom.map_target`,
  `PFunctor.Comonoid.Hom.map_compose`: the retrofunctor laws of a comonoid morphism.
* `PFunctor.Comonoid.isStateSystem_iff_target_bijective`: a comonoid is a state system exactly
  when every target map is bijective.

## Implementation notes

The file gives the extraction direction of the correspondence only. It does not construct a
polynomial comonoid from an outgoing-arrow category, or a packaged equivalence that proves the
full Ahman–Uustalu theorem.

No `Category` instance is installed on `C.carrier.A`. A carrier can support
several comonoid structures, and an instance on the bare position type could
not remember which structure supplies composition.

## References

Ahman and Uustalu [AU16] and Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uB uA₁ uB₁ uA₂ uB₂ uR

namespace PFunctor
namespace Comonoid

private theorem lens_toFunB_apply_eq_of_eq
    {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}}
    {left right : Lens P Q} (h : left = right) (position : P.A)
    (direction : Q.B (right.toFunA position)) :
    left.toFunB position
        (cast (congrArg Q.B
          (congrArg (fun lens : Lens P Q => lens.toFunA position) h).symm)
          direction) =
      right.toFunB position direction := by
  subst right
  rfl

private theorem eqRec_function_apply {A : Type uA} (B : A → Type uB)
    {a b : A} (h : a = b) {R : Type uR} (f : B b → R) (x : B a) :
    (h ▸ f) x = f (cast (congrArg B h) x) := by
  subst b
  rfl

private theorem cast_comp_direction
    {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}}
    (position : P.A) {children children' : P.B position → Q.A}
    (h : children = children') (direction : P.B position)
    (next : Q.B (children direction)) :
    cast (congrArg (P ◃ Q).B
      (congrArg
        (fun current => (⟨position, current⟩ : (P ◃ Q).A)) h))
      (⟨direction, next⟩ : (P ◃ Q).B ⟨position, children⟩) =
    (⟨direction,
      cast (congrArg Q.B (congrFun h direction)) next⟩ :
      (P ◃ Q).B ⟨position, children'⟩) := by
  subst h
  rfl

variable (C : Comonoid.{uA, uB})

/-- The outer source object selected by comultiplication is the original
object. -/
theorem comul_toFunA_fst (c : C.carrier.A) :
    (C.comul.toFunA c).1 = c :=
  congrArg (fun lens => lens.toFunA c) C.comul_counit

/-! ## Outgoing-arrow operations -/

/-- The identity outgoing arrow at an object, selected by the comonoid
counit. -/
def identity (c : C.carrier.A) : C.carrier.B c :=
  C.counit.toFunB c PUnit.unit

private theorem identity_transport {a b : C.carrier.A} (h : a = b) :
    identity C a = cast (congrArg C.carrier.B h.symm) (identity C b) := by
  subst b
  rfl

/-- The target (categorical codomain) of an outgoing arrow. The source is
already recorded by the direction fiber `C.carrier.B c`. -/
def target (c : C.carrier.A) (d : C.carrier.B c) : C.carrier.A :=
  (C.comul.toFunA c).2
    (cast (congrArg C.carrier.B (comul_toFunA_fst C c).symm) d)

/-- `IsStateSystem`, stated through the position action of comultiplication, is equivalent to
bijectivity of the target map `target C c` at every object `c`. -/
theorem isStateSystem_iff_target_bijective :
    C.IsStateSystem ↔ ∀ c : C.carrier.A, Function.Bijective (target C c) :=
  ⟨fun h c => (h.bijective c).comp (_root_.Equiv.cast _).bijective,
    fun h => ⟨fun c => (Function.Bijective.of_comp_iff _ (_root_.Equiv.cast _).bijective).1 (h c)⟩⟩

/-- The position action of comultiplication is canonically the source object
paired with the target of every outgoing arrow. -/
theorem comul_toFunA (c : C.carrier.A) :
    C.comul.toFunA c = ⟨c, target C c⟩ := by
  apply Sigma.ext (comul_toFunA_fst C c)
  apply Function.hfunext (congrArg C.carrier.B (comul_toFunA_fst C c))
  intro rawDirection canonicalDirection hDirection
  exact heq_of_eq (congrArg (C.comul.toFunA c).2 (cast_eq_iff_heq.2 hDirection.symm).symm)

/-- Compose an arrow `d` leaving `c` with an arrow `e` leaving the target of
`d`, in path order. -/
def compose (c : C.carrier.A) (d : C.carrier.B c)
    (e : C.carrier.B (target C c d)) : C.carrier.B c :=
  C.comul.toFunB c
    (cast (congrArg (C.carrier ◃ C.carrier).B
      (comul_toFunA C c).symm) ⟨d, e⟩)

@[simp] theorem stateComonoid_identity (S : Type uA) (state : S) :
    identity (stateComonoid S) state = state :=
  rfl

@[simp] theorem stateComonoid_target (S : Type uA) (state direction : S) :
    target (stateComonoid S) state direction = direction :=
  rfl

@[simp] theorem stateComonoid_compose (S : Type uA)
    (state first second : S) :
    compose (stateComonoid S) state first second = second :=
  rfl

@[implicit_reducible]
private def normalizedComul : Lens C.carrier (C.carrier ◃ C.carrier) where
  toFunA c := ⟨c, target C c⟩
  toFunB c direction := compose C c direction.1 direction.2

private theorem normalizedComul_eq : normalizedComul C = C.comul :=
  Lens.ext _ _ (fun c => (comul_toFunA C c).symm) fun c => funext fun direction =>
    (eqRec_function_apply _ (comul_toFunA C c).symm _ direction).symm

private theorem normalized_comul_counit :
    Lens.Equiv.compY.toLens ∘ₗ
        (Lens.id C.carrier ◃ₗ C.counit) ∘ₗ normalizedComul C =
      Lens.id C.carrier := by
  simpa only [normalizedComul_eq] using C.comul_counit

private theorem normalized_counit_comul :
    Lens.Equiv.yComp.toLens ∘ₗ
        (C.counit ◃ₗ Lens.id C.carrier) ∘ₗ normalizedComul C =
      Lens.id C.carrier := by
  simpa only [normalizedComul_eq] using C.counit_comul

private theorem normalized_comul_assoc :
    Lens.Equiv.compAssoc.toLens ∘ₗ
          (normalizedComul C ◃ₗ Lens.id C.carrier) ∘ₗ
        normalizedComul C =
      (Lens.id C.carrier ◃ₗ normalizedComul C) ∘ₗ
        normalizedComul C := by
  simpa only [normalizedComul_eq] using C.comul_assoc

/-! ## Category laws -/

/-- The target of the identity arrow at `c` is `c`. -/
@[simp]
theorem target_identity (c : C.carrier.A) :
    target C c (identity C c) = c := by
  have h : (C.comul.toFunA c).2 (identity C (C.comul.toFunA c).1) = c :=
    congrArg (fun lens => lens.toFunA c) C.counit_comul
  rwa [identity_transport C (comul_toFunA_fst C c)] at h

/-- Composing an outgoing arrow with the identity at its target leaves the
arrow unchanged. -/
@[simp]
theorem compose_identity (c : C.carrier.A) (d : C.carrier.B c) :
    compose C c d (identity C (target C c d)) = d :=
  lens_toFunB_apply_eq_of_eq (normalized_comul_counit C) c d

/-- Composing the identity at `c` with an arrow leaving its propositionally
equal target returns that arrow in the canonical fiber over `c`. -/
theorem identity_compose_eq_cast (c : C.carrier.A)
    (e : C.carrier.B (target C c (identity C c))) :
    compose C c (identity C c) e =
      cast (congrArg C.carrier.B (target_identity C c)) e :=
  (congr_heq (congr_arg_heq (fun lens => lens.toFunB c) (normalized_counit_comul C))
    (cast_heq (congrArg C.carrier.B (target_identity C c)) e).symm :)

/-- Canonical-fiber form of left identity. -/
@[simp]
theorem identity_compose (c : C.carrier.A) (e : C.carrier.B c) :
    compose C c (identity C c)
        (cast (congrArg C.carrier.B (target_identity C c).symm) e) = e := by
  simpa using identity_compose_eq_cast C c
    (cast (congrArg C.carrier.B (target_identity C c).symm) e)

/-- The target of a composite is the target of its second arrow. -/
@[simp]
theorem target_compose (c : C.carrier.A) (d : C.carrier.B c)
    (e : C.carrier.B (target C c d)) :
    target C c (compose C c d e) = target C (target C c d) e := by
  have h := congrArg (fun lens => lens.toFunA c) (normalized_comul_assoc C)
  have hAtDirection := congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) d
  exact congrFun (eq_of_heq (Sigma.ext_iff.mp hAtDirection).2) e

/-- Composition of outgoing arrows is associative. The final arrow is
transported from the right-associated target fiber to the propositionally
equal left-associated target fiber. -/
theorem compose_assoc (c : C.carrier.A) (d : C.carrier.B c)
    (e : C.carrier.B (target C c d))
    (f : C.carrier.B (target C (target C c d) e)) :
    compose C c (compose C c d e)
        (cast (congrArg C.carrier.B (target_compose C c d e).symm) f) =
      compose C c d (compose C (target C c d) e f) := by
  -- The two direction types differ only in the family of inner targets, so generalize it.
  have hDirection (targets : (d : C.carrier.B c) → C.carrier.B (target C c d) → C.carrier.A)
      (hTargets : targets = fun d => target C (target C c d))
      (f' : C.carrier.B (targets d e)) (hf : f' ≍ f) :
      (⟨d, e, f'⟩ : (C.carrier ◃ (C.carrier ◃ C.carrier)).B ⟨c, fun d => ⟨_, targets d⟩⟩) ≍
        (⟨d, e, f⟩ : (C.carrier ◃ (C.carrier ◃ C.carrier)).B
          ⟨c, fun d => ⟨_, target C (target C c d)⟩⟩) := by
    subst hTargets hf
    rfl
  exact (congr_heq (congr_arg_heq (fun lens => lens.toFunB c) (normalized_comul_assoc C))
    (hDirection _ (funext fun d => funext (target_compose C c d)) _
      (cast_heq (congrArg C.carrier.B (target_compose C c d e).symm) f)) :)

/-! ## Retrofunctor laws -/

variable {C D : Comonoid.{uA, uB}}

/-- A retrofunctor pulls the identity at the image object back to the source
identity. -/
@[simp]
theorem Hom.map_identity (F : Hom C D) (c : C.carrier.A) :
    F.toLens.toFunB c (identity D (F.toLens.toFunA c)) = identity C c :=
  congrArg (fun lens => lens.toFunB c PUnit.unit) F.map_counit

private theorem Hom.map_normalizedComul (F : Hom C D) :
    normalizedComul D ∘ₗ F.toLens =
      (F.toLens ◃ₗ F.toLens) ∘ₗ normalizedComul C := by
  simpa only [normalizedComul_eq] using F.map_comul

/-- A retrofunctor preserves targets forward after pulling an outgoing arrow
backward. -/
theorem Hom.map_target (F : Hom C D) (c : C.carrier.A)
    (d : D.carrier.B (F.toLens.toFunA c)) :
    F.toLens.toFunA (target C c (F.toLens.toFunB c d)) =
      target D (F.toLens.toFunA c) d := by
  have h := congrArg (fun lens => lens.toFunA c) F.map_normalizedComul
  exact (congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) d).symm

/-- A retrofunctor pulls a composite back to the composite of the pulled-back
arrows. The second arrow is transported across target preservation before it
is pulled back at the intermediate source object. -/
theorem Hom.map_compose (F : Hom C D) (c : C.carrier.A)
    (d : D.carrier.B (F.toLens.toFunA c))
    (e : D.carrier.B (target D (F.toLens.toFunA c) d)) :
    F.toLens.toFunB c (compose D (F.toLens.toFunA c) d e) =
      compose C c (F.toLens.toFunB c d)
        (F.toLens.toFunB (target C c (F.toLens.toFunB c d))
          (cast (congrArg D.carrier.B (F.map_target c d).symm) e)) := by
  have hTargets : target D (F.toLens.toFunA c) =
      fun d => F.toLens.toFunA (target C c (F.toLens.toFunB c d)) :=
    funext fun d => (F.map_target c d).symm
  exact (congr_heq (congr_arg_heq (fun lens => lens.toFunB c) F.map_normalizedComul)
    (heq_of_cast_eq _ (cast_comp_direction (F.toLens.toFunA c) hTargets d e)) :)

/-! ## Constructing retrofunctors from category laws -/

private theorem normalizedComul_natural_of_categoryLaws
    (F : Lens C.carrier D.carrier)
    (mapTarget : ∀ (c : C.carrier.A)
      (d : D.carrier.B (F.toFunA c)),
      F.toFunA (target C c (F.toFunB c d)) =
        target D (F.toFunA c) d)
    (mapCompose : ∀ (c : C.carrier.A)
      (d : D.carrier.B (F.toFunA c))
      (e : D.carrier.B (target D (F.toFunA c) d)),
      F.toFunB c (compose D (F.toFunA c) d e) =
        compose C c (F.toFunB c d)
          (F.toFunB (target C c (F.toFunB c d))
            (cast (congrArg D.carrier.B (mapTarget c d).symm) e))) :
    normalizedComul D ∘ₗ F =
      (F ◃ₗ F) ∘ₗ normalizedComul C := by
  have hTargets (c : C.carrier.A) : target D (F.toFunA c) =
      fun d => F.toFunA (target C c (F.toFunB c d)) :=
    funext fun d => (mapTarget c d).symm
  apply Lens.ext_mapObj
  intro c
  apply Sigma.ext (congrArg (Sigma.mk (F.toFunA c)) (hTargets c))
  apply Function.hfunext (congrArg (fun t => (D.carrier ◃ D.carrier).B ⟨_, t⟩) (hTargets c))
  rintro ⟨d, e⟩ rightDirection hDirection
  obtain rfl := (cast_comp_direction _ (hTargets c) d e).symm.trans (cast_eq_iff_heq.2 hDirection)
  exact heq_of_eq (mapCompose c d e)

/-- Construct a comonoid homomorphism from a carrier lens satisfying the three
outgoing-category laws of a retrofunctor. This is the converse of
`Hom.map_identity`, `Hom.map_target`, and `Hom.map_compose`: identities and
composites are pulled backward, while targets are preserved forward. -/
def Hom.ofCategoryLaws (F : Lens C.carrier D.carrier)
    (mapIdentity : ∀ c : C.carrier.A,
      F.toFunB c (identity D (F.toFunA c)) = identity C c)
    (mapTarget : ∀ (c : C.carrier.A)
      (d : D.carrier.B (F.toFunA c)),
      F.toFunA (target C c (F.toFunB c d)) =
        target D (F.toFunA c) d)
    (mapCompose : ∀ (c : C.carrier.A)
      (d : D.carrier.B (F.toFunA c))
      (e : D.carrier.B (target D (F.toFunA c) d)),
      F.toFunB c (compose D (F.toFunA c) d e) =
        compose C c (F.toFunB c d)
          (F.toFunB (target C c (F.toFunB c d))
            (cast (congrArg D.carrier.B (mapTarget c d).symm) e))) :
    Hom C D where
  toLens := F
  map_counit := Lens.ext _ _ (fun _ => rfl) fun c => funext fun _ => mapIdentity c
  map_comul := by
    simpa only [normalizedComul_eq] using
      normalizedComul_natural_of_categoryLaws F mapTarget mapCompose

@[simp]
theorem Hom.ofCategoryLaws_toLens (F : Lens C.carrier D.carrier)
    (mapIdentity mapTarget mapCompose) :
    (Hom.ofCategoryLaws F mapIdentity mapTarget mapCompose).toLens = F :=
  rfl

/-- Reconstructing an existing retrofunctor from its three derived
outgoing-category laws returns the original homomorphism. -/
@[simp]
theorem Hom.ofCategoryLaws_map (F : Hom C D) :
    Hom.ofCategoryLaws F.toLens
        (fun c => F.map_identity c)
        (fun c d => F.map_target c d)
        (fun c d e => F.map_compose c d e) = F :=
  Hom.ext _ _ rfl

end Comonoid
end PFunctor

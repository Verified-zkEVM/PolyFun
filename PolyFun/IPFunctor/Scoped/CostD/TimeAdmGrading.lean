/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.Complexity.CostGrading.Basic
public import PolyFun.IPFunctor.Scoped.CostD.GradedTimeAdm
public import PolyFun.IPFunctor.Scoped.CostD.TimeAdm
public import Mathlib.CategoryTheory.Category.KleisliCat
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Time admissibility over D as a cost grading

The Kleisli arrows of the free programs over the interface `E.toPFunctor` of an effect signature,
between the data of first-order arities, form the category `DKleisli B E`, induced from
`KleisliCat` along `FOTy.den`. Time admissibility at the prices `π`, the call charges `q` and the
allowed answers `allows` grades this category by `ℕ` (`timeAdmGrading`). Sized time admissibility
grades it by pairs of a time and a number of nodes, ordered componentwise
(`sizedTimeAdmGrading`). Both take a bound `k` on the step price, as the graded laws of `TimeAdm`
do:

* `timeAdmGrading`: the identities at time `0`, a composite at the sum of the times plus `k`, and
  a coproduct at the maximum of the times plus `k`;
* `sizedTimeAdmGrading`: the identities at `(0, 1)`, a composite at the sum of the grades plus
  `(k, 1)`, and a coproduct at the maximum of the times plus `k` and the sum of the node counts
  plus `4`;
* `gradedTimeAdmGrading sz`, by grades in the size of the input (`GradedTimeAdm`, graded by
  `Complexity.SizeGrade ℕ`) under a sizing `sz` of the data: the identities at `0`, a composite at
  the sum of the grades plus `SizeGrade.step k`, and, for a sizing with `IsSumSize`, a coproduct at
  `SizeGrade.case k g₁ g₂`.

The node counts of a coproduct add, so its grade is not the join of the two grades plus an
overhead, and the coproduct law is a lemma (`timeAdmGrading_mapSum`,
`sizedTimeAdmGrading_mapSum`). Forgetting the number of nodes is a change of cost model along the
identity functor (`forgetSize`), both lax and oplax.

CatCrypt-core grades its D at unit `1` and overhead `3`, and at `(1, 2)` and `(3, 10)` in the
sized form, since its realizers are closed terms that also pay for the closures and the β-steps of
their applications. Here a realizer is the body of the closure (`TimeRealizer`), so the identities
cost nothing and a composite costs the step of one `letE`.

## Main definitions

* `IPFunctor.CostD.DKleisli`: the Kleisli arrows between the data of first-order arities.
* `IPFunctor.CostD.timeAdmGrading`, `IPFunctor.CostD.sizedTimeAdmGrading`,
  `IPFunctor.CostD.gradedTimeAdmGrading`: the gradings by time admissibility, by sized time
  admissibility and by time admissibility at grades in the size of the input.
* `IPFunctor.CostD.forgetSize`: the change of model that forgets the number of nodes.

## Main statements

* `IPFunctor.CostD.timeAdmGrading_mapSum`, `IPFunctor.CostD.sizedTimeAdmGrading_mapSum`,
  `IPFunctor.CostD.gradedTimeAdmGrading_mapSum`: the coproduct of costed arrows.
* `IPFunctor.CostD.lax_forgetSize`, `IPFunctor.CostD.oplax_forgetSize`: forgetting the number of
  nodes is lax and oplax.

## Provenance

The gradings are ported from CatCrypt-core (https://github.com/spitters/CatCrypt-core),
`CatCryptCore/Crypto/CostCoreD.lean` and `CatCryptCore/Crypto/CostCoreDSized.lean` at commit
`afa3fdca84a2e9a99e9ee08c7ee26f07cda60a14`, Copyright (c) 2026 CatCrypt Contributors, released
under the MIT license; the notice is reproduced in `LICENSES/CatCrypt-MIT.txt`. `forgetSize`
states CatCrypt-core's `sizedTimeAdmGrading_costed_timeAdm` as a change of model.
-/

@[expose] public section

namespace IPFunctor.CostD

open CategoryTheory Complexity

/-- The Kleisli arrows of the free programs over `E.toPFunctor` between the data of first-order
arities: the category induced from `KleisliCat` along `FOTy.den`. -/
abbrev DKleisli (B : Ground.{0}) (E : Effect B) : Type :=
  InducedCategory (KleisliCat (PFunctor.FreeM E.toPFunctor))
    fun a : FOTy B.G => KleisliCat.mk _ (a.den B.den)

variable {B : Ground.{0}} {E : Effect B} (sz : (a : FOTy B.G) → a.den B.den → ℕ)
  (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
  (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) {k : ℕ} (hk : π.step ≤ k)

/-- The grading of `DKleisli B E` by time admissibility: an arrow has grade `n` when a term of the
first-order fragment realizes it at time `n`. The identities have grade `0`, and a composite the
sum of the grades plus the bound `k` on the step price. -/
def timeAdmGrading : CostGrading (DKleisli B E) ℕ where
  Costed f n := TimeAdm π q allows n f.hom
  unit := 0
  overhead := k
  mono h hle := h.mono hle
  id_mem a := timeAdm_pure π q allows a
  comp_mem hf hg := (timeAdm_bind hf hg hk).mono (by omega)

/-- The grading of `DKleisli B E` by sized time admissibility: an arrow has grade `(n, s)` when a
term of the first-order fragment with at most `s` nodes realizes it at time `n`. The identities
have grade `(0, 1)`, and a composite the sum of the grades plus `(k, 1)`. -/
def sizedTimeAdmGrading : CostGrading (DKleisli B E) (ℕ × ℕ) where
  Costed f g := SizedTimeAdm π q allows g.1 g.2 f.hom
  unit := (0, 1)
  overhead := (k, 1)
  mono h hle := h.mono hle.1 hle.2
  id_mem a := sizedTimeAdm_pure π q allows a
  comp_mem hf hg := (sizedTimeAdm_bind hf hg hk).mono (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega)

variable {π q allows hk}

/-- The arrows costed at `n` by `timeAdmGrading` are those admissible at time `n`. -/
theorem timeAdmGrading_costed_iff {a b : DKleisli B E} (f : a ⟶ b) (n : ℕ) :
    (timeAdmGrading π q allows hk).Costed f n ↔ TimeAdm π q allows n f.hom :=
  Iff.rfl

/-- The arrows costed at `(n, s)` by `sizedTimeAdmGrading` are those realized at time `n` by a
term with at most `s` nodes. -/
theorem sizedTimeAdmGrading_costed_iff {a b : DKleisli B E} (f : a ⟶ b) (n s : ℕ) :
    (sizedTimeAdmGrading π q allows hk).Costed f (n, s) ↔ SizedTimeAdm π q allows n s f.hom :=
  Iff.rfl

/-- The coproduct of arrows costed at `n` and `m` is costed at the maximum of the two plus `k`,
the step of its `case`. -/
theorem timeAdmGrading_mapSum {a b c d : DKleisli B E} {f : a ⟶ b} {g : c ⟶ d} {n m : ℕ}
    (hf : (timeAdmGrading π q allows hk).Costed f n)
    (hg : (timeAdmGrading π q allows hk).Costed g m) :
    (timeAdmGrading π q allows hk).Costed (X := (.sum a c : FOTy B.G))
      (Y := (.sum b d : FOTy B.G))
      (InducedCategory.homMk (F := fun a : FOTy B.G => KleisliCat.mk _ (a.den B.den))
        (Sum.elim (fun x => Sum.inl <$> f.hom x) fun y => Sum.inr <$> g.hom y))
      (max n m + k) :=
  timeAdm_mapSum hf hg hk

/-- The coproduct of arrows costed at `(n, s)` and `(m, t)` is costed at the maximum of the times
plus `k` and the sum of the node counts plus `4`. -/
theorem sizedTimeAdmGrading_mapSum {a b c d : DKleisli B E} {f : a ⟶ b} {g : c ⟶ d}
    {n m s t : ℕ} (hf : (sizedTimeAdmGrading π q allows hk).Costed f (n, s))
    (hg : (sizedTimeAdmGrading π q allows hk).Costed g (m, t)) :
    (sizedTimeAdmGrading π q allows hk).Costed (X := (.sum a c : FOTy B.G))
      (Y := (.sum b d : FOTy B.G))
      (InducedCategory.homMk (F := fun a : FOTy B.G => KleisliCat.mk _ (a.den B.den))
        (Sum.elim (fun x => Sum.inl <$> f.hom x) fun y => Sum.inr <$> g.hom y))
      (max n m + k, s + t + 4) :=
  sizedTimeAdm_mapSum hf hg hk

variable (π q allows hk)

/-- Forgetting the number of nodes: the change of model from `sizedTimeAdmGrading` to
`timeAdmGrading` along the identity functor, reading the time of each grade. -/
def forgetSize : GradingHom (sizedTimeAdmGrading π q allows hk) (timeAdmGrading π q allows hk) where
  F := 𝟭 _
  φ := Prod.fst
  mono := monotone_fst
  map_costed h := h.timeAdm

/-- Forgetting the number of nodes is lax. -/
theorem lax_forgetSize : (forgetSize π q allows hk).Lax :=
  ⟨le_rfl, fun _ _ => le_rfl⟩

/-- Forgetting the number of nodes is oplax. -/
theorem oplax_forgetSize : (forgetSize π q allows hk).Oplax :=
  ⟨le_rfl, fun _ _ => le_rfl⟩

/-! ## Grades in the size of the input -/

/-- The grading of `DKleisli B E` by time admissibility at grades in the size of the input, under
the sizing `sz` of the data: an arrow has grade `g` when a term of the first-order fragment realizes
it within `g`. The identities have grade `0`, and a composite the sum of the grades plus
`SizeGrade.step k`, which commutes with every grade. -/
def gradedTimeAdmGrading : CostGrading (DKleisli B E) (SizeGrade ℕ) where
  Costed f g := GradedTimeAdm sz π q allows g f.hom
  unit := 0
  overhead := SizeGrade.step k
  mono h hle := h.mono hle
  id_mem a := gradedTimeAdm_pure sz π q allows a
  comp_mem hf hg := (gradedTimeAdm_bind hf hg hk).mono (le_of_eq (by
    rw [add_assoc, ← SizeGrade.add_step_comm, ← add_assoc]))

variable {sz π q allows hk}

/-- The arrows costed at `g` by `gradedTimeAdmGrading` are those admissible at the grade `g`. -/
theorem gradedTimeAdmGrading_costed_iff {a b : DKleisli B E} (f : a ⟶ b) (g : SizeGrade ℕ) :
    (gradedTimeAdmGrading sz π q allows hk).Costed f g ↔ GradedTimeAdm sz π q allows g f.hom :=
  Iff.rfl

/-- For a sizing in which an injection into a sum adds at most one, the coproduct of arrows costed
at `g₁` and `g₂` is costed at `SizeGrade.case k g₁ g₂`. -/
theorem gradedTimeAdmGrading_mapSum (hsz : IsSumSize sz) {a b c d : DKleisli B E} {f : a ⟶ b}
    {g : c ⟶ d} {g₁ g₂ : SizeGrade ℕ} (hf : (gradedTimeAdmGrading sz π q allows hk).Costed f g₁)
    (hg : (gradedTimeAdmGrading sz π q allows hk).Costed g g₂) :
    (gradedTimeAdmGrading sz π q allows hk).Costed (X := (.sum a c : FOTy B.G))
      (Y := (.sum b d : FOTy B.G))
      (InducedCategory.homMk (F := fun a : FOTy B.G => KleisliCat.mk _ (a.den B.den))
        (Sum.elim (fun x => Sum.inl <$> f.hom x) fun y => Sum.inr <$> g.hom y))
      (SizeGrade.case k g₁ g₂) :=
  gradedTimeAdm_mapSum hsz hf hg hk

end IPFunctor.CostD

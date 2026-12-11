/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import PolyFun.Complexity.CostGrading.Basic
public import ToCslib.CategoryTheory.DoubleCategory.Thin
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# The double category of cost gradings

Objects are interfaces in a cost model: an object of a category with a `CostGrading`. A
horizontal arrow is a path of grade-annotated arrows of one model. A vertical arrow is a change
of cost model `GradingHom`. A square states that the bottom path composes to the image of the
composite of the top path and meets its grades when the top path does. The squares are thin.

## Main definitions

* `Complexity.GQuiv`, `Complexity.CostGrading.Meets`, `Complexity.CostGrading.fold`: paths of
  graded arrows and their grade.
* `Complexity.DSq`, `Complexity.HSq`: the squares over a change of model.
* `Complexity.GradedCat`: a category with a grading, and its `ThinDoubleCategory` of models.

## Main results

* `Complexity.CostGrading.costed_eval`: a path that meets its grades evaluates to an arrow
  costed at the folded grade.
* `Complexity.GradingHom.fold_map_le`, `Complexity.GradingHom.le_fold_map`: along a lax,
  respectively oplax, change of model the folded grades compare.
* `Complexity.DSq.adequacy`: a bound is read off a square.
* `Complexity.DSq.hcomp`, `Complexity.DSq.vcomp`, `Complexity.HSq.hcomp`,
  `Complexity.HSq.vcomp`: the pasting laws.

## Provenance

The declarations of this module are taken from CatCrypt-core
(https://github.com/spitters/CatCrypt-core),
`CatCryptCore/Crypto/CostDouble.lean` at commit
`6055c8d3c9d950c2af7c9abadcd62f062d5e8a01`, Copyright (c) 2026 CatCrypt Contributors, released
under the MIT license; the notice is reproduced in `LICENSES/CatCrypt-MIT.txt`.
-/

@[expose] public section

universe t u v w u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

namespace Complexity

open CategoryTheory

/-! ## Paths of graded arrows -/

/-- The objects of `C` as the vertices of the quiver of grade-annotated arrows. -/
structure GQuiv (C : Type u) (_G : Type w) : Type u where
  /-- The underlying object. -/
  as : C

instance {C : Type u} [Category.{v} C] {G : Type w} : Quiver (GQuiv C G) where
  Hom X Y := (X.as ⟶ Y.as) × G

section Paths

variable {C : Type u₁} [Category.{v₁} C] {G : Type w₁} [AddMonoid G] [Preorder G]
  {D : Type u₂} [Category.{v₂} D] {H : Type w₂} [AddMonoid H] [Preorder H]
  {E : Type u₃} [Category.{v₃} E] {K : Type w₃} [AddMonoid K] [Preorder K]

/-- The composite of the arrows of a path. -/
def GQuiv.eval {X : GQuiv C G} : ∀ {Y : GQuiv C G}, Quiver.Path X Y → (X.as ⟶ Y.as)
  | _, .nil => 𝟙 X.as
  | _, .cons p e => GQuiv.eval p ≫ e.1

omit [AddMonoid G] [Preorder G] in
/-- The composite of a concatenation is the composite of the composites. -/
theorem GQuiv.eval_comp {X Y : GQuiv C G} (p : Quiver.Path X Y) :
    ∀ {Z : GQuiv C G} (q : Quiver.Path Y Z),
      GQuiv.eval (p.comp q) = GQuiv.eval p ≫ GQuiv.eval q
  | _, .nil => by simp [GQuiv.eval]
  | _, .cons q e => by simp [GQuiv.eval, GQuiv.eval_comp p q]

namespace CostGrading

variable (c : CostGrading C G)

/-- Every arrow of the path is costed at its annotation. -/
def Meets {X : GQuiv C G} : ∀ {Y : GQuiv C G}, Quiver.Path X Y → Prop
  | _, .nil => True
  | _, .cons p e => Meets p ∧ c.Costed e.1 e.2

/-- The grade of a path: the unit grade, then each annotation and the overhead added in turn. -/
def fold {X : GQuiv C G} : ∀ {Y : GQuiv C G}, Quiver.Path X Y → G
  | _, .nil => c.unit
  | _, .cons p e => fold p + e.2 + c.overhead

/-- **Evaluation.** A path that meets its grades composes to an arrow costed at the folded
grade. -/
theorem costed_eval {X Y : GQuiv C G} (p : Quiver.Path X Y) (h : c.Meets p) :
    c.Costed (GQuiv.eval p) (c.fold p) := by
  induction p with
  | nil => exact c.id_mem _
  | cons p e ih => exact c.comp_mem (ih h.1) h.2

/-- A concatenation meets its grades iff both parts do. -/
theorem meets_comp {X Y : GQuiv C G} (p : Quiver.Path X Y) :
    ∀ {Z : GQuiv C G} (q : Quiver.Path Y Z), c.Meets (p.comp q) ↔ c.Meets p ∧ c.Meets q
  | _, .nil => by simp [Meets]
  | _, .cons q e => by simp [Meets, meets_comp p q, and_assoc]

end CostGrading

namespace GradingHom

variable {c : CostGrading C G} {d : CostGrading D H} {e : CostGrading E K}

/-- The action of a change of model on grade-annotated arrows. -/
def edge (Φ : GradingHom c d) : Prefunctor (GQuiv C G) (GQuiv D H) where
  obj X := ⟨Φ.F.obj X.as⟩
  map a := (Φ.F.map a.1, Φ.φ a.2)

/-- The image of a path that meets its grades meets its grades. -/
theorem meets_map (Φ : GradingHom c d) {X Y : GQuiv C G} (p : Quiver.Path X Y)
    (h : c.Meets p) : d.Meets (Φ.edge.mapPath p) := by
  induction p with
  | nil => trivial
  | cons p a ih => exact ⟨ih h.1, Φ.map_costed h.2⟩

/-- Evaluation commutes with a change of model. -/
theorem eval_map (Φ : GradingHom c d) {X Y : GQuiv C G} (p : Quiver.Path X Y) :
    GQuiv.eval (Φ.edge.mapPath p) = Φ.F.map (GQuiv.eval p) := by
  induction p with
  | nil => exact (Φ.F.map_id _).symm
  | cons p a ih =>
    change GQuiv.eval (Φ.edge.mapPath p) ≫ Φ.F.map a.1 = Φ.F.map (GQuiv.eval p ≫ a.1)
    rw [ih]
    exact (Φ.F.map_comp _ _).symm

/-- Along a lax change of model the grade folded below is at most the translation of the grade
folded above. -/
theorem fold_map_le [AddLeftMono H] [AddRightMono H] (Φ : GradingHom c d) (hΦ : Φ.Lax)
    {X Y : GQuiv C G} (p : Quiver.Path X Y) : d.fold (Φ.edge.mapPath p) ≤ Φ.φ (c.fold p) := by
  induction p with
  | nil => exact hΦ.1
  | cons p a ih =>
    change d.fold (Φ.edge.mapPath p) + Φ.φ a.2 + d.overhead ≤ Φ.φ (c.fold p + a.2 + c.overhead)
    exact (by gcongr : _ ≤ Φ.φ (c.fold p) + Φ.φ a.2 + d.overhead).trans (hΦ.2 _ _)

/-- Along an oplax change of model the translation of the grade folded above is at most the
grade folded below. -/
theorem le_fold_map [AddLeftMono H] [AddRightMono H] (Φ : GradingHom c d) (hΦ : Φ.Oplax)
    {X Y : GQuiv C G} (p : Quiver.Path X Y) : Φ.φ (c.fold p) ≤ d.fold (Φ.edge.mapPath p) := by
  induction p with
  | nil => exact hΦ.1
  | cons p a ih =>
    change Φ.φ (c.fold p + a.2 + c.overhead) ≤ d.fold (Φ.edge.mapPath p) + Φ.φ a.2 + d.overhead
    exact (hΦ.2 _ _).trans (by gcongr)

end GradingHom

/-! ## Squares over a change of model -/

/-- The square over the change of model `Φ` with top `p` and bottom `q`: the bottom path composes
to the image of the composite of the top path, and it meets its grades when the top path does.
The bottom path is a costed presentation, in the lower model, of the image of the top. -/
def DSq {c : CostGrading C G} {d : CostGrading D H} (Φ : GradingHom c d) {X Y : GQuiv C G}
    (p : Quiver.Path X Y) (q : Quiver.Path (Φ.edge.obj X) (Φ.edge.obj Y)) : Prop :=
  GQuiv.eval q = Φ.F.map (GQuiv.eval p) ∧ (c.Meets p → d.Meets q)

namespace DSq

variable {c : CostGrading C G} {d : CostGrading D H} {e : CostGrading E K}

/-- Horizontal pasting. -/
theorem hcomp {Φ : GradingHom c d} {X Y Z : GQuiv C G} {p : Quiver.Path X Y}
    {p' : Quiver.Path Y Z} {q : Quiver.Path (Φ.edge.obj X) (Φ.edge.obj Y)}
    {q' : Quiver.Path (Φ.edge.obj Y) (Φ.edge.obj Z)} (s : DSq Φ p q) (s' : DSq Φ p' q') :
    DSq Φ (p.comp p') (q.comp q') := by
  refine ⟨?_, fun h => (d.meets_comp _ _).2
    ⟨s.2 ((c.meets_comp _ _).1 h).1, s'.2 ((c.meets_comp _ _).1 h).2⟩⟩
  rw [GQuiv.eval_comp, GQuiv.eval_comp, s.1, s'.1]
  exact (Φ.F.map_comp _ _).symm

/-- The horizontal identity square. -/
theorem hid (Φ : GradingHom c d) (X : GQuiv C G) :
    DSq Φ (Quiver.Path.nil : Quiver.Path X X) Quiver.Path.nil :=
  ⟨(Φ.F.map_id _).symm, fun _ => trivial⟩

/-- The vertical identity square. -/
theorem vid {X Y : GQuiv C G} (p : Quiver.Path X Y) : DSq (GradingHom.id c) p p :=
  ⟨rfl, fun h => h⟩

/-- Vertical pasting. -/
theorem vcomp {Φ : GradingHom c d} {Ψ : GradingHom d e} {X Y : GQuiv C G}
    {p : Quiver.Path X Y} {q : Quiver.Path (Φ.edge.obj X) (Φ.edge.obj Y)}
    {r : Quiver.Path (Ψ.edge.obj (Φ.edge.obj X)) (Ψ.edge.obj (Φ.edge.obj Y))}
    (s : DSq Φ p q) (t : DSq Ψ q r) : DSq (Φ.comp Ψ) p r :=
  ⟨t.1.trans (congrArg Ψ.F.map s.1), fun h => t.2 (s.2 h)⟩

/-- **The translated square.** The edgewise image of a path is the bottom of a square: translate
each arrow and its grade. -/
theorem ofMap (Φ : GradingHom c d) {X Y : GQuiv C G} (p : Quiver.Path X Y) :
    DSq Φ p (Φ.edge.mapPath p) :=
  ⟨Φ.eval_map p, Φ.meets_map p⟩

/-- **The collapsed square.** The image of the composite, at the translation of the folded
grade, is the bottom of a square: compose above, then translate. -/
theorem collapse (Φ : GradingHom c d) {X Y : GQuiv C G} (p : Quiver.Path X Y) :
    DSq Φ p (Quiver.Hom.toPath
      ((Φ.F.map (GQuiv.eval p), Φ.φ (c.fold p)) : Φ.edge.obj X ⟶ Φ.edge.obj Y)) :=
  ⟨Category.id_comp _, fun h => ⟨trivial, Φ.map_costed (c.costed_eval p h)⟩⟩

/-- **Adequacy of a square.** If the top path meets its grades, the image of its composite is
costed at the grade folded along the bottom path. -/
theorem adequacy {Φ : GradingHom c d} {X Y : GQuiv C G} {p : Quiver.Path X Y}
    {q : Quiver.Path (Φ.edge.obj X) (Φ.edge.obj Y)} (s : DSq Φ p q) (h : c.Meets p) :
    d.Costed (Φ.F.map (GQuiv.eval p)) (d.fold q) :=
  s.1 ▸ d.costed_eval q (s.2 h)

end DSq

/-- The square `DSq` with the endpoints of the bottom path given up to equality. -/
def HSq {c : CostGrading C G} {d : CostGrading D H} (Φ : GradingHom c d) {X Y : GQuiv C G}
    {X' Y' : GQuiv D H} (p : Quiver.Path X Y) (q : Quiver.Path X' Y') : Prop :=
  Φ.edge.obj X = X' ∧ Φ.edge.obj Y = Y' ∧ GQuiv.eval q ≍ Φ.F.map (GQuiv.eval p) ∧
    (c.Meets p → d.Meets q)

namespace HSq

variable {c : CostGrading C G} {d : CostGrading D H} {e : CostGrading E K}

/-- A square with the endpoints of the bottom path in normal form. -/
theorem of_dSq {Φ : GradingHom c d} {X Y : GQuiv C G} {p : Quiver.Path X Y}
    {q : Quiver.Path (Φ.edge.obj X) (Φ.edge.obj Y)} (s : DSq Φ p q) : HSq Φ p q :=
  ⟨rfl, rfl, heq_of_eq s.1, s.2⟩

/-- Horizontal pasting. -/
theorem hcomp {Φ : GradingHom c d} {X Y Z : GQuiv C G} {X' Y' Z' : GQuiv D H}
    {p : Quiver.Path X Y} {p' : Quiver.Path Y Z} {q : Quiver.Path X' Y'}
    {q' : Quiver.Path Y' Z'} (s : HSq Φ p q) (s' : HSq Φ p' q') :
    HSq Φ (p.comp p') (q.comp q') := by
  obtain ⟨rfl, rfl, h, m⟩ := s
  obtain ⟨-, rfl, h', m'⟩ := s'
  exact of_dSq (DSq.hcomp ⟨eq_of_heq h, m⟩ ⟨eq_of_heq h', m'⟩)

/-- Vertical pasting. -/
theorem vcomp {Φ : GradingHom c d} {Ψ : GradingHom d e} {X Y : GQuiv C G}
    {X' Y' : GQuiv D H} {X'' Y'' : GQuiv E K} {p : Quiver.Path X Y} {q : Quiver.Path X' Y'}
    {r : Quiver.Path X'' Y''} (s : HSq Φ p q) (t : HSq Ψ q r) : HSq (Φ.comp Ψ) p r := by
  obtain ⟨rfl, rfl, h, m⟩ := s
  obtain ⟨rfl, rfl, h', m'⟩ := t
  exact of_dSq (DSq.vcomp ⟨eq_of_heq h, m⟩ ⟨eq_of_heq h', m'⟩)

/-- The horizontal identity square. -/
theorem hid {Φ : GradingHom c d} {X : GQuiv C G} {X' : GQuiv D H} (hX : Φ.edge.obj X = X') :
    HSq Φ (Quiver.Path.nil : Quiver.Path X X) (Quiver.Path.nil : Quiver.Path X' X') := by
  subst hX
  exact of_dSq (DSq.hid Φ X)

end HSq

end Paths

/-! ## The thin double category of the models of one universe triple -/

/-- A cost model: a category with a cost grading. -/
structure GradedCat where
  /-- The objects of the category. -/
  C : Type u
  /-- The category. -/
  [cat : Category.{v} C]
  /-- The grades. -/
  G : Type w
  /-- The grades form an additive monoid. -/
  [addMonoid : AddMonoid G]
  /-- The grades are preordered. -/
  [preorder : Preorder G]
  /-- The cost grading. -/
  grading : CostGrading C G

attribute [instance] GradedCat.cat GradedCat.addMonoid GradedCat.preorder

namespace GradedCat

/-- An interface in a cost model: a model and an object of its category. -/
structure Obj where
  /-- The cost model. -/
  model : GradedCat.{u, v, w}
  /-- The object. -/
  ob : GQuiv model.C model.G

/-- A vertical arrow: a change of model that sends the first object to the second. -/
structure VHom (a c : Obj.{u, v, w}) where
  /-- The change of model. -/
  Φ : GradingHom a.model.grading c.model.grading
  /-- The change of model sends the source object to the target object. -/
  obj_eq : Φ.edge.obj a.ob = c.ob

/-- The composite of two vertical arrows. -/
def VHom.comp {a b c : Obj.{u, v, w}} (f : VHom a b) (g : VHom b c) : VHom a c :=
  ⟨f.Φ.comp g.Φ, by rw [← g.obj_eq, ← f.obj_eq]; rfl⟩

/-- The vertical category: interfaces and changes of model. -/
instance : Category Obj.{u, v, w} where
  Hom a c := VHom a c
  id _ := ⟨GradingHom.id _, rfl⟩
  comp f g := f.comp g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A horizontal arrow: a path of grade-annotated arrows of one model. -/
inductive HHom : Obj.{u, v, w} → Obj.{u, v, w} → Type (max u v w + 1)
  | mk {𝒞 : GradedCat.{u, v, w}} {X Y : GQuiv 𝒞.C 𝒞.G} (p : Quiver.Path X Y) :
    HHom ⟨𝒞, X⟩ ⟨𝒞, Y⟩

namespace HHom

/-- The empty path. -/
def id (a : Obj.{u, v, w}) : HHom a a := HHom.mk (𝒞 := a.model) (X := a.ob) Quiver.Path.nil

/-- Concatenation of paths of one model. -/
def comp : {a b c : Obj.{u, v, w}} → HHom a b → HHom b c → HHom a c
  | _, _, _, .mk p, .mk q => .mk (p.comp q)

/-- The empty path is a left unit. -/
theorem id_comp {a b : Obj.{u, v, w}} (f : HHom a b) : (HHom.id a).comp f = f := by
  cases f
  simp [HHom.comp, HHom.id]

/-- The empty path is a right unit. -/
theorem comp_id {a b : Obj.{u, v, w}} (f : HHom a b) : f.comp (HHom.id b) = f := by
  cases f
  simp [HHom.comp, HHom.id]

/-- Concatenation is associative. -/
theorem comp_assoc {a b c d : Obj.{u, v, w}} (f : HHom a b) (g : HHom b c) (h : HHom c d) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  cases f
  cases g
  cases h
  simp [HHom.comp, Quiver.Path.comp_assoc]

end HHom

/-- The horizontal category: paths of grade-annotated arrows of one model. -/
instance : Category (Hor Obj.{u, v, w}) where
  Hom a b := HHom a b
  id a := HHom.id a
  comp f g := HHom.comp f g
  id_comp f := HHom.id_comp f
  comp_id f := HHom.comp_id f
  assoc f g h := HHom.comp_assoc f g h

/-- The square with top `u`, left `f`, right `g` and bottom `w`: the two sides are one change
of model, and the bottom path is a costed presentation of the image of the top path (`HSq`). -/
def Sq : {a b c d : Obj.{u, v, w}} → HHom a b → VHom a c → VHom b d → HHom c d → Prop
  | _, _, _, _, .mk p, f, g, .mk q => f.Φ = g.Φ ∧ HSq f.Φ p q

/-- Vertical pasting. -/
theorem Sq.vcomp {a b c d c' d' : Obj.{u, v, w}} {u : HHom a b} {f : VHom a c} {g : VHom b d}
    {w : HHom c d} {f' : VHom c c'} {g' : VHom d d'} {z : HHom c' d'} (s : Sq u f g w)
    (t : Sq w f' g' z) : Sq u (f.comp f') (g.comp g') z := by
  cases u
  cases w
  cases z
  obtain ⟨Φ, hf⟩ := f
  obtain ⟨Φ', hg⟩ := g
  obtain ⟨Ψ, hf'⟩ := f'
  obtain ⟨Ψ', hg'⟩ := g'
  obtain ⟨h1, h2⟩ := s
  obtain ⟨h3, h4⟩ := t
  dsimp only at h1 h3
  subst h1 h3
  exact ⟨rfl, HSq.vcomp h2 h4⟩

/-- Horizontal pasting. -/
theorem Sq.hcomp {a b b' c d d' : Obj.{u, v, w}} {u : HHom a b} {f : VHom a c} {g : VHom b d}
    {w : HHom c d} {u' : HHom b b'} {k : VHom b' d'} {w' : HHom d d'} (s : Sq u f g w)
    (s' : Sq u' g k w') : Sq (u.comp u') f k (w.comp w') := by
  cases u
  cases u'
  cases w
  cases w'
  obtain ⟨Φ, hf⟩ := f
  obtain ⟨Φ', hg⟩ := g
  obtain ⟨Φ'', hk⟩ := k
  obtain ⟨h1, h2⟩ := s
  obtain ⟨h3, h4⟩ := s'
  dsimp only at h1 h3
  subst h1 h3
  exact ⟨rfl, HSq.hcomp h2 h4⟩

/-- The vertical identity square. -/
theorem Sq.vid {a b : Obj.{u, v, w}} (u : HHom a b) : Sq u (𝟙 a) (𝟙 b) u := by
  cases u
  exact ⟨rfl, HSq.of_dSq (DSq.vid _)⟩

/-- The horizontal identity square. -/
theorem Sq.hid {a c : Obj.{u, v, w}} (f : VHom a c) : Sq (HHom.id a) f f (HHom.id c) := by
  obtain ⟨𝒞, X⟩ := a
  obtain ⟨𝒟, X'⟩ := c
  exact ⟨rfl, HSq.hid f.obj_eq⟩

/-- **The double category of cost gradings.** Interfaces in cost models, changes of model,
paths of grade-annotated arrows and the squares `Sq` form a thin double category. The
associativity, unit and interchange laws of the pasting of squares are those of
`ThinDoubleCategory`. -/
instance : ThinDoubleCategory Obj.{u, v, w} where
  Sq u f g w := Sq u f g w
  vcomp s t := Sq.vcomp s t
  hcomp s t := Sq.hcomp s t
  vid u := Sq.vid u
  hid f := Sq.hid f

/-- The translated square of the double category: the edgewise image of a path. -/
theorem Sq.ofMap {𝒞 𝒟 : GradedCat.{u, v, w}} (Φ : GradingHom 𝒞.grading 𝒟.grading)
    {X Y : GQuiv 𝒞.C 𝒞.G} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := Obj.{u, v, w}) (a := ⟨𝒞, X⟩) (b := ⟨𝒞, Y⟩)
      (c := ⟨𝒟, Φ.edge.obj X⟩) (d := ⟨𝒟, Φ.edge.obj Y⟩) (HHom.mk p) (VHom.mk Φ rfl) (VHom.mk Φ rfl)
      (HHom.mk (Φ.edge.mapPath p)) :=
  ⟨rfl, HSq.of_dSq (DSq.ofMap Φ p)⟩

/-- The collapsed square of the double category: the image of the composite at the translation
of the folded grade. -/
theorem Sq.collapse {𝒞 𝒟 : GradedCat.{u, v, w}} (Φ : GradingHom 𝒞.grading 𝒟.grading)
    {X Y : GQuiv 𝒞.C 𝒞.G} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := Obj.{u, v, w}) (a := ⟨𝒞, X⟩) (b := ⟨𝒞, Y⟩)
      (c := ⟨𝒟, Φ.edge.obj X⟩) (d := ⟨𝒟, Φ.edge.obj Y⟩) (HHom.mk p) (VHom.mk Φ rfl) (VHom.mk Φ rfl)
      (HHom.mk (Quiver.Hom.toPath
        ((Φ.F.map (GQuiv.eval p), Φ.φ (𝒞.grading.fold p)) : Φ.edge.obj X ⟶ Φ.edge.obj Y))) :=
  ⟨rfl, HSq.of_dSq (DSq.collapse Φ p)⟩

/-- A model in the universes `(max u v t, max u v t, w)`: the small category `AsSmall` of the
category of the model with the induced grading. -/
def asSmall (𝒞 : GradedCat.{u, v, w}) : GradedCat.{max u v t, max u v t, w} where
  C := AsSmall.{t} 𝒞.C
  G := 𝒞.G
  grading := 𝒞.grading.comap AsSmall.down

end GradedCat

/-- The lift of a change of model to the small categories of the two models. -/
def GradingHom.asSmall {C : Type u₁} [Category.{v₁} C] {G : Type w₁} [AddMonoid G] [Preorder G]
    {D : Type u₂} [Category.{v₂} D] {H : Type w₂} [AddMonoid H] [Preorder H]
    {c : CostGrading C G} {d : CostGrading D H} (Φ : GradingHom c d) :
    GradingHom (c.comap (AsSmall.down : AsSmall.{t} C ⥤ C))
      (d.comap (AsSmall.down : AsSmall.{t} D ⥤ D)) where
  F := AsSmall.down ⋙ Φ.F ⋙ AsSmall.up
  φ := Φ.φ
  mono := Φ.mono
  map_costed h := Φ.map_costed h

end Complexity
